//! `pcre2_code`: compile, copy and free (design 5.3), at every code-unit
//! width (design 4.9 rule 7).
//!
//! A code object is one self-contained block of exactly
//! `PCRE2_INFO_SIZE` bytes, from the compile context's allocator (design
//! 5.3 rule 8): a fixed [`Code`] header, then the name table (in code
//! units of the width, native byte order), the first code unit bitmap and
//! the pattern in cg-pcre2's serialized form (`cg_pcre2::serialize`). The block
//! holds no pointer a copy needs, so a consumer that copies it byte by
//! byte, as varnish does (#224), gets a code object that works on its
//! own, even after the original is freed and when the copy is released
//! with plain `free()`.
//!
//! The compiled [`Regex`] lives out of band:
//!
//! - **The original.** [`create`] registers the block's address with the
//!   keyed hash of its tail and an `Arc<Regex>` in a side table, and
//!   `pcre2_code_free` removes the entry. A block whose address is
//!   registered with its own tail hash is the original (or a copy of the
//!   same pattern, which has the same `Regex`), and uses that `Regex`.
//!   Nothing in the header depends on where the block is or which compile
//!   made it: two compiles of the same pattern give identical bytes, which
//!   varnish relies on to drop duplicate bans (`ban_equal` is a `memcmp`).
//!   Each thread keeps the registry's recent answers, valid while its
//!   epoch is unchanged, and lends their patterns to its match calls
//!   (`local`), so a thread matching the same code objects again touches
//!   no shared lock or reference count.
//! - **A bytewise copy** (any other block with the magic word) is
//!   validated: a keyed check over the header fields, the lengths, and
//!   then its tail (everything after the header) must equal what its own
//!   pattern compiles to. Its `Regex` comes from a bounded, process-wide
//!   LRU cache keyed by the tail's bytes, and is recompiled from the
//!   serialized pattern on a miss. The cache is bounded because a copy
//!   freed with `free()` never tells cg-pcre2 it is gone.
//!
//! Each width has its own magic word, side table and cache
//! ([`Tables`]), so a code object of one width is `PCRE2_ERROR_BADMAGIC`
//! to every other width's functions, except those that make upstream's
//! mode check, where it is `PCRE2_ERROR_BADMODE` ([`mode_in`]).
//!
//! A corrupt copy is refused with `PCRE2_ERROR_BADDATA` (a missing magic
//! word with `PCRE2_ERROR_BADMAGIC`) and is never freed with the
//! allocator its header names, except at an address still registered
//! with its tail hash: an original released with plain `free()` stays
//! registered, and a block that later lands there with the same
//! `tail_hash` field counts as that original (S-ce10's premise). Every
//! `Regex` is immutable and `Sync`, so a code object can be shared across
//! threads (nginx and PHP do), and match data keeps the pattern of its
//! last match alive.

use core::ffi::{c_int, c_void};
use core::hash::{BuildHasher, Hasher};
use core::marker::PhantomData;
use core::ptr;
use core::sync::atomic::{AtomicU32, Ordering};
use std::collections::HashMap;
use std::collections::hash_map::RandomState;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError, RwLock, RwLockWriteGuard};

use cg_pcre2::driver::QuickGate;
use cg_pcre2::{CompileError, Regex, codes, serialize};

use crate::context::{self, CompileContext};
use crate::object::{self, CDealloc, DEAD_MAGIC, FreePtr, MallocPtr, Memctl, Object};
use crate::width::{self, Unit};
use crate::{PCRE2_UNSET, Pcre2Size, guard};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::raw_ptr::PointsTo;
use vstd::raw_ptr::PointsToRaw;
use vstd::raw_ptr::{ptr_mut_write, ptr_ref};
use vstd::resource::pcm::Resource;

verus! {

/// The layout of the bytes after the header; a copy from another layout
/// is `PCRE2_ERROR_BADDATA`.
const LAYOUT_VERSION: u32 = 1;

/// Bytes of a first code unit bitmap (`PCRE2_INFO_FIRSTBITMAP`).
pub(crate) const BITMAP_LEN: usize = 32;

} // verus!

/// `pcre2_code` of code units `U`: the header of a code object block,
/// opaque to C. The tail follows it in the same block: `name_table_len`
/// bytes of name table (upstream's layout for the width, in native-order
/// units), `bitmap_len` (0 or 32) bytes of first code unit bitmap, then
/// `stream_len` bytes of serialized pattern, so that
/// `len == size_of::<Code<U>>() + name_table_len + bitmap_len + stream_len`.
///
/// Every field is valid for any bit pattern (integers, a raw pointer, an
/// atomic and `Option`s of function pointers in their wrappers), so a
/// header can be read from a block of any provenance; nothing in it is
/// trusted before the block is shown to be the original or a valid copy.
#[repr(C)]
#[derive(Debug)]
pub struct Code<U = u8> {
    /// [`Code::MAGIC`] while live; [`DEAD_MAGIC`] once freed.
    magic: u64,
    /// Keyed hash of the tail. Next to `magic`, so that a match call's
    /// header reads share one cache line.
    tail_hash: u64,
    /// The allocator the block came from (design 5.3 rule 8).
    malloc: Option<MallocPtr>,
    free: Option<FreePtr>,
    data: *mut c_void,
    /// The `PCRE2_JIT_*` modes `pcre2_jit_compile` recorded (`jit.rs`).
    /// Atomic because a shared code object may be JIT-compiled while
    /// another thread matches it; `pcre2_code_copy` starts with none, as
    /// upstream, and a bytewise copy carries the original's.
    jit_modes: AtomicU32,
    /// [`LAYOUT_VERSION`].
    version: u32,
    /// Bytes in the whole block: `PCRE2_INFO_SIZE`.
    len: usize,
    name_table_len: usize,
    bitmap_len: usize,
    stream_len: usize,
    /// The block's own address for a code object a lazy decode made
    /// (verus/theorems/LD1.md), so that a bytewise copy, at another
    /// address, is not taken for it; 0 for every other block.
    origin: usize,
    /// The capture count a lazy decode's stream gave; 0 for every other
    /// block.
    captures: u32,
    /// Set once a lazy decode's code object has been compiled, checked and
    /// registered (`first_use`). Atomic and outside the check, as
    /// `jit_modes`.
    used: AtomicU32,
    /// Keyed hash of every other field except `magic`, `jit_modes` and
    /// `used`, and of the width ([`Code::checksum`]).
    check: u64,
    unit: PhantomData<fn() -> U>,
}

// The name table follows the header, so the header keeps it aligned for
// every width's units.
const _: () = assert!(size_of::<Code<u32>>().is_multiple_of(align_of::<u32>()));
const _: () = assert!(size_of::<Code<u8>>() == size_of::<Code<u32>>());
// Code::checksum reads each allocator field as one word.
const _: () = assert!(size_of::<Option<MallocPtr>>() == size_of::<usize>());
const _: () = assert!(size_of::<Option<FreePtr>>() == size_of::<usize>());

// SAFETY: the only non-Sync field is the allocator's opaque data pointer,
// which cg-pcre2 never dereferences (as Memctl's); jit_modes and used are
// atomic, and nothing else in a live header is written.
unsafe impl<U> Send for Code<U> {}
// SAFETY: as for Send.
unsafe impl<U> Sync for Code<U> {}

/// The per-process key of [`Code::check`]: a random SipHash key, so a
/// corrupt header cannot pass by accident. Its first use builds it,
/// outside the cell (`cg_pcre2::lazy::get_or_init`), so a fork during that build
/// leaves the child an empty cell (#1712).
static CHECK_KEY: OnceLock<RandomState> = OnceLock::new();

verus! {

/// The keyed hash of a block's tail.
fn tail_hash(tail: &[u8]) -> u64 {
    tail_hash_of(&[tail])
}

/// The keyed hash of the tail that is `parts` one after another: the same
/// as [`tail_hash`] of their concatenation.
///
/// Trusted (verus/theorems/CR11.md, S-cr19): a SipHash under the
/// process's random key, which Verus does not model; it states nothing.
#[verifier::external_body]
fn tail_hash_of(parts: &[&[u8]]) -> u64 {
    // No length prefix: SipHash's padding (the block count and the
    // length's low byte) already fixes the length, and its writes stream,
    // so a write per part hashes their concatenation.
    let mut h = cg_pcre2::lazy::get_or_init(&CHECK_KEY, RandomState::new).build_hasher();
    for part in parts {
        h.write(part);
    }
    h.finish()
}

} // verus!

// Unit is crate-private and sealed, as is everything in this impl.
#[allow(private_bounds)]
impl<U: Unit> Code<U> {
    /// The magic word of a live code object of this width.
    const MAGIC: u64 = width::magic(*b"pcre3co", U::TAG);

    /// The keyed hash of the header's fields. Each allocator field is an
    /// `Option` of a function pointer: one pointer-sized word, 0 for
    /// `None` (the null niche). The words are hashed as integers, read
    /// without casting the function pointers: a corrupt block's bits need
    /// not be a function's address, and such a cast is undefined
    /// behaviour under Miri.
    fn checksum(&self) -> u64 {
        // SAFETY: the field is one initialized, aligned pointer-sized word
        // inside `self` (the asserts after Code), and any bits are a usize.
        let malloc = unsafe { ptr::from_ref(&self.malloc).cast::<usize>().read() };
        // SAFETY: as for `malloc`.
        let free = unsafe { ptr::from_ref(&self.free).cast::<usize>().read() };
        // The fields as one buffer, hashed in one write: a write per
        // field costs several times the hash itself.
        let words = [
            malloc as u64,
            free as u64,
            self.data.addr() as u64,
            self.len as u64,
            self.name_table_len as u64,
            self.bitmap_len as u64,
            self.stream_len as u64,
            self.tail_hash,
            self.origin as u64,
            u64::from(self.captures),
            u64::from(self.version) | (u64::from(U::TAG) << 32),
        ];
        let mut buf = [0u8; 88];
        for (chunk, w) in buf.as_chunks_mut::<8>().0.iter_mut().zip(words) {
            *chunk = w.to_ne_bytes();
        }
        let mut h = cg_pcre2::lazy::get_or_init(&CHECK_KEY, RandomState::new).build_hasher();
        h.write(&buf);
        h.finish()
    }

    /// A header whose magic word is `magic` and nothing else, for negative
    /// tests (it has no tail, so `magic` must not be [`Code::MAGIC`]).
    #[cfg(test)]
    pub(crate) fn with_magic(_regex: Regex<U>, magic: u64) -> Self {
        assert_ne!(magic, Self::MAGIC);
        Code {
            magic,
            malloc: None,
            free: None,
            data: ptr::null_mut(),
            jit_modes: AtomicU32::new(0),
            version: 0,
            len: 0,
            name_table_len: 0,
            bitmap_len: 0,
            stream_len: 0,
            tail_hash: 0,
            origin: 0,
            captures: 0,
            used: AtomicU32::new(0),
            check: 0,
            unit: PhantomData,
        }
    }

    /// The JIT mode word, for negative tests of headers built by
    /// [`Code::with_magic`].
    #[cfg(test)]
    pub(crate) fn jit_modes(&self) -> &AtomicU32 {
        &self.jit_modes
    }

    /// A code object around `regex`, for tests of the layers above.
    #[cfg(test)]
    #[allow(clippy::unwrap_used)]
    pub(crate) fn raw_for_tests(regex: Regex<U>) -> *mut Code<U> {
        create(Arc::new(regex), Memctl::DEFAULT).unwrap()
    }

    /// A code object whose block comes from `memctl`, for tests.
    #[cfg(test)]
    #[allow(clippy::unwrap_used)]
    pub(crate) fn raw_with_memctl(regex: Regex<U>, memctl: Memctl) -> *mut Code<U> {
        create(Arc::new(regex), memctl).unwrap()
    }
}

impl<'a, U: Unit> CodeRef<'a, U> {
    /// The recorded JIT modes, for `jit.rs`.
    pub(crate) fn jit_modes(&self) -> &'a AtomicU32 {
        &self.header.jit_modes
    }
}

verus! {

// The code header holds C function pointers and an atomic, which Verus
// does not model here: verified code holds it as an opaque value and reads
// it through the seams below (verus/theorems/CE5.md, S-ce9;
// verus/theorems/CE5.md, S-ce10).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(U)]
#[allow(dead_code, missing_debug_implementations)]
pub struct ExCode<U>(Code<U>);

/// A borrowed code object with its compiled pattern: what every entry
/// point that reads a `pcre2_code` works on ([`resolve_in`]).
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
pub(crate) struct CodeRef<'a, U: Unit = u8> {
    header: &'a Code<U>,
    /// The bytes after the header.
    tail: &'a [u8],
    /// The name table at the start of the tail, as units.
    names: &'a [U],
    regex: Arc<Regex<U>>,
}

/// A header's plain fields: everything but the allocator's pointers and
/// the JIT modes.
#[derive(Clone, Copy)]
struct Lens {
    version: u32,
    len: usize,
    name_table_len: usize,
    bitmap_len: usize,
    stream_len: usize,
    tail_hash: u64,
    origin: usize,
    captures: u32,
}

/// The plain fields of header `h` ([`lens`]).
uninterp spec fn spec_lens<U>(h: Code<U>) -> Lens;

/// Header `h` is one cg-pcre2 wrote: by [`create`], or a bytewise copy of
/// all the block's bytes of one.
uninterp spec fn written<U>(h: Code<U>) -> bool;

/// A header's lengths add up: the block is the header, the name table
/// (whole units), the bitmap (none or [`BITMAP_LEN`] bytes) and the
/// stream, within a slice's limit.
spec fn lens_ok<U>(l: Lens) -> bool {
    &&& l.len == vstd::layout::size_of::<Code<U>>() + l.name_table_len + l.bitmap_len + l.stream_len
    &&& l.len <= isize::MAX
    &&& l.name_table_len as int % vstd::layout::size_of::<U>() as int == 0
    &&& (l.bitmap_len == 0 || l.bitmap_len == BITMAP_LEN)
}

/// Reads header `h`'s plain fields.
///
/// Trusted (verus/theorems/CE5.md, S-ce10): field reads of the opaque
/// header (S-ce9).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn lens<U: Unit>(h: &Code<U>) -> (r: Lens)
    ensures
        r == spec_lens(*h),
{
    Lens {
        version: h.version,
        len: h.len,
        name_table_len: h.name_table_len,
        bitmap_len: h.bitmap_len,
        stream_len: h.stream_len,
        tail_hash: h.tail_hash,
        origin: h.origin,
        captures: h.captures,
    }
}

/// Whether header `h`'s keyed check matches its fields
/// (`h.check == h.checksum()`).
///
/// Trusted (verus/theorems/CE5.md, S-ce10): the check is a SipHash
/// under the process's random key, so a header whose check matches is one
/// cg-pcre2 wrote, up to the hash's collision bound; Verus does not model the
/// hash.
#[verifier::external_body]
#[inline(always)]
fn check_matches<U: Unit>(h: &Code<U>) -> (r: bool)
    ensures
        r ==> written(*h),
{
    h.check == h.checksum()
}

/// The allocator header `h` names (`Memctl::new` of its fields).
///
/// Trusted (verus/theorems/CE5.md, S-ce10): field reads of the opaque
/// header; states nothing.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub(crate) fn header_memctl<U: Unit>(h: &Code<U>) -> Memctl {
    Memctl::new(h.malloc, h.free, h.data)
}

/// `Ok` if the header is one cg-pcre2 wrote: the keyed check matches and
/// the lengths add up. Otherwise `PCRE2_ERROR_BADDATA`.
fn validate_in<U: Unit>(h: &Code<U>) -> (r: Result<(), c_int>)
    ensures
        r is Ok ==> written(*h) && lens_ok::<U>(spec_lens(*h)),
        r is Err ==> r == Err::<(), c_int>(codes::ERROR_BADDATA),
{
    let l = lens(h);
    let total = match size_of::<Code<U>>().checked_add(l.name_table_len) {
        Some(a) => match a.checked_add(l.bitmap_len) {
            Some(b) => b.checked_add(l.stream_len),
            None => None,
        },
        None => None,
    };
    let sums = match total {
        Some(t) => t == l.len,
        None => false,
    };
    proof {
        U::lemma_size();
    }
    if !check_matches(h)
        || l.version != LAYOUT_VERSION
        || (l.bitmap_len != 0 && l.bitmap_len != BITMAP_LEN)
        || !l.name_table_len.is_multiple_of(size_of::<U>())
        || !sums
        || l.len > isize::MAX as usize
    {
        return Err(codes::ERROR_BADDATA);
    }
    Ok(())
}

// A resolved code object's accessors.
impl<'a, U: Unit> CodeRef<'a, U> {
    /// The header.
    pub(crate) fn header(&self) -> &'a Code<U> {
        self.header
    }

    /// The compiled pattern.
    pub(crate) fn regex(&self) -> &Arc<Regex<U>> {
        &self.regex
    }

    /// The allocator the block came from.
    pub(crate) fn memctl(&self) -> Memctl {
        header_memctl(self.header)
    }

    /// `PCRE2_INFO_SIZE`: the bytes of the whole block.
    pub(crate) fn size(&self) -> usize {
        lens(self.header).len
    }

    /// The name table inside the block (upstream's layout for the
    /// width), which lives as long as the block does.
    pub(crate) fn name_table(&self) -> &'a [U] {
        self.names
    }

    /// The first code unit bitmap inside the block, if the pattern has one.
    pub(crate) fn first_bitmap(&self) -> Option<&'a [u8; BITMAP_LEN]> {
        let l = lens(self.header);
        let start = l.name_table_len;
        let end = start.checked_add(l.bitmap_len)?;
        if end > self.tail.len() {
            return None;
        }
        let bytes: &'a [u8] = vstd::slice::slice_subrange(self.tail, start, end);
        <&[u8; BITMAP_LEN]>::try_from(bytes).ok()
    }
}

/// The magic word of a live code object of `U`'s width ([`Code::MAGIC`]).
pub(crate) uninterp spec fn code_magic<U>() -> u64;

/// [`Code::MAGIC`].
///
/// Trusted (verus/theorems/CE5.md, S-ce9): `width::magic` is a
/// `from_be_bytes`, which Verus does not evaluate, so the value is named,
/// not stated.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn magic_word<U: Unit>() -> (r: u64)
    ensures
        r == code_magic::<U>(),
{
    Code::<U>::MAGIC
}

/// The C caller's code pointer argument at one call: NULL, or a live code
/// object of `U`'s width from this library (or a bytewise copy of all
/// `PCRE2_INFO_SIZE` bytes of one) that nothing frees or writes during
/// the call except through its atomic JIT modes. When it is non-NULL and
/// aligned for a `Code<U>`, its first 8 bytes hold `magic` during the
/// call.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
#[verifier::reject_recursive_types(U)]
pub(crate) tracked struct CCode<U> {
    ghost ptr: *const Code<U>,
    ghost magic: u64,
    ghost header: Code<U>,
}

impl<U> CCode<U> {
    /// The pointer C passed.
    pub(crate) closed spec fn ptr(self) -> *const Code<U> {
        self.ptr
    }

    /// The first 8 bytes at the pointer during the call.
    pub(crate) closed spec fn magic(self) -> u64 {
        self.magic
    }

    /// The header at the pointer during the call, when it is live.
    pub(crate) closed spec fn header(self) -> Code<U> {
        self.header
    }

    /// The header is live: non-NULL, aligned, with the width's magic word.
    pub(crate) open spec fn is_live(self) -> bool {
        &&& self.ptr()@.addr != 0
        &&& self.ptr()@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0
        &&& self.magic() == code_magic::<U>()
    }

    /// Trusted (verus/theorems/CE5.md, S-ce9, the C contract of a code
    /// pointer): a non-NULL, aligned pointer whose first 8 bytes hold the
    /// width's code magic word is a code object block of at least
    /// `size_of::<Code<U>>()` bytes, whose header (valid for any bit
    /// pattern) the C caller lends while the token is borrowed.
    pub(crate) axiom fn live<'a>(tracked &'a self) -> (tracked r: &'a PointsTo<Code<U>>)
        requires
            self.is_live(),
        ensures
            r.ptr() == self.ptr() as *mut Code<U>,
            r.is_init(),
            r.value() == self.header(),
    ;
}

impl<U> object::CToken for &CCode<U> {
    type Args = *const Code<U>;

    open spec fn minted(self, p: *const Code<U>) -> bool {
        self.ptr() == p
    }
}

impl<U> object::CToken for CCode<U> {
    type Args = *const Code<U>;

    open spec fn minted(self, p: *const Code<U>) -> bool {
        self.ptr() == p
    }
}

/// The token of a code pointer argument (verus/theorems/CE5.md, S-ce9),
/// from [`object::c_mint`], borrowed for `'a`. Only an `extern "C"` body
/// calls it, with its own argument, or a shim the body calls with that
/// argument unchanged: [`resolve`], for the entry points that do not mint their
/// own yet, and `matching::begin_taking`, for
/// `pcre2_match`, `pcre2_jit_match` and `pcre2_dfa_match`.
/// `matching::match_entry_checked` mints none: `pcre2_jit_match` passes
/// it the token it minted. A second mint
/// for the same argument in one call (`pcre2_jit_match`) is another
/// shared borrow of an object the contract says is unchanged.
///
/// # Safety
///
/// `p` is NULL or a live code object of `U`'s width from this library, or
/// a bytewise copy of all `PCRE2_INFO_SIZE` bytes of one, that nothing
/// frees or writes (other than through the atomic JIT modes) while the
/// token is borrowed.
#[inline(always)]
pub(crate) unsafe fn c_code<'a, U>(p: *const Code<U>) -> (r: Tracked<&'a CCode<U>>)
    ensures
        r@.ptr() == p,
{
    // SAFETY: the caller contract above.
    unsafe { object::c_mint(p) }
}

/// Reads the magic word of a non-NULL, aligned code pointer.
///
/// Trusted (verus/theorems/CE5.md, S-ce9): the C contract gives at least
/// its 8 bytes.
///
/// # Safety
///
/// `tok` is the token of `p` ([`c_code`]'s contract).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
#[allow(unused_variables)]
unsafe fn magic_of<U>(p: *const Code<U>, Tracked(tok): Tracked<&CCode<U>>) -> (m: u64)
    requires
        tok.ptr() == p,
        p@.addr != 0,
        p@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0,
    ensures
        m == tok.magic(),
{
    // SAFETY: non-NULL and aligned; the caller contract gives at least
    // the 8 bytes of the magic word.
    unsafe { p.cast::<u64>().read() }
}

/// `<*const Code<U>>::is_aligned`.
///
/// Trusted (verus/theorems/CE5.md, S-ce9): the address modulo
/// `align_of::<Code<U>>()`, as `<*mut T>::is_aligned` (S-cc12).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn code_aligned<U>(p: *const Code<U>) -> (r: bool)
    ensures
        r == (p@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0),
{
    p.is_aligned()
}

/// The header at `p`, after the NULL, alignment and magic checks:
/// `PCRE2_ERROR_NULL`, or `PCRE2_ERROR_BADMAGIC` for a pointer not aligned
/// for a code object or without the magic word of the width.
pub(crate) fn header_in<U: Unit>(p: *const Code<U>, Tracked(tok): Tracked<&CCode<U>>) -> (r: Result<&Code<U>, c_int>)
    requires
        tok.ptr() == p,
    ensures
        p@.addr == 0 ==> r == Err::<&Code<U>, c_int>(codes::ERROR_NULL),
        p@.addr != 0 && !tok.is_live() ==> r == Err::<&Code<U>, c_int>(codes::ERROR_BADMAGIC),
        r is Ok <==> tok.is_live(),
        r matches Ok(h) ==> *h == tok.header(),
{
    if p.is_null() {
        return Err(codes::ERROR_NULL);
    }
    if !code_aligned(p) {
        return Err(codes::ERROR_BADMAGIC);
    }
    // SAFETY: `tok` is `p`'s token, and `p` is non-NULL and aligned.
    if unsafe { magic_of(p, Tracked(tok)) } != magic_word::<U>() {
        return Err(codes::ERROR_BADMAGIC);
    }
    // The magic word matched, so (the token's contract) this is a code
    // object block of this width of at least size_of::<Code<U>>() bytes;
    // it is aligned, and every field of Code is valid for any bit pattern.
    Ok(ptr_ref(p, Tracked(tok.live())))
}

/// `m` is the code magic word of a width other than `U`'s.
pub(crate) open spec fn other_width_code<U>(m: u64) -> bool {
    &&& m != code_magic::<U>()
    &&& (m == code_magic::<u8>() || m == code_magic::<u16>() || m == code_magic::<u32>())
}

/// [`other_width_code`], from the three widths' [`magic_word`]s.
#[inline(always)]
fn is_other_width_code<U: Unit>(m: u64) -> (r: bool)
    ensures
        r == other_width_code::<U>(m),
{
    m != magic_word::<U>() && (m == magic_word::<u8>() || m == magic_word::<u16>() || m == magic_word::<u32>())
}

/// Upstream's refusal of a non-NULL code pointer that is not live:
/// `PCRE2_ERROR_BADMODE` for an aligned block holding another width's
/// code magic word (every width's code shares upstream's magic number,
/// and the width is checked after it), else `PCRE2_ERROR_BADMAGIC`.
pub(crate) open spec fn refusal<U>(tok: CCode<U>) -> c_int {
    if tok.ptr()@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0 && other_width_code::<U>(
        tok.magic(),
    ) {
        codes::ERROR_BADMODE
    } else {
        codes::ERROR_BADMAGIC
    }
}

/// Upstream's mode check, for the entry points that make it
/// (`pcre2_match`, `pcre2_dfa_match`, `pcre2_pattern_info`,
/// `pcre2_callout_enumerate`), and for cg-pcre2's `pcre2_jit_match` and
/// `pcre2_substitute`, which inherit it from `pcre2_match`'s path
/// (upstream's `pcre2_substitute` reaches it through `pcre2_match`, and
/// its `pcre2_jit_match` checks nothing):
/// `rc`, a [`resolve_in`] error for `p`, except that `PCRE2_ERROR_BADMAGIC`
/// for a pointer that is not live becomes [`refusal`]'s code.
pub(crate) fn mode_in<U: Unit>(p: *const Code<U>, rc: c_int, Tracked(tok): Tracked<&CCode<U>>) -> (r: c_int)
    requires
        tok.ptr() == p,
    ensures
        rc == codes::ERROR_BADMAGIC && p@.addr != 0 && !tok.is_live() ==> r == refusal::<U>(*tok),
        rc != codes::ERROR_BADMAGIC || p@.addr == 0 ==> r == rc,
{
    if rc != codes::ERROR_BADMAGIC || p.is_null() || !code_aligned(p) {
        return rc;
    }
    // SAFETY: `tok` is `p`'s token, and `p` is non-NULL and aligned.
    if is_other_width_code::<U>(unsafe { magic_of(p, Tracked(tok)) }) {
        codes::ERROR_BADMODE
    } else {
        rc
    }
}

/// The `PCRE2_JIT_*` modes recorded in `header`
/// (`header.jit_modes.load(Relaxed)`), for `pcre2_jit_match`: the word
/// `jit.rs`'s `recorded_modes` reads through a resolved code object, read
/// from the header [`header_in`] lends, with no registry lookup.
///
/// Trusted (verus/theorems/CR2.md, S-cr5): an atomic load, which Verus
/// does not model here; it states no value.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub(crate) fn header_modes<U: Unit>(header: &Code<U>) -> u32 {
    header.jit_modes.load(Ordering::Relaxed)
}

/// The `n` bytes after the header at `p`
/// (`slice::from_raw_parts(p.cast::<u8>().add(size_of::<Code<U>>()), n)`).
///
/// Trusted (verus/theorems/CE5.md, S-ce10): the token's contract gives a
/// code object block, or a bytewise copy of all `PCRE2_INFO_SIZE` bytes of
/// one, unchanged while the token is borrowed; a header cg-pcre2 wrote names
/// its block's length, so the `len - size_of::<Code<U>>()` bytes after
/// the header are inside it.
///
/// # Safety
///
/// `tok` is `p`'s token ([`c_code`]'s contract).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn tail_bytes<U: Unit>(p: *const Code<U>, n: usize, Tracked(tok): Tracked<&CCode<U>>) -> (r: &[u8])
    requires
        tok.ptr() == p,
        tok.is_live(),
        written(tok.header()),
        lens_ok::<U>(spec_lens(tok.header())),
        n == spec_lens(tok.header()).len - vstd::layout::size_of::<Code<U>>(),
    ensures
        r@.len() == n,
{
    // SAFETY: the contract above; the tail follows the header inside the
    // block.
    let start = unsafe { p.cast::<u8>().add(size_of::<Code<U>>()) };
    // SAFETY: `n` readable bytes at `start`, inside the block, which
    // nothing writes while the borrow lives.
    unsafe { core::slice::from_raw_parts(start, n) }
}

/// The first `units` units after the header at `p`, the name table
/// (`slice::from_raw_parts(start.cast::<U>(), units)`).
///
/// Trusted (verus/theorems/CE5.md, S-ce10), as [`tail_bytes`]: the
/// units are inside the tail; the block is aligned for the header, whose
/// size is a multiple of every unit's alignment, so they are aligned; any
/// bit pattern is a valid unit.
///
/// # Safety
///
/// As [`tail_bytes`].
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn names_of<U: Unit>(p: *const Code<U>, units: usize, Tracked(tok): Tracked<&CCode<U>>) -> (r: &[U])
    requires
        tok.ptr() == p,
        tok.is_live(),
        written(tok.header()),
        lens_ok::<U>(spec_lens(tok.header())),
        units * vstd::layout::size_of::<U>() <= spec_lens(tok.header()).len - vstd::layout::size_of::<Code<U>>(),
    ensures
        r@.len() == units,
{
    // SAFETY: the contract above.
    let start = unsafe { p.cast::<u8>().add(size_of::<Code<U>>()) };
    // SAFETY: as above.
    unsafe { core::slice::from_raw_parts(start.cast::<U>(), units) }
}

/// The tail of the block at `p`, and the name table at its start as
/// units, for a header cg-pcre2 wrote.
fn tail_in<'a, U: Unit>(p: *const Code<U>, header: &'a Code<U>, Tracked(tok): Tracked<&'a CCode<U>>) -> (r: (&'a [u8], &'a [U]))
    requires
        tok.ptr() == p,
        tok.is_live(),
        *header == tok.header(),
        written(*header),
        lens_ok::<U>(spec_lens(*header)),
    ensures
        r.0@.len() == spec_lens(*header).len - vstd::layout::size_of::<Code<U>>(),
{
    let l = lens(header);
    let n = l.len.saturating_sub(size_of::<Code<U>>());
    // SAFETY: `tok` is the code's token, live, for a header cg-pcre2 wrote.
    let tail = unsafe { tail_bytes(p, n, Tracked(tok)) };
    proof {
        U::lemma_size();
    }
    let units = (if l.name_table_len < n { l.name_table_len } else { n }) / size_of::<U>();
    proof {
        let s = size_of::<U>() as int;
        let m = if l.name_table_len < n { l.name_table_len as int } else { n as int };
        assert(units as int * s <= m) by (nonlinear_arith)
            requires
                units as int == m / s,
                s > 0,
                m >= 0,
        ;
    }
    // SAFETY: as for `tail`.
    let names = unsafe { names_of(p, units, Tracked(tok)) };
    (tail, names)
}

/// [`registry::get`]: the pattern of the original registered at `p` with
/// the header's tail hash.
///
/// Trusted (verus/theorems/CE5.md, S-ce10): the registry is a sharded
/// `RwLock<HashMap>` of `Arc`s, which Verus does not model. An address
/// registered with its tail hash holds the original (or a copy of the
/// same pattern, where the original was released with plain `free()`),
/// whose header [`create`] wrote. That is the C caller's premise, not
/// something the registry checks: a block that lands at a registered
/// address after its original was released with plain `free()`, with an
/// intact `tail_hash` field but other fields changed, counts as the
/// original too.
#[verifier::external_body]
#[inline(always)]
fn original_of<U: Unit>(
    p: *const Code<U>,
    header: &Code<U>,
    Tracked(seen): Tracked<&Resource<registry::Mono>>,
    Ghost(n): Ghost<nat>,
) -> (r: Option<Arc<Regex<U>>>)
    requires
        registry::seen(*seen, registry::the_epoch::<U>(), n),
    ensures
        r is Some ==> written(*header) && lens_ok::<U>(spec_lens(*header)),
{
    registry::get::<U>(p.addr(), header.tail_hash, Tracked(seen), Ghost(n))
}

/// The cached pattern for a copy's tail, and the tail hash it was cached
/// under (`cache::Lru::get` under the cache's lock): from the cache of
/// `PCRE2_MATCH_INVALID_UTF` patterns when `invalid`.
///
/// Trusted (verus/theorems/CE5.md, S-ce10): the cache is a `Mutex` over
/// a `HashMap`, which Verus does not model; it states nothing.
#[verifier::external_body]
#[inline(always)]
fn cache_lookup<U: Unit>(tail: &[u8], invalid: bool) -> Option<(Arc<Regex<U>>, u64)> {
    cache::lock::<U>(invalid).get(tail)
}

/// Caches `regex` for a copy's tail under its tail hash
/// (`cache::Lru::insert` under the cache's lock), in the cache of
/// `PCRE2_MATCH_INVALID_UTF` patterns when `invalid`.
///
/// Trusted (verus/theorems/CE5.md, S-ce10), as [`cache_lookup`].
#[verifier::external_body]
#[inline(always)]
fn cache_insert<U: Unit>(tail: &[u8], hash: u64, regex: &Arc<Regex<U>>, invalid: bool) {
    cache::lock::<U>(invalid).insert(tail, hash, regex);
}

/// Whether `a` and `b` hold the same bytes (`a == b`, against vstd's
/// contract for `==` on slices).
fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    let r = a == b;
    proof {
        if r {
            assert(a@ =~= b@);
        }
    }
    r
}

/// The pattern of the copy whose (validated) header has fields `l` and
/// whose tail is `tail`: from the cache, or recompiled from the tail's
/// stream. Either way the tail must have the keyed hash the header names,
/// and a recompiled pattern must give back the whole tail.
///
/// With `invalid` (the header records that `pcre2_jit_compile` set
/// `PCRE2_MATCH_INVALID_UTF`), that pattern's [`invalid_variant`].
fn copy_regex<U: Unit>(tail: &[u8], l: Lens, invalid: bool) -> (r: Result<Arc<Regex<U>>, c_int>) {
    let plain = copy_plain::<U>(tail, l)?;
    if invalid {
        invalid_variant(tail, l.tail_hash, plain)
    } else {
        Ok(plain)
    }
}

/// [`copy_regex`]'s pattern as its stream compiles.
fn copy_plain<U: Unit>(tail: &[u8], l: Lens) -> (r: Result<Arc<Regex<U>>, c_int>) {
    if let Some((re, hash)) = cache_lookup::<U>(tail, false) {
        return if hash == l.tail_hash {
            Ok(re)
        } else {
            Err(codes::ERROR_BADDATA)
        };
    }
    let regex = Arc::new(validated::<U>(tail, l)?);
    cache_insert::<U>(tail, l.tail_hash, &regex, false);
    Ok(regex)
}

/// The pattern recompiled from the stream in `tail`, the tail of a
/// validated header with fields `l`: the tail must have the keyed hash
/// the header names, and the pattern must give back the whole tail.
/// `PCRE2_ERROR_BADDATA` otherwise (`PCRE2_ERROR_NOMEMORY` if memory runs
/// out).
fn validated<U: Unit>(tail: &[u8], l: Lens) -> (r: Result<Regex<U>, c_int>)
    ensures
        r matches Err(e) ==> e == codes::ERROR_BADDATA || e == codes::ERROR_NOMEMORY,
{
    if tail_hash(tail) != l.tail_hash {
        return Err(codes::ERROR_BADDATA);
    }
    let start = match l.name_table_len.checked_add(l.bitmap_len) {
        Some(s) => s,
        None => return Err(codes::ERROR_BADDATA),
    };
    if start > tail.len() {
        return Err(codes::ERROR_BADDATA);
    }
    let stream = vstd::slice::slice_subrange(tail, start, tail.len());
    // Compiled without the cache lock held: a compile can be slow.
    let regex = match serialize::decode_as::<U>(stream, 1) {
        Ok(mut v) => {
            if v.len() != 1 {
                return Err(codes::ERROR_BADDATA);
            }
            match v.pop() {
                Some(re) => re,
                None => return Err(codes::ERROR_BADDATA),
            }
        },
        Err(e) => {
            return Err(if e == codes::ERROR_NOMEMORY {
                codes::ERROR_NOMEMORY
            } else {
                codes::ERROR_BADDATA
            });
        },
    };
    let expected = match build_tail(&regex) {
        Ok((t, _, _, _)) => t,
        Err(_) => return Err(codes::ERROR_NOMEMORY),
    };
    if !bytes_eq(expected.as_slice(), tail) {
        return Err(codes::ERROR_BADDATA);
    }
    Ok(regex)
}

/// The first use of a code object a lazy decode made (LD1), at `p` with
/// validated header `header`, its fields `l` and tail `tail`: its pattern
/// is compiled and must give back the whole tail ([`validated`]) and the
/// capture count the header holds from the stream, and is then registered
/// as the original's, which every later use finds, and the header records
/// that it was. A stream that fails this is
/// `PCRE2_ERROR_BADSERIALIZEDDATA` (its code stays pending); running out
/// of memory is `PCRE2_ERROR_NOMEMORY`.
fn first_use<U: Unit>(p: *const Code<U>, header: &Code<U>, tail: &[u8], l: Lens) -> (r: Result<Arc<Regex<U>>, c_int>)
    ensures
        r matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA || e == codes::ERROR_NOMEMORY,
{
    let regex = match validated::<U>(tail, l) {
        Ok(re) => re,
        Err(e) => {
            return Err(if e == codes::ERROR_NOMEMORY {
                codes::ERROR_NOMEMORY
            } else {
                codes::ERROR_BADSERIALIZEDDATA
            });
        },
    };
    if regex.capture_count() != l.captures {
        return Err(codes::ERROR_BADSERIALIZEDDATA);
    }
    let regex = Arc::new(regex);
    if !registry::insert::<U>(p.addr(), l.tail_hash, Arc::clone(&regex)) {
        return Err(codes::ERROR_NOMEMORY);
    }
    mark_used(header);
    Ok(regex)
}

/// Whether `pcre2_jit_compile`'s `PCRE2_JIT_INVALID_UTF` gives `regex` a
/// pattern compiled again: a UTF pattern without
/// `PCRE2_MATCH_INVALID_UTF`. Upstream sets the option on a pattern that
/// is not UTF too, where it changes no `pcre2_match` result; cg-pcre2's
/// compile would make that pattern UTF, so it keeps its pattern and the
/// header's bit answers for it (`pcre2_pattern_info`, `pcre2_dfa_match`).
pub(crate) fn wants_invalid_utf<U: Unit>(regex: &Regex<U>) -> bool {
    let all = regex.info_current().all_options;
    all & cg_pcre2::options::UTF != 0 && all & cg_pcre2::options::MATCH_INVALID_UTF == 0
}

/// `regex` compiled again with `PCRE2_MATCH_INVALID_UTF`, as
/// `pcre2_jit_compile`'s `PCRE2_JIT_INVALID_UTF` sets it upstream: the
/// same pattern and compile context, without the recursion guard, which
/// the first compile already asked. `PCRE2_ERROR_NOMEMORY` if it runs out
/// of memory; the pattern compiled once, so no other error is expected,
/// and one is `PCRE2_ERROR_INTERNAL`.
pub(crate) fn with_invalid_utf<U: Unit>(regex: &Regex<U>) -> (r: Result<Regex<U>, c_int>)
    ensures
        r matches Err(rc) ==> rc == codes::ERROR_NOMEMORY || rc == codes::ERROR_INTERNAL,
{
    let o = regex.options();
    let options = cg_pcre2::CompileOptions {
        options: o.options | cg_pcre2::options::MATCH_INVALID_UTF,
        recursion_guard: None,
        ..o.clone()
    };
    match Regex::<U>::new(regex.pattern(), &options) {
        Ok(re) => Ok(re),
        Err(e) => Err(if e.code == codes::ERROR_NOMEMORY || e.code == codes::ERROR_HEAP_FAILED {
            codes::ERROR_NOMEMORY
        } else {
            codes::ERROR_INTERNAL
        }),
    }
}

/// The pattern of a bytewise copy whose header records that
/// `pcre2_jit_compile` set `PCRE2_MATCH_INVALID_UTF`, from `plain`, the
/// one its stream compiles to: compiled again with the option
/// ([`with_invalid_utf`]) when [`wants_invalid_utf`], through its own
/// cache, else `plain`.
fn invalid_variant<U: Unit>(tail: &[u8], hash: u64, plain: Arc<Regex<U>>) -> (r: Result<Arc<Regex<U>>, c_int>) {
    if !wants_invalid_utf(&plain) {
        return Ok(plain);
    }
    if let Some((re, h)) = cache_lookup::<U>(tail, true) {
        return if h == hash {
            Ok(re)
        } else {
            Err(codes::ERROR_BADDATA)
        };
    }
    let regex = Arc::new(with_invalid_utf(&plain)?);
    cache_insert::<U>(tail, hash, &regex, true);
    Ok(regex)
}

/// The rest of [`resolve_in`] once the header is checked: the original
/// (by address and tail hash) or a validated bytewise copy.
fn resolve_checked<'a, U: Unit>(p: *const Code<U>, header: &'a Code<U>, Tracked(tok): Tracked<&'a CCode<U>>) -> (r:
    Result<CodeRef<'a, U>, c_int>)
    requires
        tok.ptr() == p,
        tok.is_live(),
        *header == tok.header(),
{
    // This answer is recorded under no epoch, but the registry is asked
    // only with the token of one read first, as every lookup is.
    let (_epoch, Tracked(seen)) = registry::epoch::<U>();
    if let Some(regex) = original_of(p, header, Tracked(&seen), Ghost(_epoch as nat)) {
        let (tail, names) = tail_in(p, header, Tracked(tok));
        return Ok(CodeRef { header, tail, names, regex });
    }
    validate_in(header)?;
    let (tail, names) = tail_in(p, header, Tracked(tok));
    let l = lens(header);
    if l.origin == p.addr() {
        // A lazy decode's original, not yet registered (a bytewise copy of
        // one is at another address). Its mode word is still 0:
        // pcre2_jit_compile resolves it (this first use) before
        // add_invalid_utf swaps its pattern.
        let regex = first_use::<U>(p, header, tail, l)?;
        return Ok(CodeRef { header, tail, names, regex });
    }
    let invalid = header_modes(header) & crate::jit::JIT_INVALID_UTF != 0;
    let regex = copy_regex::<U>(tail, l, invalid)?;
    Ok(CodeRef { header, tail, names, regex })
}

/// Borrows the code object at `p` with its compiled pattern. NULL is
/// `PCRE2_ERROR_NULL`, a pointer without the magic word of the width
/// `PCRE2_ERROR_BADMAGIC`, and a bytewise copy that does not validate
/// `PCRE2_ERROR_BADDATA` (`PCRE2_ERROR_NOMEMORY` if recompiling a copy
/// runs out of memory).
pub(crate) fn resolve_in<'a, U: Unit>(p: *const Code<U>, Tracked(tok): Tracked<&'a CCode<U>>) -> (r: Result<CodeRef<'a, U>, c_int>)
    requires
        tok.ptr() == p,
    ensures
        p@.addr == 0 ==> r == Err::<CodeRef<'a, U>, c_int>(codes::ERROR_NULL),
        p@.addr != 0 && !tok.is_live() ==> r == Err::<CodeRef<'a, U>, c_int>(codes::ERROR_BADMAGIC),
        r is Ok ==> tok.is_live(),
{
    let header = header_in(p, Tracked(tok))?;
    resolve_checked(p, header, Tracked(tok))
}

/// `PCRE2_JIT_INVALID_UTF`'s change to the code object at `p`, resolved as
/// `code`, for `pcre2_jit_compile` (upstream sets `PCRE2_MATCH_INVALID_UTF`
/// in the pattern). When the pattern [`wants_invalid_utf`], it is compiled
/// again with the option, and an original's registry entry takes the new
/// pattern if it still holds the one `code` resolved ([`registry::swap`]):
/// the epoch bump drops every cached answer, so each later call sees the
/// new pattern, and a match already running keeps its own. A bytewise
/// copy's pattern changes through its header ([`copy_regex`]), which the
/// caller writes. `PCRE2_ERROR_NOMEMORY` (or `PCRE2_ERROR_INTERNAL`) if the
/// compile fails, with nothing changed.
pub(crate) fn add_invalid_utf<U: Unit>(p: *const Code<U>, code: &CodeRef<'_, U>) -> (r: c_int)
    ensures
        r == 0 || r == codes::ERROR_NOMEMORY || r == codes::ERROR_INTERNAL,
{
    if !wants_invalid_utf(code.regex()) {
        return 0;
    }
    let regex = match with_invalid_utf(code.regex()) {
        Ok(re) => Arc::new(re),
        Err(rc) => return rc,
    };
    // The pattern that comes out is dropped here, outside the lock.
    let _out = registry::swap::<U>(p.addr(), lens(code.header()).tail_hash, code.regex(), regex);
    0
}


/// What a match data block remembers of the code object its last match
/// call resolved through the registry ([`resolve_cached_in`]): the block's
/// address and tail hash, the registry's epoch then, and the address of
/// the pattern it found. A slot of this thread's cache (`local`) records
/// the same four.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RegistryKey {
    addr: usize,
    hash: u64,
    epoch: u64,
    regex: usize,
}

/// Whether `a` and `b` are the same key (`==`, field by field).
#[inline(always)]
fn same_key(a: &RegistryKey, b: &RegistryKey) -> (r: bool)
    ensures
        r == (*a == *b),
{
    a.addr == b.addr && a.hash == b.hash && a.epoch == b.epoch && a.regex == b.regex
}

/// The address of the code object `k` was made for ([`key_addr`]).
pub(crate) closed spec fn spec_key_addr(k: RegistryKey) -> usize {
    k.addr
}

/// The address of the code object `k` was made for.
#[inline(always)]
pub(crate) fn key_addr(k: &RegistryKey) -> (r: usize)
    ensures
        r == spec_key_addr(*k),
{
    k.addr
}

/// The address of `regex`'s pattern (`Arc::as_ptr`), which a key records.
///
/// Trusted (verus/theorems/CR11.md, S-ce10): vstd does not specify
/// `Arc::as_ptr`, and an `assume_specification` for it names the
/// unstable `Allocator` parameter; it states nothing about the value.
#[verifier::external_body]
#[inline(always)]
fn regex_addr<U: Unit>(regex: &Arc<Regex<U>>) -> usize {
    Arc::as_ptr(regex).addr()
}

/// [`resolve_in`]'s compiled pattern for the code object at `p`, for a
/// match call whose match data holds `held` (the pattern of its last call),
/// `lent` (the pattern its creation borrowed, taken while `held` is `None`)
/// and `key` (how the one it has was resolved), with [`resolve_in`]'s codes. The
/// header's NULL, alignment and magic checks run first, through the token
/// ([`header_in`]); [`resolve_cached_checked`] then reuses `held` when the
/// key still holds. Also returns the key for the answer: `None` for a
/// bytewise copy (whose pattern comes from the cache).
#[inline(always)]
pub(crate) fn resolve_cached_in<U: Unit>(
    p: *const Code<U>,
    held: &mut Option<Arc<Regex<U>>>,
    lent: &mut Option<Arc<Regex<U>>>,
    take: bool,
    key: &mut Option<RegistryKey>,
    Tracked(tok): Tracked<&CCode<U>>,
) -> (r: Result<Arc<Regex<U>>, c_int>)
    requires
        tok.ptr() == p,
    ensures
        p@.addr == 0 ==> r == Err::<Arc<Regex<U>>, c_int>(codes::ERROR_NULL),
        p@.addr != 0 && !tok.is_live() ==> r == Err::<Arc<Regex<U>>, c_int>(codes::ERROR_BADMAGIC),
        r is Ok ==> tok.is_live(),
{
    let header = header_in(p, Tracked(tok))?;
    resolve_cached_checked(p, header, held, lent, take, key, Tracked(tok))
}

/// The rest of [`resolve_cached_in`] once the header is checked. When `p`
/// and its header's tail hash are the key's, the key's pattern is `held`,
/// and the registry has had no change that bumps the epoch since (its
/// epoch is the key's), the registry would answer with `held` again, so that is the answer without
/// the lookup (#251): taken out of `held` when `take`, so that no
/// reference count changes (the caller puts it back), else cloned.
/// Otherwise, with `take`, the pattern its creation lent while `held` is
/// `None` (`lent`), under the same test; otherwise [`resolve_found`]: this
/// thread's cache, the registry, or [`resolve_checked`]. The epoch is read
/// first, and its token is what [`resolve_found`] needs to ask the registry
/// (CR11.md, step 2). The check stays in this body: called from verified
/// code after an `Option`, it made `begin_taking` spill a register on every
/// call (#525's instruction counts).
#[inline(always)]
#[allow(clippy::collapsible_if)] // Verus does not take `if let` chains.
pub(crate) fn resolve_cached_checked<U: Unit>(
    p: *const Code<U>,
    header: &Code<U>,
    held: &mut Option<Arc<Regex<U>>>,
    lent: &mut Option<Arc<Regex<U>>>,
    take: bool,
    key: &mut Option<RegistryKey>,
    Tracked(tok): Tracked<&CCode<U>>,
) -> (r: Result<Arc<Regex<U>>, c_int>)
    requires
        tok.ptr() == p,
        tok.is_live(),
        *header == tok.header(),
    ensures
        !take ==> *final(held) == *old(held),
        take && r is Ok ==> (*final(held)) is None,
{
    // The key is checked in place (`key` is the match data's own, rewritten
    // only when the answer changes), and `held` and `lent` each by its own
    // test: choosing between the two fields first, or copying the key in
    // and out for `resolve_found`, kept them out of registers and cost GNU
    // grep's shape about 30 instructions a call.
    let (epoch, Tracked(seen)) = registry::epoch::<U>();
    let current = RegistryKey { addr: p.addr(), hash: lens(header).tail_hash, epoch, regex: 0 };
    if let Some(k) = *key {
        if let Some(regex) = held.as_ref() {
            if same_key(&k, &RegistryKey { regex: regex_addr(regex), ..current }) {
                let regex = match held.take() {
                    Some(r) => {
                        if take {
                            r
                        } else {
                            let copy = Arc::clone(&r);
                            *held = Some(r);
                            copy
                        }
                    },
                    // Unreachable: `held` is `Some` here.
                    None => return Err(codes::ERROR_INTERNAL),
                };
                return Ok(regex);
            }
        }
    }
    // A match data that has matched nothing yet may hold the pattern its
    // pcre2_match_data_create_from_pattern borrowed (`lent`), which `key`
    // then describes; its first call takes that one, and gives it back
    // once it has its own otherwise.
    if take && held.is_none() {
        if let Some(k) = *key {
            if let Some(regex) = lent.as_ref() {
                if same_key(&k, &RegistryKey { regex: regex_addr(regex), ..current }) {
                    if let Some(regex) = lent.take() {
                        return Ok(regex);
                    }
                }
            }
        }
        return resolve_found(p, header, lent, take, key, epoch, Tracked(&seen), Tracked(tok));
    }
    resolve_found(p, header, held, take, key, epoch, Tracked(&seen), Tracked(tok))
}

/// [`resolve_cached_checked`] for a match
/// call (`check_in`), with the match data's own cache ([`MdCache`]) on
/// the held pattern's miss. A separate body, so that
/// `pcre2_match_data_create_from_pattern` (which never reaches the cache)
/// inlines [`resolve_cached_checked`] as before the cache, with no cache
/// argument to keep in a register.
///
/// The rest of [`resolve_cached_in`] once the header is checked. When `p`
/// and its header's tail hash are the key's, the key's pattern is `held`,
/// and the registry has had no change that bumps the epoch since (its
/// epoch is the key's), the registry would answer with `held` again, so that is the answer without
/// the lookup (#251): taken out of `held` when `take`, so that no
/// reference count changes (the caller puts it back), else cloned.
/// Otherwise, with `take`, the pattern its creation lent while `held` is
/// `None` (`lent`), under the same test; otherwise [`resolve_found`]: this
/// thread's cache, the registry, or [`resolve_checked`]. The epoch is read
/// first, and its token is what [`resolve_found`] needs to ask the registry
/// (CR11.md, step 2). The check stays in this body: called from verified
/// code after an `Option`, it made `begin_taking` spill a register on every
/// call (#525's instruction counts).
#[inline(always)]
#[allow(clippy::collapsible_if, clippy::too_many_arguments)] // Verus does not take `if let` chains.
pub(crate) fn resolve_cached_md<U: Unit>(
    p: *const Code<U>,
    header: &Code<U>,
    held: &mut Option<Arc<Regex<U>>>,
    lent: &mut Option<Arc<Regex<U>>>,
    take: bool,
    key: &mut Option<RegistryKey>,
    alt: &mut Option<Box<MdCache<U>>>,
    Tracked(tok): Tracked<&CCode<U>>,
) -> (r: Result<Arc<Regex<U>>, c_int>)
    requires
        tok.ptr() == p,
        tok.is_live(),
        *header == tok.header(),
    ensures
        !take ==> *final(held) == *old(held),
        take && r is Ok ==> (*final(held)) is None,
{
    // The key is checked in place (`key` is the match data's own, rewritten
    // only when the answer changes), and `held` and `lent` each by its own
    // test: choosing between the two fields first, or copying the key in
    // and out for `resolve_found`, kept them out of registers and cost GNU
    // grep's shape about 30 instructions a call.
    let (epoch, Tracked(seen)) = registry::epoch::<U>();
    let current = RegistryKey { addr: p.addr(), hash: lens(header).tail_hash, epoch, regex: 0 };
    if let Some(k) = *key {
        if let Some(regex) = held.as_ref() {
            if same_key(&k, &RegistryKey { regex: regex_addr(regex), ..current }) {
                let regex = match held.take() {
                    Some(r) => {
                        if take {
                            r
                        } else {
                            let copy = Arc::clone(&r);
                            *held = Some(r);
                            copy
                        }
                    },
                    // Unreachable: `held` is `Some` here.
                    None => return Err(codes::ERROR_INTERNAL),
                };
                return Ok(regex);
            }
        }
    }
    // A match data that has matched nothing yet may hold the pattern its
    // pcre2_match_data_create_from_pattern borrowed (`lent`), which `key`
    // then describes; its first call takes that one, and gives it back
    // once it has its own otherwise.
    if take && held.is_none() {
        if let Some(k) = *key {
            if let Some(regex) = lent.as_ref() {
                if same_key(&k, &RegistryKey { regex: regex_addr(regex), ..current }) {
                    if let Some(regex) = lent.take() {
                        return Ok(regex);
                    }
                }
            }
        }
        return resolve_found(p, header, lent, take, key, epoch, Tracked(&seen), Tracked(tok));
    }
    // The match data's own cache ([`MdCache`]) is read and made only here,
    // on the held pattern's miss, so that [`resolve_found`] (also the path
    // of a match data made per call) carries none of it.
    if take {
        if let Some(regex) = md_swap(alt, current.addr, current.hash, epoch, held, key) {
            return Ok(regex);
        }
    } else {
        md_expire(alt, epoch);
    }
    resolve_found(p, header, held, take, key, epoch, Tracked(&seen), Tracked(tok))
}

/// The rest of [`resolve_cached_checked`] when the match data does not hold
/// the pattern: this thread's cache, the registry, or [`resolve_checked`].
/// Out of line, so that the held pattern's path above stays a few
/// instructions with a small frame (GNU grep and PHP's preg_split take it on
/// every call). `held` is the match data's pattern: its `code`, or, on the
/// first call of one that has matched nothing yet, the pattern its
/// pcre2_match_data_create_from_pattern borrowed (`lent`), which `key`
/// then describes.
///
/// With `take`, `held` is given back to this thread's cache on success
/// and left `None`; without `take`, or on an error, it is unchanged.
#[inline(never)]
#[allow(clippy::collapsible_if)] // Verus does not take `if let` chains.
#[allow(clippy::too_many_arguments)]
fn resolve_found<U: Unit>(
    p: *const Code<U>,
    header: &Code<U>,
    held: &mut Option<Arc<Regex<U>>>,
    take: bool,
    key: &mut Option<RegistryKey>,
    epoch: u64,
    Tracked(seen): Tracked<&Resource<registry::Mono>>,
    Tracked(tok): Tracked<&CCode<U>>,
) -> (r: Result<Arc<Regex<U>>, c_int>)
    requires
        tok.ptr() == p,
        tok.is_live(),
        *header == tok.header(),
        registry::seen(*seen, registry::the_epoch::<U>(), epoch as nat),
    ensures
        !take || r is Err ==> *final(held) == *old(held),
        take && r is Ok ==> (*final(held)) is None,
{
    // This thread's cache and the registry's check may make a
    // RandomState (`guard_unprepared`).
    crate::prepare_cancel();
    let current = RegistryKey {
        addr: p.addr(),
        hash: lens(header).tail_hash,
        epoch,
        regex: 0,
    };
    let old_key = *key;
    if take {
        if let Some(k) = old_key {
            let matched = match held.as_ref() {
                Some(regex) => same_key(&k, &RegistryKey { regex: regex_addr(regex), ..current }),
                None => false,
            };
            if matched {
                if let Some(regex) = held.take() {
                    return Ok(regex);
                }
            }
        }
        // The pattern comes from this thread's cache when it holds it,
        // lent rather than cloned, and the match data's previous pattern
        // goes back there in the same visit.
        let old_key = if held.is_some() { old_key } else { None };
        let held_at = match held.as_ref() {
            Some(regex) => regex_addr(regex),
            None => 0,
        };
        let visit = local::Exchange { key: current, held_at, held_key: old_key };
        if let Some(regex) = local::with(visit, held) {
            *key = Some(RegistryKey { regex: regex_addr(&regex), ..current });
            return Ok(regex);
        }
    }
    resolve_registry(p, header, held, take, key, current, Tracked(seen), Tracked(tok))
}

/// What `pcre2_match_data_create_from_pattern` takes from a code object:
/// its pattern, or for a lazy decode's code not used yet (LD1) the
/// capture count its stream gave, which sizes the block without a compile.
#[verifier::reject_recursive_types(U)]
pub(crate) enum MdPattern<U: Unit> {
    /// The pattern, lent as [`resolve_cached_in`] with `take` lends it.
    Found(Arc<Regex<U>>),
    /// A pending code's stored capture count.
    Pending(u32),
}

/// [`resolve_cached_in`] with `take`, for a match data that holds nothing
/// yet (`pcre2_match_data_create_from_pattern`), except that a pending
/// code (LD1) is not compiled: the capture count its header holds comes
/// back. A pending code is a lazy decode's original (its header names its
/// own address) not used yet; any other code costs one compare of the
/// header's origin here. `key` is set as [`resolve_cached_in`] sets it.
pub(crate) fn resolve_for_md<U: Unit>(
    p: *const Code<U>,
    key: &mut Option<RegistryKey>,
    Tracked(tok): Tracked<&CCode<U>>,
) -> (r: Result<MdPattern<U>, c_int>)
    requires
        tok.ptr() == p,
    ensures
        p@.addr == 0 ==> r == Err::<MdPattern<U>, c_int>(codes::ERROR_NULL),
        p@.addr != 0 && !tok.is_live() ==> r == Err::<MdPattern<U>, c_int>(codes::ERROR_BADMAGIC),
        r is Ok ==> tok.is_live(),
{
    let header = header_in(p, Tracked(tok))?;
    let l = lens(header);
    // Neither this thread's cache nor the registry holds a pending code.
    if pending_original(p, header) {
        return Ok(MdPattern::Pending(l.captures));
    }
    let (epoch, Tracked(seen)) = registry::epoch::<U>();
    // This thread's cache and the registry's check may make a
    // RandomState (`guard_unprepared`).
    crate::prepare_cancel();
    let current = RegistryKey { addr: p.addr(), hash: l.tail_hash, epoch, regex: 0 };
    let mut none: Option<Arc<Regex<U>>> = None;
    let visit = local::Exchange { key: current, held_at: 0, held_key: None };
    if let Some(regex) = local::with(visit, &mut none) {
        *key = Some(RegistryKey { regex: regex_addr(&regex), ..current });
        return Ok(MdPattern::Found(regex));
    }
    if let Some(regex) = original_of(p, header, Tracked(&seen), Ghost(epoch as nat)) {
        let found = RegistryKey { regex: regex_addr(&regex), ..current };
        let mut unused: Option<Arc<Regex<U>>> = None;
        local::with::<U, _>(local::Lend { key: found }, &mut unused);
        *key = Some(found);
        return Ok(MdPattern::Found(regex));
    }
    let code = resolve_checked(p, header, Tracked(tok))?;
    *key = None;
    Ok(MdPattern::Found(Arc::clone(code.regex())))
}

/// The rest of [`resolve_found`] when this thread's cache does not lend
/// the pattern: the registry, or [`resolve_checked`], with
/// [`resolve_found`]'s contract. `current` is the key for `p` at the
/// epoch [`resolve_found`] was given, its pattern not yet known. Out of
/// line, so that the cache's path keeps a small frame: a match data used
/// with patterns in turn (PHP's) takes the cache's path on every call.
#[cold]
#[inline(never)]
#[allow(clippy::collapsible_if)] // Verus does not take `if let` chains.
#[allow(clippy::too_many_arguments)]
fn resolve_registry<U: Unit>(
    p: *const Code<U>,
    header: &Code<U>,
    held: &mut Option<Arc<Regex<U>>>,
    take: bool,
    key: &mut Option<RegistryKey>,
    current: RegistryKey,
    Tracked(seen): Tracked<&Resource<registry::Mono>>,
    Tracked(tok): Tracked<&CCode<U>>,
) -> (r: Result<Arc<Regex<U>>, c_int>)
    requires
        tok.ptr() == p,
        tok.is_live(),
        *header == tok.header(),
        registry::seen(*seen, registry::the_epoch::<U>(), current.epoch as nat),
    ensures
        !take || r is Err ==> *final(held) == *old(held),
        take && r is Ok ==> (*final(held)) is None,
{
    let old_key = *key;
    // The registry's answer is recorded in this thread's cache, to come
    // back to on its release.
    let (regex, found) = match original_of(p, header, Tracked(seen), Ghost(current.epoch as nat)) {
        Some(regex) => {
            let found = RegistryKey { regex: regex_addr(&regex), ..current };
            if take {
                let mut none = None;
                local::with::<U, _>(local::Lend { key: found }, &mut none);
            }
            (regex, Some(found))
        },
        None => {
            let code = resolve_checked(p, header, Tracked(tok))?;
            (Arc::clone(code.regex()), None)
        },
    };
    // The match data's previous pattern goes back to this thread's
    // cache, now that the call has its own (the caller puts the answer
    // into the match data).
    if take {
        if let Some(previous) = held.take() {
            give_back(previous, old_key);
        }
    }
    *key = found;
    Ok(regex)
}

/// Releases `regex`, a match data's pattern found as `key` (its
/// `code_key`), into this thread's cache when it was lent from there
/// ([`local::GiveBack`]), and otherwise drops it.
#[inline(always)]
pub(crate) fn give_back<U: Unit>(regex: Arc<Regex<U>>, key: Option<RegistryKey>) {
    if let Some(key) = key {
        let at = regex_addr(&regex);
        let mut none = None;
        local::with(local::GiveBack { regex, at, key }, &mut none);
    }
}

} // verus!

verus! {

/// A match data's own cache of the patterns it was used with, each with
/// the code object's address and tail hash it was found as. A match data
/// used with patterns in turn (PHP's one shared match data, Apache's one
/// per thread) finds each here, with no visit to this thread's cache
/// ([`local`]). Made on the first call that changes the match data's
/// pattern ([`md_park`]).
///
/// The entries are filled in the order the patterns were first parked,
/// and each remembers the entry taken after it last time (`next`), so a
/// caller that goes through its patterns in the same order each time
/// reads them one after another, two to a cache line, and finds each
/// without the index. The index ([`MdCache::idx`]) is `sets` sets of
/// [`MD_WAYS`] entry numbers, by the key's tail hash: [`MD_SETS`] at
/// first, and four times as many each time a pattern finds its set full
/// once a quarter of the index's ways are in use, up to [`MD_SETS_MAX`]
/// ([`md_grow`]). So a match data used with thousands of patterns in turn
/// (libselinux 3.12's one per thread, #2265) keeps them all. The entries
/// are made as patterns come, so one used with a few dozen keeps its 1 KiB
/// index and a few KiB of entries, not 32 KiB: Apache keeps one match data
/// per worker thread (#2542).
///
/// An entry is never evicted: a pattern whose set is full stays with this
/// thread's cache, and its calls take the thread cache's exchange, as a
/// match data with no cache of its own does. Dropping an entry's pattern
/// instead would leave the thread cache's slot lent, so that every later
/// call for it went to the registry.
/// The registry changing (a free, or a compile that replaces an entry,
/// moves its epoch) makes the cache give every pattern back at its next
/// lookup ([`md_take`]), so it keeps no freed code object's pattern past
/// then.
///
/// The set is the key's tail hash (a keyed hash), not the code object's
/// address: an allocator that places code objects at a power-of-two stride
/// (an arena's runs, page-aligned blocks) would put them in a few sets.
#[verifier::reject_recursive_types(U)]
pub(crate) struct MdCache<U: cg_pcre2::vm::CodeUnit> {
    /// Its entries, the first `fill` in use: at most `sets * MD_WAYS`,
    /// made as patterns come ([`md_room`]).
    e: Vec<MdEntry<U>>,
    /// For each set's way, its entry's number plus one, or 0: `sets *
    /// MD_WAYS` of them.
    idx: Vec<u16>,
    /// The sets of the index.
    sets: usize,
    /// The entries in use.
    fill: usize,
    /// The entry the match data's pattern was taken from (its key still
    /// there, its pattern `None`), or `usize::MAX`.
    out: usize,
    /// The address of that entry's pattern.
    out_regex: usize,
    /// That entry's [`MdEntry::qstate`].
    out_state: u8,
    /// The registry's epoch its patterns were found at: every entry that
    /// holds a pattern holds one found then ([`md_take`] flushes the cache
    /// when the epoch has moved).
    at: u64,
}

/// One entry of an [`MdCache`]: a code object's address and tail hash, its
/// pattern (`None` while the match data holds it), the entry taken
/// after this one last time, and the pattern's copy of its gate's reject
/// test ([`md_quick`]): `qwant`, `qmask` and `qmin` are a
/// [`QuickGate`]'s while `qstate` is [`Q_COPY`]. One line each, so the
/// copy is read with the key.
#[verifier::reject_recursive_types(U)]
#[repr(C, align(64))]
pub(crate) struct MdEntry<U: cg_pcre2::vm::CodeUnit> {
    addr: usize,
    hash: u64,
    regex: Option<Arc<Regex<U>>>,
    next: u32,
    /// The copy's minimum length, at most `u16::MAX` (a smaller minimum
    /// length rules out fewer calls).
    qmin: u16,
    /// [`Q_UNKNOWN`], [`Q_NONE`] or [`Q_COPY`].
    qstate: u8,
    qwant: [u64; 2],
    qmask: [u64; 2],
}

/// An entry whose pattern has not been asked for its copy of the gate's
/// reject test yet ([`md_note_quick`]).
pub(crate) const Q_UNKNOWN: u8 = 0;
/// An entry whose pattern's entry is decided without a copy.
pub(crate) const Q_NONE: u8 = 1;
/// An entry that keeps its pattern's copy.
pub(crate) const Q_COPY: u8 = 2;

/// The sets of a new [`MdCache`]'s index.
pub(crate) const MD_SETS: usize = 128;

/// The most sets an [`MdCache`]'s index grows to ([`md_grow`]): 8,192
/// entries, 512 KiB.
pub(crate) const MD_SETS_MAX: usize = 2048;

/// The ways of each set of an [`MdCache`]'s index. With two, a set took a
/// third of PHP's router's 60 patterns about twice per process, and
/// which routes those were followed the process's hash key, so the
/// router's cost moved between processes (8 processes on a Mac: 2.55%
/// between the least and the most; with four, 1.07%). With four, a set
/// takes a fifth about once in 70 processes. A fixed hash would make the
/// collisions the same in every process, not rare.
pub(crate) const MD_WAYS: usize = 4;

/// The entries of a new [`MdCache`], and of its index.
pub(crate) const MD_LEN: usize = MD_SETS * MD_WAYS;

/// The most entries of an [`MdCache`], and of its index.
pub(crate) const MD_LEN_MAX: usize = MD_SETS_MAX * MD_WAYS;

/// A free entry: no pattern, a zero key.
#[inline(always)]
fn free_entry<U: cg_pcre2::vm::CodeUnit>() -> MdEntry<U> {
    MdEntry { addr: 0, hash: 0, regex: None, next: u32::MAX, qmin: 0, qstate: Q_UNKNOWN, qwant: [0; 2], qmask: [0; 2] }
}

/// `idx` with free ways pushed up to `len`, or `false` when the memory is
/// not there (what was pushed stays). The entries grow as they are used
/// ([`md_room`]).
fn md_fill_to(idx: &mut Vec<u16>, len: usize) -> (r: bool)
    ensures
        r ==> final(idx)@.len() >= len,
{
    if idx.len() < len {
        if object::vec_try_reserve(idx, len - idx.len()).is_err() {
            return false;
        }
        while idx.len() < len
            invariant
                cg_pcre2::budget::spec_capacity(idx) >= len,
            decreases len - idx@.len(),
        {
            object::vec_push(idx, 0);
        }
    }
    true
}

/// The fewest entries [`md_room`] makes room for at once.
const MD_ROOM: usize = 8;

/// `e` with free entries pushed up to `len` (at most [`MD_LEN_MAX`]), its
/// room doubled when it runs out, or `false` when the memory is not there
/// (what was pushed stays). A match data used with a few dozen patterns
/// keeps a few KiB of entries, not its index's full count.
fn md_room<U: cg_pcre2::vm::CodeUnit>(e: &mut Vec<MdEntry<U>>, len: usize) -> (r: bool)
    requires
        len <= MD_LEN_MAX,
    ensures
        r ==> final(e)@.len() >= len,
        final(e)@.len() >= old(e)@.len(),
        forall|i: int| 0 <= i < old(e)@.len() ==> #[trigger] final(e)@[i] == old(e)@[i],
{
    if e.len() >= len {
        return true;
    }
    // Grown from the room, not the length: the length is the entries in
    // use, so doubling it would reserve two more at a time (#2550).
    let cap = cg_pcre2::budget::capacity(e);
    if cap < len {
        let want = if cap < MD_ROOM { MD_ROOM } else if cap > MD_LEN_MAX / 2 { MD_LEN_MAX } else { cap * 2 };
        let want = if want < len { len } else { want };
        if object::vec_try_reserve(e, want - e.len()).is_err() {
            return false;
        }
    }
    while e.len() < len
        invariant
            cg_pcre2::budget::spec_capacity(e) >= len,
            e@.len() >= old(e)@.len(),
            forall|i: int| 0 <= i < old(e)@.len() ==> #[trigger] e@[i] == old(e)@[i],
        decreases len - e@.len(),
    {
        object::vec_push(e, free_entry());
    }
    true
}

impl<U: cg_pcre2::vm::CodeUnit> MdCache<U> {
    /// A cache with no entries and every way of its index free, filled at
    /// `epoch`, or `None` when the memory is not there.
    fn new(epoch: u64) -> Option<Box<Self>> {
        let e = Vec::new();
        let mut idx = Vec::new();
        if !md_fill_to(&mut idx, MD_LEN) {
            return None;
        }
        Some(Box::new(MdCache {
            e,
            idx,
            sets: MD_SETS,
            fill: 0,
            out: usize::MAX,
            out_regex: 0,
            out_state: Q_UNKNOWN,
            at: epoch,
        }))
    }
}

/// The first way of the set for tail hash `hash` among `sets` (a power
/// of two at most [`MD_SETS_MAX`]: the hash's low bits), or `usize::MAX`
/// when the index, of `len` ways, has no room for that set's ways (never
/// for a cache's own `sets`).
#[inline(always)]
#[allow(clippy::cast_possible_truncation)] // below sets
fn md_set(hash: u64, sets: usize, len: usize) -> (r: usize)
    ensures
        r != usize::MAX ==> r + MD_WAYS <= len,
{
    if sets == 0 || sets > MD_SETS_MAX {
        return usize::MAX;
    }
    let s = (hash & ((sets - 1) as u64)) as usize;
    if s >= sets {
        return usize::MAX;
    }
    let b = s * MD_WAYS;
    if b + MD_WAYS <= len {
        b
    } else {
        usize::MAX
    }
}

/// Whether entry `w` holds the pattern of the code object at `addr` with
/// tail hash `hash`. Every entry a cache holds was found at its epoch
/// ([`MdCache::at`]).
#[inline(always)]
fn md_hit<U: Unit>(c: &MdCache<U>, w: usize, addr: usize, hash: u64) -> bool
    requires
        w < c.e@.len(),
{
    c.e[w].addr == addr && c.e[w].hash == hash && c.e[w].regex.is_some()
}

/// The pattern the match data's cache (`alt`) holds for the code object at
/// `addr` with tail hash `hash` at the registry's `epoch`, taken out, with
/// the match data's pattern `held` (found as `key`) put back in the entry it
/// came from, or placed ([`md_place`]); `key` becomes the answer's. `None`
/// when the cache has no pattern for that key: `held` is then parked if its
/// set has room ([`md_stash`]), so that [`resolve_found`]'s visit to this
/// thread's cache only takes the answer, and otherwise left for that visit
/// to give back. With no cache yet, the first one is made for `held`
/// ([`md_park`]).
#[inline(always)]
pub(crate) fn md_swap<U: Unit>(
    alt: &mut Option<Box<MdCache<U>>>,
    addr: usize,
    hash: u64,
    epoch: u64,
    held: &mut Option<Arc<Regex<U>>>,
    key: &mut Option<RegistryKey>,
) -> (r: Option<Arc<Regex<U>>>)
    ensures
        r is Some ==> (*final(held)) is None,
{
    match alt {
        Some(c) => md_take(c, addr, hash, epoch, held, key),
        None => {
            md_park(alt, held, *key, epoch);
            None
        },
    }
}

/// [`md_swap`] for a match data that has its cache, `c`. A cache filled at
/// an earlier epoch first gives every pattern back ([`md_flush`]): the
/// registry changed since, so some may be of freed code objects, which the
/// cache must not keep alive. The entry taken after the held pattern's
/// last time is tried first, then the index.
///
/// The steady state of a caller that goes through its patterns in the
/// same order is inlined: the epoch has not moved, the entry after the
/// held pattern's is the one asked for, and the held pattern goes back to
/// its entry. Everything else is [`md_take_rest`], out of line.
#[inline(always)]
fn md_take<U: Unit>(
    c: &mut MdCache<U>,
    addr: usize,
    hash: u64,
    epoch: u64,
    held: &mut Option<Arc<Regex<U>>>,
    key: &mut Option<RegistryKey>,
) -> (r: Option<Arc<Regex<U>>>)
    ensures
        r is Some ==> (*final(held)) is None,
{
    let o = c.out;
    if c.at == epoch && o < c.e.len() {
        let w = c.e[o].next as usize;
        if w < c.e.len() && md_hit(c, w, addr, hash) && c.e[o].regex.is_none() {
            let back = match held.as_ref() {
                Some(prev) => c.out_regex == regex_addr(prev),
                None => false,
            };
            if back {
                // `e[o].next` is `w` already; `w != o`, as `e[w]` holds a
                // pattern and `e[o]` none.
                c.e[o].regex = held.take();
                let regex = c.e[w].regex.take();
                let at = match regex.as_ref() {
                    Some(r) => regex_addr(r),
                    None => 0,
                };
                c.out = w;
                c.out_regex = at;
                *key = Some(RegistryKey { addr, hash, epoch, regex: at });
                c.out_state = c.e[w].qstate;
                return regex;
            }
        }
    }
    md_take_rest(c, addr, hash, epoch, held, key)
}

/// The [`MdEntry::qstate`] of the entry the cache handed out last, or
/// [`Q_NONE`] with no cache: one byte on the cache's first line, which the
/// swap copies from the entry it hands out, so a call whose pattern has
/// no copy of its gate's reject test pays only its test.
#[inline(always)]
pub(crate) fn md_state<U: Unit>(alt: &Option<Box<MdCache<U>>>) -> u8 {
    match alt {
        Some(c) => c.out_state,
        None => Q_NONE,
    }
}

/// The copy of its pattern's gate's reject test ([`Regex::quick_gate`])
/// that the entry the cache handed out last keeps, when that entry's
/// pattern is `regex`, the cache was filled at the registry's `epoch`
/// and the entry has one. The copy sits on the entry's line, which the
/// swap has just read, so a call the copy rules out reads none of the
/// pattern's own lines (#1337). The epoch test is the one [`md_take`]
/// makes: every free moves the epoch, so a pattern the entry named
/// cannot have been freed and another put at its address since.
#[inline(always)]
pub(crate) fn md_quick<U: Unit>(alt: &Option<Box<MdCache<U>>>, regex: &Arc<Regex<U>>, epoch: u64) -> Option<QuickGate> {
    match alt {
        Some(c) => {
            let o = c.out;
            if c.at == epoch && o < c.e.len() && c.out_regex == regex_addr(regex) && c.e[o].qstate == Q_COPY {
                Some(QuickGate { want: c.e[o].qwant, mask: c.e[o].qmask, min_length: c.e[o].qmin as u32 })
            } else {
                None
            }
        },
        None => None,
    }
}

/// [`md_quick`] at the registry's epoch now.
#[inline(always)]
pub(crate) fn md_quick_now<U: Unit>(alt: &Option<Box<MdCache<U>>>, regex: &Arc<Regex<U>>) -> Option<QuickGate> {
    let (epoch, Tracked(_seen)) = registry::epoch::<U>();
    md_quick(alt, regex, epoch)
}

/// Asks `regex` for its copy of the gate's reject test
/// ([`Regex::quick_gate`]) for the entry the cache handed out last, when
/// that entry is `regex`'s and has not asked yet: the entry keeps the
/// copy, or, once the pattern's entry is decided without one, that there
/// is none, so later calls do not ask again. Out of line: a pattern's
/// gate-rejected calls make it until its entry is decided.
#[inline(never)]
#[allow(clippy::single_match)] // Verus takes `match`, not `if let`.
pub(crate) fn md_note_quick<U: Unit>(alt: &mut Option<Box<MdCache<U>>>, regex: &Arc<Regex<U>>) {
    match alt {
        Some(c) => {
            let o = c.out;
            if o < c.e.len() && c.out_regex == regex_addr(regex) && c.e[o].qstate == Q_UNKNOWN {
                match regex.quick_gate() {
                    (_, Some(q)) => {
                        // A smaller minimum length rules out fewer calls.
                        #[allow(clippy::cast_possible_truncation)] // at most u16::MAX here
                        let min = if q.min_length > u16::MAX as u32 {
                            u16::MAX
                        } else {
                            q.min_length as u16
                        };
                        c.e[o].qwant = q.want;
                        c.e[o].qmask = q.mask;
                        c.e[o].qmin = min;
                        c.e[o].qstate = Q_COPY;
                        c.out_state = Q_COPY;
                    },
                    (true, None) => {
                        c.e[o].qstate = Q_NONE;
                        c.out_state = Q_NONE;
                    },
                    (false, None) => {},
                }
            }
        },
        None => {},
    }
}

/// [`md_take`] for every call its inlined steady state does not answer.
#[inline(never)]
fn md_take_rest<U: Unit>(
    c: &mut MdCache<U>,
    addr: usize,
    hash: u64,
    epoch: u64,
    held: &mut Option<Arc<Regex<U>>>,
    key: &mut Option<RegistryKey>,
) -> (r: Option<Arc<Regex<U>>>)
    ensures
        r is Some ==> (*final(held)) is None,
{
    if c.at != epoch {
        md_flush(c);
        c.at = epoch;
    }
    let o = c.out;
    let mut w = usize::MAX;
    if o < c.e.len() {
        let p = c.e[o].next as usize;
        if p < c.e.len() && md_hit(c, p, addr, hash) {
            w = p;
        }
    }
    if w == usize::MAX {
        w = md_find(c, addr, hash);
    }
    if w >= c.e.len() {
        md_stash(c, held, *key, epoch);
        c.out = usize::MAX;
        return None;
    }
    // The held pattern goes back to the entry it was taken from (the steady
    // state of a request cycling through patterns the cache holds), which
    // learns that `w` came next; otherwise it is placed before `w` is
    // emptied, so that `w` is not taken for it.
    let back = match held.as_ref() {
        Some(prev) => o < c.e.len() && c.e[o].regex.is_none() && c.out_regex == regex_addr(prev),
        None => false,
    };
    if back {
        c.e[o].regex = held.take();
        // Below MD_LEN_MAX, which fits a u32.
        #[allow(clippy::cast_possible_truncation)]
        let next = w as u32;
        c.e[o].next = next;
    } else {
        md_place(c, held, *key, epoch);
    }
    let regex = c.e[w].regex.take();
    let at = match regex.as_ref() {
        Some(r) => regex_addr(r),
        None => 0,
    };
    c.out = w;
    c.out_regex = at;
    *key = Some(RegistryKey { addr, hash, epoch, regex: at });
    c.out_state = c.e[w].qstate;
    regex
}

/// The entry of cache `c` that holds the pattern of the code object at
/// `addr` with tail hash `hash`, by the index, or `usize::MAX`.
#[inline(always)]
fn md_find<U: Unit>(c: &MdCache<U>, addr: usize, hash: u64) -> (r: usize)
    ensures
        r < c.e@.len() || r == usize::MAX,
{
    let b = md_set(hash, c.sets, c.idx.len());
    if b == usize::MAX {
        return usize::MAX;
    }
    let end = b + MD_WAYS;
    let mut i = b;
    while i < end
        invariant
            end == b + MD_WAYS,
                end <= c.idx@.len(),
            b <= i <= end,
        decreases end - i,
    {
        let s = c.idx[i] as usize;
        if s != 0 && s <= c.e.len() && md_hit(c, s - 1, addr, hash) {
            return s - 1;
        }
        i += 1;
    }
    usize::MAX
}

/// Moves the match data's pattern `held`, found as `key` at `epoch`, into
/// cache `c`, filled at `epoch`: into the entry it was taken from, else a
/// new entry with a free way of its set, growing the index first when
/// that set is full and a quarter of the index's ways are in use
/// ([`md_grow`]). `held` stays when it is not `key`'s pattern, its key is
/// from an earlier epoch, or the cache or its set is full: the cache
/// never evicts.
#[inline(never)]
fn md_stash<U: Unit>(c: &mut MdCache<U>, held: &mut Option<Arc<Regex<U>>>, key: Option<RegistryKey>, epoch: u64)
    ensures
        final(c).e@.len() >= old(c).e@.len(),
        final(c).at == old(c).at,
{
    let k = match key {
        Some(k) => k,
        None => return,
    };
    let fits = match held.as_ref() {
        Some(prev) => k.regex == regex_addr(prev) && k.epoch == epoch,
        None => false,
    };
    if !fits {
        return;
    }
    let o = c.out;
    if o < c.e.len() && c.e[o].regex.is_none() && c.e[o].addr == k.addr && c.e[o].hash == k.hash
        && c.out_regex == k.regex {
        c.e[o].regex = held.take();
        return;
    }
    if md_insert(c, held, k) {
        return;
    }
    // A quarter in use: a few dozen patterns (PHP's router's 60) never
    // grow the index, however their hashes fall.
    if c.fill >= c.idx.len() / 4 && md_grow(c) {
        md_insert(c, held, k);
    }
}

/// [`md_stash`]'s new entry for `held`, found as `k`, with a free way of
/// its set: whether there was one (and room for the entry).
#[allow(clippy::cast_possible_truncation)] // fill < MD_LEN_MAX fits a u16
fn md_insert<U: Unit>(c: &mut MdCache<U>, held: &mut Option<Arc<Regex<U>>>, k: RegistryKey) -> (r: bool)
    ensures
        final(c).e@.len() >= old(c).e@.len(),
        final(c).at == old(c).at,
{
    let n = c.fill;
    if n >= c.idx.len() || n >= MD_LEN_MAX {
        return false;
    }
    let b = md_set(k.hash, c.sets, c.idx.len());
    if b == usize::MAX {
        return false;
    }
    let end = b + MD_WAYS;
    let mut i = b;
    while i < end
        invariant
            c.at == old(c).at,
            c.e@.len() == old(c).e@.len(),
            end == b + MD_WAYS,
                end <= c.idx@.len(),
            b <= i <= end,
        decreases end - i,
    {
        if c.idx[i] == 0 {
            break;
        }
        i += 1;
    }
    if i >= end || !md_room(&mut c.e, n + 1) {
        return false;
    }
    c.idx[i] = (n + 1) as u16;
    c.e[n].addr = k.addr;
    c.e[n].hash = k.hash;
    c.e[n].next = u32::MAX;
    c.e[n].qstate = Q_UNKNOWN;
    c.e[n].regex = held.take();
    c.fill = n + 1;
    true
}

/// Grows cache `c`'s index to four times its sets, up to [`MD_SETS_MAX`]:
/// whether it grew. Its entries keep
/// their numbers, so the `next` each names and the entry handed out stay
/// as they were; only the index is made again. Every way of a new set
/// holds an entry of the one old set its number is congruent to, which
/// had at most [`MD_WAYS`], so each entry gets a way. Cold: a cache grows
/// at most twice.
#[cold]
#[inline(never)]
#[allow(clippy::cast_possible_truncation)] // i < MD_LEN_MAX fits a u16
fn md_grow<U: Unit>(c: &mut MdCache<U>) -> (r: bool)
    ensures
        final(c).e@.len() >= old(c).e@.len(),
        final(c).at == old(c).at,
{
    if c.sets >= MD_SETS_MAX || c.sets == 0 {
        return false;
    }
    let sets = if c.sets <= MD_SETS_MAX / 4 { c.sets * 4 } else { MD_SETS_MAX };
    let len = sets * MD_WAYS;
    if !md_fill_to(&mut c.idx, len) {
        return false;
    }
    let mut j: usize = 0;
    while j < c.idx.len()
        invariant
            c.e@.len() >= old(c).e@.len(),
            c.at == old(c).at,
            j <= c.idx@.len(),
        decreases c.idx@.len() - j,
    {
        c.idx[j] = 0;
        j += 1;
    }
    c.sets = sets;
    let n = if c.fill < c.e.len() { c.fill } else { c.e.len() };
    let mut i: usize = 0;
    while i < n
        invariant
            c.e@.len() >= old(c).e@.len(),
            c.at == old(c).at,
            n <= c.e@.len(),
            i <= n,
        decreases n - i,
    {
        let b = md_set(c.e[i].hash, c.sets, c.idx.len());
        if b != usize::MAX && i < MD_LEN_MAX {
            let end = b + MD_WAYS;
            let mut w = b;
            while w < end
                invariant
                    c.e@.len() >= old(c).e@.len(),
                    c.at == old(c).at,
                    n <= c.e@.len(),
                    i < n,
                    end == b + MD_WAYS,
                    end <= c.idx@.len(),
                    b <= w <= end,
                    i < MD_LEN_MAX,
                decreases end - w,
            {
                if c.idx[w] == 0 {
                    c.idx[w] = (i + 1) as u16;
                    break;
                }
                w += 1;
            }
        }
        i += 1;
    }
    true
}

/// [`md_stash`], and `held` back to this thread's cache when its set is
/// full.
#[cold]
#[inline(never)]
fn md_place<U: Unit>(c: &mut MdCache<U>, held: &mut Option<Arc<Regex<U>>>, key: Option<RegistryKey>, epoch: u64)
    ensures
        final(c).e@.len() >= old(c).e@.len(),
        (*final(held)) is None,
{
    md_stash(c, held, key, epoch);
    if let Some(prev) = held.take() {
        give_back(prev, key);
    }
}

/// [`md_stash`] into the match data's cache, made here on first use, for a
/// held pattern found at this epoch (under compile churn, which bumps it on
/// every free, the cache would only keep freed patterns alive); `held`
/// stays when its set is full.
/// Cold and out of line: a match data reaches it once, and its test stays
/// off the held miss's path.
#[cold]
#[inline(never)]
fn md_park<U: Unit>(alt: &mut Option<Box<MdCache<U>>>, held: &mut Option<Arc<Regex<U>>>, key: Option<RegistryKey>, epoch: u64)
{
    let fresh = match key {
        Some(k) => k.epoch == epoch && held.is_some(),
        None => false,
    };
    if !fresh {
        return;
    }
    let mut c = match alt.take() {
        Some(c) => c,
        None => match MdCache::new(epoch) {
            Some(c) => c,
            None => return,
        },
    };
    md_stash(&mut c, held, key, epoch);
    c.out = usize::MAX;
    *alt = Some(c);
}

/// [`md_take`]'s flush for a call that does not take the pattern
/// (`pcre2_dfa_match`): a cache filled at an earlier epoch gives every
/// pattern back, so a freed code object's pattern does not outlive this
/// call either.
#[inline(never)]
#[allow(clippy::collapsible_if)] // Verus does not take `if let` chains.
fn md_expire<U: Unit>(alt: &mut Option<Box<MdCache<U>>>, epoch: u64) {
    if let Some(c) = alt {
        if c.at != epoch {
            md_flush(c);
            c.at = epoch;
        }
    }
}

/// Gives every pattern of cache `c` back to this thread's cache
/// ([`give_back`]), leaving every entry free. Out of line and cold: a cache
/// reaches it once per change of the registry (and when its match data is
/// freed). Only the first `fill` entries can hold a pattern, so only
/// those, and their index ways, are visited.
#[cold]
#[inline(never)]
fn md_flush<U: Unit>(c: &mut MdCache<U>)
    ensures
        final(c).e@.len() == old(c).e@.len(),
{
    let n = if c.fill < c.e.len() { c.fill } else { c.e.len() };
    let mut i: usize = 0;
    while i < n
        invariant
            c.e@.len() == old(c).e@.len(),
            n <= c.e@.len(),
            i <= n,
        decreases n - i,
    {
        let b = md_set(c.e[i].hash, c.sets, c.idx.len());
        if b != usize::MAX {
            let end = b + MD_WAYS;
            let mut j = b;
            while j < end
                invariant
                    c.e@.len() == old(c).e@.len(),
                    end == b + MD_WAYS,
                end <= c.idx@.len(),
                    b <= j <= end,
                    i < n,
                    n <= c.e@.len(),
                decreases end - j,
            {
                c.idx[j] = 0;
                j += 1;
            }
        }
        let r = c.e[i].regex.take();
        if let Some(regex) = r {
            let at = regex_addr(&regex);
            give_back(regex, Some(RegistryKey { addr: c.e[i].addr, hash: c.e[i].hash, epoch: c.at, regex: at }));
        }
        c.e[i].next = u32::MAX;
        c.e[i].qstate = Q_UNKNOWN;
        i += 1;
    }
    c.fill = 0;
    c.out = usize::MAX;
}

/// Frees a match data's cache, its patterns back to this thread's cache
/// ([`md_flush`]). Out of line, so that a match data that never made one
/// pays only the test.
#[cold]
#[inline(never)]
pub(crate) fn drop_alt<U: Unit>(alt: &mut Option<Box<MdCache<U>>>)
    ensures
        (*final(alt)) is None,
{
    if let Some(mut c) = alt.take() {
        md_flush(&mut c);
    }
}

} // verus!

// MdCache::idx holds an entry's number plus one.
const _: () = assert!(MD_LEN_MAX < u16::MAX as usize);
// An entry, its copy of the gate's reject test with it, fills one line.
const _: () = assert!(size_of::<MdEntry<u8>>() == 64);
// MdEntry::next holds an entry's number.
const _: () = assert!(MD_LEN_MAX < u32::MAX as usize);

impl<U: cg_pcre2::vm::CodeUnit> core::fmt::Debug for MdCache<U> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("MdCache")
    }
}

/// Borrows the code object at `p` with its compiled pattern
/// ([`resolve_in`], minting its token), for the tests.
///
/// # Safety
///
/// As [`c_code`].
#[cfg(test)]
pub(crate) unsafe fn resolve<'a, U: Unit>(p: *const Code<U>) -> Result<CodeRef<'a, U>, c_int> {
    // SAFETY: the caller contract above is c_code's.
    resolve_in(p, unsafe { c_code(p) })
}

/// The 8-bit registry's epoch now, for tests whose outcome depends on a
/// match data's held key staying current: any compile or free on another
/// test thread moves it.
#[cfg(test)]
pub(crate) fn epoch_for_tests() -> u64 {
    registry::epoch::<u8>().0
}

/// The block length the header at `p` (live) names, for tests.
///
/// # Safety
///
/// `p` is a live code object.
#[cfg(test)]
pub(crate) unsafe fn block_len_for_tests<U: Unit>(p: *const Code<U>) -> usize {
    // SAFETY: the caller contract above.
    unsafe { (*p).len }
}

/// Whether the code object at `p` is a lazy decode's original not used
/// yet (LD1), for tests.
///
/// # Safety
///
/// `p` is a live code object.
#[cfg(test)]
pub(crate) unsafe fn pending_for_tests<U: Unit>(p: *const Code<U>) -> bool {
    // SAFETY: the caller contract above is c_code's.
    let tok = unsafe { c_code(p) };
    match header_in(p, tok) {
        Ok(h) => pending_original(p, h),
        Err(_) => false,
    }
}

verus! {

/// The tail of a code object for `regex`: the name table (native-order
/// units), the first code unit bitmap and the serialized pattern, with
/// the name table's length, the bitmap's and the stream's, in bytes.
fn build_tail<U: Unit>(regex: &Regex<U>) -> (r: Result<(Vec<u8>, usize, usize, usize), c_int>)
    ensures
        r matches Ok((tail, names_len, bitmap_len, stream_len)) ==> {
            &&& tail@.len() == names_len + bitmap_len + stream_len
            &&& (bitmap_len == 0 || bitmap_len == BITMAP_LEN)
        },
{
    let (bitmap, stream) = tail_parts(regex)?;
    assemble(regex.name_table(), bitmap, stream.as_slice())
}

/// The parts of the tail of a code object for `regex` after its name
/// table: the first code unit bitmap (none or [`BITMAP_LEN`] bytes, else
/// `PCRE2_ERROR_INTERNAL`) and the serialized pattern. [`build_tail`]
/// joins them to the name table; [`create_with`] copies each into the
/// block.
fn tail_parts<U: Unit>(regex: &Regex<U>) -> (r: Result<(&[u8], Vec<u8>), c_int>)
    ensures
        r matches Ok((bitmap, _)) ==> (bitmap@.len() == 0 || bitmap@.len() == BITMAP_LEN),
{
    // The compile's own facts, which never tier up: a fast-tier pattern's
    // start bitmap is its full compile's (engine.rs `finish`), so the tail is
    // a function of the stream either way (`copy_regex`).
    let info = regex.info_current();
    let bitmap: &[u8] = match &info.first_bitmap {
        Some(b) => b.as_slice(),
        None => &[],
    };
    if !bitmap.is_empty() && bitmap.len() != BITMAP_LEN {
        return Err(codes::ERROR_INTERNAL);
    }
    let one = [regex];
    let stream = serialize::encode_as(one.as_slice())?;
    Ok((bitmap, stream))
}

/// A tail from its parts: `names` as native-order units, `bitmap` (none
/// or [`BITMAP_LEN`] bytes, else `PCRE2_ERROR_INTERNAL`) and `stream`.
fn assemble<U: Unit>(names: &[U], bitmap: &[u8], stream: &[u8]) -> (r: Result<(Vec<u8>, usize, usize, usize), c_int>)
    ensures
        r matches Ok((tail, names_len, bitmap_len, stream_len)) ==> {
            &&& tail@.len() == names_len + bitmap_len + stream_len
            &&& (bitmap_len == 0 || bitmap_len == BITMAP_LEN)
        },
{
    let (mut tail, names_len) = tail_head(names, bitmap, stream.len())?;
    object::vec_extend(&mut tail, stream);
    Ok((tail, names_len, bitmap.len(), stream.len()))
}

/// The start of a tail: `names` as native-order units, then `bitmap` (none
/// or [`BITMAP_LEN`] bytes, else `PCRE2_ERROR_INTERNAL`), with room
/// reserved for `stream_len` more bytes; and the names' length in bytes.
fn tail_head<U: Unit>(names: &[U], bitmap: &[u8], stream_len: usize) -> (r: Result<(Vec<u8>, usize), c_int>)
    ensures
        r matches Ok((tail, names_len)) ==> {
            &&& tail@.len() == names_len + bitmap@.len()
            &&& (bitmap@.len() == 0 || bitmap@.len() == BITMAP_LEN)
            &&& tail@.len() + stream_len <= cg_pcre2::budget::spec_capacity(&tail)
        },
{
    if !bitmap.is_empty() && bitmap.len() != BITMAP_LEN {
        return Err(codes::ERROR_INTERNAL);
    }
    let names_len = match width::byte_len::<U>(names.len()) {
        Some(n) => n,
        None => return Err(codes::ERROR_NOMEMORY),
    };
    let n = match names_len.checked_add(bitmap.len()) {
        Some(m) => match m.checked_add(stream_len) {
            Some(k) => k,
            None => return Err(codes::ERROR_NOMEMORY),
        },
        None => return Err(codes::ERROR_NOMEMORY),
    };
    let mut tail = Vec::new();
    if object::vec_try_reserve(&mut tail, n).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    let unit = size_of::<U>();
    proof {
        U::lemma_size();
    }
    let mut k = 0;
    while k < names.len()
        invariant
            0 < unit <= 4,
            unit == size_of::<U>(),
            k <= names@.len(),
            names_len == names@.len() * unit,
            tail@.len() == k * unit,
            n == names_len + bitmap@.len() + stream_len,
            cg_pcre2::budget::spec_capacity(&tail) >= n,
        decreases names@.len() - k,
    {
        let bytes = names[k].ne_bytes();
        proof {
            assert((k + 1) * unit <= names@.len() * unit) by (nonlinear_arith)
                requires
                    k < names@.len(),
                    0 < unit,
            ;
            assert((k + 1) * unit == k * unit + unit) by (nonlinear_arith);
        }
        object::vec_extend(&mut tail, vstd::slice::slice_subrange(bytes.as_slice(), 0, unit));
        proof {
            assert((k + 1) * unit == k * unit + unit) by (nonlinear_arith);
        }
        k += 1;
    }
    object::vec_extend(&mut tail, bitmap);
    Ok((tail, names_len))
}

/// A header for a fresh block of `len` bytes from `memctl` with a tail
/// of these lengths and keyed hash `hash`, with mode word `modes`, lazy
/// decode origin `origin` and capture count `captures` (both 0 outside a
/// lazy decode, LD1), its check filled in.
///
/// Trusted (verus/theorems/CR11.md, S-cr19): plain field writes and
/// [`Code::checksum`], a keyed hash Verus does not model; the header
/// holds C function pointers and an atomic (S-ce9's opaque type).
#[verifier::external_body]
#[allow(clippy::too_many_arguments)] // One argument per header field it writes.
fn new_header<U: Unit>(
    memctl: Memctl,
    len: usize,
    name_table_len: usize,
    bitmap_len: usize,
    stream_len: usize,
    hash: u64,
    modes: u32,
    origin: usize,
    captures: u32,
) -> Code<U> {
    let (malloc, free, data) = memctl.parts();
    let mut header = Code {
        magic: Code::<U>::MAGIC,
        malloc: Some(malloc),
        free: Some(free),
        data,
        jit_modes: AtomicU32::new(modes),
        version: LAYOUT_VERSION,
        len,
        name_table_len,
        bitmap_len,
        stream_len,
        tail_hash: hash,
        origin,
        captures,
        used: AtomicU32::new(0),
        check: 0,
        unit: PhantomData,
    };
    header.check = header.checksum();
    header
}

/// Copies the tail into its bytes of a fresh block, `offset` bytes in
/// (`ptr::copy_nonoverlapping(tail.as_ptr(), block.add(offset), ..)`),
/// and gives the block's permission back.
///
/// Trusted (verus/theorems/CR11.md, S-cr19), as tables.rs's
/// `copy_tables` (S-cr10): the permission covers the block's
/// `offset + tail.len()` bytes, so the copy stays inside the block and
/// cannot overlap `tail`.
///
/// # Safety
///
/// `raw` is the permission of the fresh block at `block`, from
/// [`Memctl::malloc_block`], over exactly `offset + tail.len()` bytes.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn copy_tail(tail: &[u8], block: *mut u8, offset: usize, raw: Tracked<PointsToRaw>) -> (r: Tracked<PointsToRaw>)
    requires
        raw@.is_range(block@.addr as int, offset + tail@.len()),
        raw@.provenance() == block@.provenance,
    ensures
        r@ == raw@,
{
    // SAFETY: the permission gives `tail.len()` writable bytes at
    // `block + offset`, inside one fresh allocation, which cannot overlap
    // the Vec; u8 needs no alignment.
    let dst = unsafe { block.add(offset) };
    // SAFETY: as above.
    unsafe { ptr::copy_nonoverlapping(tail.as_ptr(), dst, tail.len()) };
    raw
}

/// Whether the code object a lazy decode made with header `h` has been
/// compiled, checked and registered ([`first_use`]):
/// `h.used.load(Acquire) != 0`.
///
/// Trusted (verus/theorems/LD1.md, S-ld2): an atomic load, which Verus
/// does not model here; it states nothing.
#[verifier::external_body]
#[inline(always)]
fn header_used<U: Unit>(h: &Code<U>) -> bool {
    h.used.load(Ordering::Acquire) != 0
}

/// Records that the code object with header `h` has been registered
/// (`h.used.store(1, Release)`), after [`first_use`] registers it.
///
/// Trusted (verus/theorems/LD1.md, S-ld2), as [`header_used`].
#[verifier::external_body]
#[inline(always)]
fn mark_used<U: Unit>(h: &Code<U>) {
    h.used.store(1, Ordering::Release);
}

/// Whether the block at `p` with header `header` is a lazy decode's
/// original not used yet (LD1): its `origin` is its own address, its
/// `used` word is 0, and the header passes its keyed check. A caller can
/// write `origin`, so only the check makes it the block cg-pcre2 wrote.
fn pending_original<U: Unit>(p: *const Code<U>, header: &Code<U>) -> (r: bool)
    ensures
        r ==> written(*header),
{
    lens(header).origin == p.addr() && !header_used(header) && check_matches(header)
}

/// Builds a code object block for `regex` from `memctl` and registers it
/// as an original. `PCRE2_ERROR_NOMEMORY` if the tail cannot be built,
/// the allocator fails (or returns a block not aligned for the header) or
/// the registry cannot grow.
/// The header and the tail are written only through the block's
/// permission from [`Memctl::malloc_block`].
pub(crate) fn create<U: Unit>(regex: Arc<Regex<U>>, memctl: Memctl) -> (r: Result<*mut Code<U>, c_int>)
    ensures
        r matches Ok(p) ==> {
            &&& p@.addr != 0
            &&& p@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0
        },
{
    create_with(regex, memctl, 0)
}

/// [`create`], with mode word `modes` in the header.
fn create_with<U: Unit>(regex: Arc<Regex<U>>, memctl: Memctl, modes: u32) -> (r: Result<*mut Code<U>, c_int>)
    ensures
        r matches Ok(p) ==> {
            &&& p@.addr != 0
            &&& p@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0
        },
{
    // [`build_tail`]'s pieces, each copied straight into the block: the
    // tail is never built on its own (#1273).
    let re: &Regex<U> = &regex;
    let (bitmap, stream) = tail_parts(re)?;
    // The name table's units as bytes, as [`build_tail`] has them; no
    // allocation for a pattern without names.
    let (names, names_len) = tail_head(re.name_table(), &[], 0)?;
    let len = match names_len.checked_add(bitmap.len()) {
        Some(n) => match n.checked_add(stream.len()) {
            Some(m) => m,
            None => return Err(codes::ERROR_NOMEMORY),
        },
        None => return Err(codes::ERROR_NOMEMORY),
    };
    let pieces = [names.as_slice(), bitmap, stream.as_slice()];
    assert(pieces_len(pieces@) == len) by {
        reveal_with_fuel(pieces_len, 4);
        assert(pieces@.drop_last().drop_last().drop_last() =~= Seq::<&[u8]>::empty());
    }
    let (p, _hash) =
        place_pieces::<U>(&pieces, len, names_len, bitmap.len(), stream.len(), memctl, modes, None, Some(Arc::clone(&regex)))?;
    Ok(p)
}

/// [`create_with`] with the tail already built: `parts` is [`build_tail`]'s
/// answer for `regex` (the compile cache's hits pass a cached one,
/// verus/theorems/CK1.md).
fn create_from<U: Unit>(
    regex: Arc<Regex<U>>,
    parts: &(Vec<u8>, usize, usize, usize),
    memctl: Memctl,
    modes: u32,
) -> (r: Result<*mut Code<U>, c_int>)
    requires
        parts.0@.len() == parts.1 + parts.2 + parts.3,
        parts.2 == 0 || parts.2 == BITMAP_LEN,
    ensures
        r matches Ok(p) ==> {
            &&& p@.addr != 0
            &&& p@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0
        },
{
    let (p, _hash) = place::<U>(parts, memctl, modes, None, Some(regex))?;
    Ok(p)
}

/// The block of [`create_from`] with mode word `modes`, registered as an
/// original of `reg` when one is given ([`place_pieces`]), and its tail
/// hash.
fn place<U: Unit>(
    parts: &(Vec<u8>, usize, usize, usize),
    memctl: Memctl,
    modes: u32,
    lazy: Option<u32>,
    reg: Option<Arc<Regex<U>>>,
) -> (r: Result<
    (*mut Code<U>, u64),
    c_int,
>)
    requires
        parts.0@.len() == parts.1 + parts.2 + parts.3,
        parts.2 == 0 || parts.2 == BITMAP_LEN,
    ensures
        r matches Ok((p, _)) ==> {
            &&& p@.addr != 0
            &&& p@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0
        },
{
    let tail = parts.0.as_slice();
    let pieces = [tail];
    assert(pieces_len(pieces@) == tail@.len()) by {
        reveal_with_fuel(pieces_len, 2);
        assert(pieces@.drop_last() =~= Seq::<&[u8]>::empty());
    }
    place_pieces::<U>(&pieces, tail.len(), parts.1, parts.2, parts.3, memctl, modes, lazy, reg)
}

/// Bytes in the pieces of `s`, together.
spec fn pieces_len(s: Seq<&[u8]>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        pieces_len(s.drop_last()) + s.last()@.len()
    }
}

/// Copies `piece` into the fresh block at `block`, `offset` bytes in,
/// through the permission `raw` over the block's `len` bytes
/// ([`copy_tail`] on its first `offset + piece.len()` bytes), and gives the
/// permission back.
///
/// # Safety
///
/// `raw` is the permission of the fresh block at `block`, from
/// [`Memctl::malloc_block`], over exactly its `len` bytes.
unsafe fn put_piece(
    piece: &[u8],
    block: *mut u8,
    offset: usize,
    Ghost(len): Ghost<usize>,
    Tracked(raw): Tracked<PointsToRaw>,
) -> (r: Tracked<PointsToRaw>)
    requires
        raw.is_range(block@.addr as int, len as int),
        raw.provenance() == block@.provenance,
        offset + piece@.len() <= len,
    ensures
        r@.is_range(block@.addr as int, len as int),
        r@.provenance() == block@.provenance,
{
    let ghost start = block@.addr as int;
    let ghost end = start + offset + piece@.len();
    let tracked (pre, post) = raw.split(Set::range(start, end));
    // SAFETY: `pre` is the fresh block's permission over its first
    // `offset + piece.len()` bytes.
    let Tracked(pre) = unsafe { copy_tail(piece, block, offset, Tracked(pre)) };
    let tracked joined = pre.join(post);
    assert(joined.dom() =~= Set::range(start, start + len));
    Tracked(joined)
}

/// [`place`] for the tail that is `pieces` one after another, `tail_len`
/// bytes: each is copied straight into the block, so the tail is never
/// built on its own. With `reg`, the block is registered as its original
/// before the header is written; `PCRE2_ERROR_NOMEMORY`, with the block
/// given back, when the registry cannot grow.
#[allow(clippy::too_many_arguments)] // The tail's lengths, then the header's words.
#[allow(clippy::collapsible_if)] // Verus does not take `if let` chains.
fn place_pieces<U: Unit>(
    pieces: &[&[u8]],
    tail_len: usize,
    name_table_len: usize,
    bitmap_len: usize,
    stream_len: usize,
    memctl: Memctl,
    modes: u32,
    lazy: Option<u32>,
    reg: Option<Arc<Regex<U>>>,
) -> (r: Result<(*mut Code<U>, u64), c_int>)
    requires
        pieces_len(pieces@) == tail_len,
        tail_len == name_table_len + bitmap_len + stream_len,
        bitmap_len == 0 || bitmap_len == BITMAP_LEN,
    ensures
        r matches Ok((p, _)) ==> {
            &&& p@.addr != 0
            &&& p@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0
        },
{
    broadcast use vstd::raw_ptr::axiom_ptr_mut_from_data;

    let head = size_of::<Code<U>>();
    let len = match head.checked_add(tail_len) {
        Some(n) if n <= isize::MAX as usize => n,
        _ => return Err(codes::ERROR_NOMEMORY),
    };
    let (block, Tracked(raw), Tracked(blk)) = memctl.malloc_block(len);
    if block.is_null() {
        return Err(codes::ERROR_NOMEMORY);
    }
    let p = block.cast::<Code<U>>();
    if !code_aligned(p as *const Code<U>) {
        // SAFETY: `raw` and `blk` are the tokens `malloc_block` gave for
        // `block`.
        unsafe { memctl.free_block(block, Tracked(raw), Tracked(blk)) };
        return Err(codes::ERROR_NOMEMORY);
    }
    let hash = tail_hash_of(pieces);
    // Registered before the header is written, while the block can still
    // be given back: no caller has its address yet.
    if let Some(regex) = reg {
        if !registry::insert::<U>(p.addr(), hash, regex) {
            // SAFETY: `raw` and `blk` are the tokens `malloc_block` gave
            // for `block`.
            unsafe { memctl.free_block(block, Tracked(raw), Tracked(blk)) };
            return Err(codes::ERROR_NOMEMORY);
        }
    }
    let bytes = block.cast::<u8>();
    let mut raw = Tracked(raw);
    let mut off = head;
    let mut i = 0;
    while i < pieces.len()
        invariant
            i <= pieces@.len(),
            off == head + pieces_len(pieces@.take(i as int)),
            pieces_len(pieces@) == tail_len,
            len == head + tail_len,
            raw@.is_range(bytes@.addr as int, len as int),
            raw@.provenance() == bytes@.provenance,
        decreases pieces@.len() - i,
    {
        proof {
            lemma_pieces_take(pieces@, i as int);
            lemma_pieces_le(pieces@, i as int + 1);
        }
        // SAFETY: `raw` is the fresh block's permission over its `len`
        // bytes, and this piece ends inside it.
        raw = unsafe { put_piece(pieces[i], bytes, off, Ghost(len), raw) };
        off += pieces[i].len();
        i += 1;
    }
    let Tracked(raw) = raw;
    let ghost start = block@.addr as int;
    let tracked (hraw, _traw) = raw.split(Set::range(start, start + head));
    let tracked mut perm = hraw.into_typed::<Code<U>>(p@.addr);
    // A lazy decode's block records its own address and the stream's
    // capture count (LD1).
    let (origin, captures) = match lazy {
        Some(n) => (p.addr(), n),
        None => (0, 0),
    };
    ptr_mut_write(
        p,
        Tracked(&mut perm),
        new_header(memctl, len, name_table_len, bitmap_len, stream_len, hash, modes, origin, captures),
    );
    // The block and its permissions go to C with `p`; pcre2_code_free
    // gives the block back.
    Ok((p, hash))
}

/// The first `i + 1` pieces are the first `i` and piece `i`.
proof fn lemma_pieces_take(s: Seq<&[u8]>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        pieces_len(s.take(i + 1)) == pieces_len(s.take(i)) + s[i]@.len(),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

/// The first `k` pieces take no more bytes than all of them.
proof fn lemma_pieces_le(s: Seq<&[u8]>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        pieces_len(s.take(k)) <= pieces_len(s),
    decreases s.len() - k,
{
    if k < s.len() {
        lemma_pieces_take(s, k);
        lemma_pieces_le(s, k + 1);
    } else {
        assert(s.take(k) =~= s);
    }
}

/// The most capture groups the pattern `pattern` (a stream record's bytes)
/// can have: each takes a `(` and a `)`, so at most half its length, and
/// no more than PCRE2's group limit.
fn captures_bound(pattern: &[u8]) -> (r: u32)
    ensures
        r <= 65535,
{
    match u32::try_from(pattern.len() / 2) {
        Ok(half) if half < 65535 => half,
        _ => 65535,
    }
}

/// Whether the record `e`'s stored capture count `f` fits
/// [`captures_bound`]; a lazy decode refuses a stream with a record that
/// does not.
pub(crate) fn captures_fit(e: &serialize::Entry, f: &serialize::Facts) -> bool {
    f.capture_count <= captures_bound(e.pattern)
}

/// A code object block for a lazy decode of the stream record `e` with
/// its facts `f` (LD1): [`build_tail`]'s layout from the stream's facts
/// rather than a compile, written straight into the block (the name
/// table, the bitmap, then the record's one-code stream,
/// `serialize::put_single_stream_as`'s bytes), holding its own address and
/// the stream's capture count in its header. Its pattern is compiled and
/// checked against the tail on first use ([`first_use`]) before anything
/// reads it. A capture count above [`captures_bound`] is
/// `PCRE2_ERROR_BADSERIALIZEDDATA`; `PCRE2_ERROR_NOMEMORY` if it cannot be
/// allocated.
pub(crate) fn create_pending<U: Unit>(e: &serialize::Entry, f: &serialize::Facts, memctl: Memctl) -> (r: Result<
    *mut Code<U>,
    c_int,
>)
    ensures
        r matches Ok(p) ==> p@.addr != 0,
{
    if !captures_fit(e, f) {
        return Err(codes::ERROR_BADSERIALIZEDDATA);
    }
    let units = match serialize::entry_units::<U>(f.names) {
        Ok(v) => v,
        Err(_) => return Err(codes::ERROR_NOMEMORY),
    };
    // Native-order bytes; no allocation for a pattern without names.
    let (names, names_len) = tail_head(units.as_slice(), &[], 0)?;
    let bitmap: &[u8] = match &f.bitmap {
        Some(b) => b.as_slice(),
        None => &[],
    };
    let (stream_len, custom) = match serialize::single_stream_len_as::<U>(e) {
        Some(n) => n,
        None => return Err(codes::ERROR_NOMEMORY),
    };
    let tail_len = match names_len.checked_add(bitmap.len()) {
        Some(m) => match m.checked_add(stream_len) {
            Some(k) => k,
            None => return Err(codes::ERROR_NOMEMORY),
        },
        None => return Err(codes::ERROR_NOMEMORY),
    };
    let start = serialize::single_head_as::<U>(stream_len, custom);
    let tables: &[u8] = if custom {
        serialize::single_tables(e).as_slice()
    } else {
        &[]
    };
    let record = serialize::single_record_as::<U>(e);
    let pieces = [names.as_slice(), bitmap, start.as_slice(), tables, record.as_slice(), e.pattern];
    assert(pieces_len(pieces@) == tail_len) by {
        reveal_with_fuel(pieces_len, 7);
        assert(pieces@.drop_last().drop_last().drop_last().drop_last().drop_last().drop_last() =~= Seq::<
            &[u8],
        >::empty());
    }
    let (p, _hash) = place_pieces::<U>(
        &pieces,
        tail_len,
        names_len,
        bitmap.len(),
        stream_len,
        memctl,
        0,
        Some(f.capture_count),
        None,
    )?;
    Ok(p)
}

} // verus!

verus! {

/// A value on 128 bytes of its own: two 64-byte cache lines, which Neoverse
/// cores fetch as a pair. Every match takes a shard's read lock and loads the
/// epoch; packed together, each core's lock write invalidates the line the
/// other cores read the neighbouring shards and the epoch from, and which
/// of them share a line would depend on the layout.
#[derive(Debug, Default)]
#[repr(align(128))]
pub(crate) struct Line<T>(T);

use registry::Epoch;

// The epoch's line: 128 bytes, 128-aligned. rustc checks the directive when
// it compiles the crate for Verus.
global layout Line<Epoch> is size == 128, align == 128;

} // verus!

// Every build checks the layout the padding is for: each shard and the
// epoch is 128-aligned and a whole number of 128-byte units, at an offset
// in Tables that is a multiple of 128, and Tables (so the static holding
// it) is 128-aligned. Verus cannot state the shards' layout (std types),
// so these are rustc's const checks.
const _: () = {
    const fn lines<U: Unit>() -> bool {
        let shard = size_of::<Line<registry::Shard<U>>>();
        align_of::<Line<registry::Shard<U>>>() == 128
            && shard.is_multiple_of(128)
            && align_of::<Line<registry::Epoch>>() == 128
            && size_of::<Line<registry::Epoch>>() == 128
            && align_of::<Tables<U>>() == 128
            && core::mem::offset_of!(Tables<U>, registry).is_multiple_of(128)
    }
    assert!(lines::<u8>() && lines::<u16>() && lines::<u32>());
};

verus! {

// std's locks and their guards, opaque: verified code takes a lock only
// through `RwLock::write` and `Mutex::lock`, poisoned or not, and holds
// the guard as a value it drops (the fork handlers, #1614; verus/SEAMS.md,
// S-cr27).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExRwLock<T: ?Sized>(RwLock<T>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExMutex<T: ?Sized>(Mutex<T>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExRwLockWriteGuard<'a, T: ?Sized + 'a>(RwLockWriteGuard<'a, T>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExMutexGuard<'a, T: ?Sized + 'a>(MutexGuard<'a, T>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExPoisonError<T>(PoisonError<T>);

// `RwLock::write`, `Mutex::lock` and `PoisonError::into_inner`, callable:
// a guard of the lock, which no contract reads (S-cr27).
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<T: ?Sized>[ RwLock::<T>::write ](l: &RwLock<T>) -> Result<
    RwLockWriteGuard<'_, T>,
    PoisonError<RwLockWriteGuard<'_, T>>,
>;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<T: ?Sized>[ Mutex::<T>::lock ](m: &Mutex<T>) -> Result<
    MutexGuard<'_, T>,
    PoisonError<MutexGuard<'_, T>>,
>;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<T>[ PoisonError::<T>::into_inner ](e: PoisonError<T>) -> T;

/// One width's side tables: the registry of originals and the cache of
/// bytewise copies' patterns ([`Unit::code_tables`]).
#[derive(Debug, Default)]
#[verifier::reject_recursive_types(U)]
pub(crate) struct Tables<U: Unit> {
    registry: registry::Table<U>,
    cache: Mutex<cache::Lru<U>>,
    /// The patterns of bytewise copies that `pcre2_jit_compile` gave
    /// `PCRE2_MATCH_INVALID_UTF` ([`invalid_variant`]), by tail, as `cache`.
    invalid: Mutex<cache::Lru<U>>,
    /// Compiled patterns by their exact compile inputs ([`compiled`]).
    compiled: Mutex<compiled::Lru<U>>,
}

/// Every lock of one width's side tables, held by the thread that forks
/// from `pthread_atfork`'s prepare handler until its parent or child
/// handler drops it ([`crate::fork`], #1614): `fork` copies only that
/// thread, so a lock another thread held at the fork would stay held in
/// the child.
#[verifier::reject_recursive_types(U)]
pub(crate) struct Held<U: Unit> {
    _shards: Vec<RwLockWriteGuard<'static, registry::Entries<U>>>,
    _cache: MutexGuard<'static, cache::Lru<U>>,
    _invalid: MutexGuard<'static, cache::Lru<U>>,
    _compiled: MutexGuard<'static, compiled::Lru<U>>,
}

/// `l`'s write lock, poisoned or not, as the other paths take it.
fn write_lock<T>(l: &'static RwLock<T>) -> RwLockWriteGuard<'static, T> {
    match l.write() {
        Ok(g) => g,
        Err(e) => e.into_inner(),
    }
}

/// `m`'s lock, poisoned or not, as the other paths take it.
fn mutex_lock<T>(m: &'static Mutex<T>) -> MutexGuard<'static, T> {
    match m.lock() {
        Ok(g) => g,
        Err(e) => e.into_inner(),
    }
}

impl<U: Unit> Tables<U> {
    /// Takes every registry shard's write lock, in shard order
    /// ([`registry::hold`]), then the `cache`, `invalid` and `compiled`
    /// locks. No other path holds one of these while it takes another, so
    /// the order cannot deadlock with them; each waits only for a short
    /// visit to end. `None`, with no lock taken, when the room for the
    /// shards' guards cannot be allocated (ABI-044).
    pub(crate) fn hold(&'static self) -> Option<Held<U>> {
        let shards = registry::hold(&self.registry)?;
        Some(Held {
            _shards: shards,
            _cache: mutex_lock(&self.cache),
            _invalid: mutex_lock(&self.invalid),
            _compiled: mutex_lock(&self.compiled),
        })
    }
}

} // verus!

/// The originals: block address to (tail hash, compiled pattern). Sharded by
/// address so that matches on different patterns rarely share a lock.
///
/// Verified (verus/theorems/CR11.md, "The registry's epoch"): every
/// registration that replaces an entry, every release that removes one,
/// and every swap that replaces one, bumps the width's epoch while it
/// holds its shard's write lock, past the epoch seen when it began; a
/// registration at a free address adds its entry and leaves the epoch; a
/// lookup, a release that removes nothing and a swap that replaces
/// nothing leave the map as it was. The epoch ([`Epoch`]) only rises: a read after a
/// token of an earlier read or bump returns at least that value, and a
/// bump returns more. Trusted: the locks ([`with_read`], [`with_write`]),
/// the `HashMap` operations ([`map_get`], [`map_insert`], [`map_remove`])
/// and the premise that the epoch never reaches `u64::MAX` ([`room`]).
pub(crate) mod registry {
    use super::*;
    use vstd::atomic_ghost::{AtomicInvariantPredicate, AtomicU64 as GhostAtomicU64};
    use vstd::atomic_with_ghost;
    use vstd::resource::Loc;
    use vstd::resource::algebra::ResourceAlgebra;
    use vstd::resource::pcm::{PCM, Resource};

    verus! {

    const SHARDS: usize = 16;

    /// A hasher for block addresses: a multiply and a fold, enough for
    /// keys that are distinct, 8-byte aligned addresses. vstd's `Hasher`
    /// states nothing of a hash, and no contract reads one: a poor hash
    /// only slows the map.
    #[derive(Debug, Default)]
    pub(super) struct AddrHasher(u64);

    impl Hasher for AddrHasher {
        fn finish(&self) -> u64 {
            self.0
        }

        fn write(&mut self, bytes: &[u8]) {
            let mut i = 0;
            while i < bytes.len()
                invariant
                    i <= bytes@.len(),
                decreases bytes@.len() - i,
            {
                self.0 = (self.0 ^ bytes[i] as u64).wrapping_mul(0x100_0000_01b3);
                i += 1;
            }
        }

        fn write_usize(&mut self, n: usize) {
            let m = (n as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            self.0 = m ^ (m >> 29);
        }
    }

    } // verus!

    type BuildHasherDefault = core::hash::BuildHasherDefault<AddrHasher>;

    /// One shard's map: block address to (tail hash, pattern).
    #[derive(Debug)]
    pub(crate) struct Entries<U: Unit>(HashMap<usize, (u64, Arc<Regex<U>>), BuildHasherDefault>);

    impl<U: Unit> Default for Entries<U> {
        fn default() -> Self {
            Entries(HashMap::default())
        }
    }

    pub(super) type Shard<U> = RwLock<Entries<U>>;

    verus! {

    /// One width's registry.
    #[derive(Debug)]
    #[verifier::reject_recursive_types(U)]
    pub(crate) struct Table<U: Unit>([Line<RwLock<Entries<U>>>; SHARDS]);

    /// `addr`'s shard of this width's registry.
    fn shard<U: Unit>(addr: usize) -> &'static Shard<U> {
        &U::code_tables().registry.0[(addr >> 4) % SHARDS].0
    }

    /// Every shard's write lock of `table`, in shard order, for
    /// [`Tables::hold`]. The room for the guards is reserved fallibly
    /// before the first lock is taken, so a failed allocation aborts
    /// nothing: it is `None`, with no lock taken (docs/abi-changes.md,
    /// ABI-044).
    pub(super) fn hold<U: Unit>(table: &'static Table<U>) -> Option<Vec<RwLockWriteGuard<'static, Entries<U>>>> {
        let mut held = Vec::new();
        if object::vec_try_reserve(&mut held, SHARDS).is_err() {
            return None;
        }
        let mut i = 0;
        while i < SHARDS
            invariant
                i <= SHARDS,
                held@.len() == i,
                cg_pcre2::budget::spec_capacity(&held) >= SHARDS,
            decreases SHARDS - i,
        {
            object::vec_push(&mut held, write_lock(&table.0[i].0));
            i += 1;
        }
        Some(held)
    }

    } // verus!

    impl<U: Unit> Default for Table<U> {
        fn default() -> Self {
            Table(core::array::from_fn(|_| Line(RwLock::default())))
        }
    }

    /// How many shards of `table` are free to write now, for tests.
    #[cfg(test)]
    pub(super) fn free_shards<U: Unit>(table: &Table<U>) -> usize {
        let free = |l: &&Line<Shard<U>>| {
            !matches!(l.0.try_write(), Err(std::sync::TryLockError::WouldBlock))
        };
        table.0.iter().filter(free).count()
    }

    /// Each width's epoch, on a line of its own ([`epoch_of`]).
    static EPOCH_8: Line<Epoch> = Line(Epoch::new());
    static EPOCH_16: Line<Epoch> = Line(Epoch::new());
    static EPOCH_32: Line<Epoch> = Line(Epoch::new());

    /// The line holding this width's epoch, for the layout test.
    #[cfg(test)]
    pub(super) fn epoch_line<U: Unit>() -> usize {
        core::ptr::from_ref(epoch_of::<U>()) as usize
    }

    impl core::fmt::Debug for Epoch {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("Epoch")
        }
    }

    verus! {

    // A shard's map, opaque: verified code reads it through `view`.
    #[cfg(verus_keep_ghost)]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[verifier::reject_recursive_types(U)]
    #[allow(missing_debug_implementations, unreachable_pub)]
    pub struct ExEntries<U: Unit>(Entries<U>);

    /// A shard's entries, as a map.
    pub(crate) uninterp spec fn view<U: Unit>(m: Entries<U>) -> Map<usize, (u64, Arc<Regex<U>>)>;

    /// The entry at `addr`.
    ///
    /// Trusted (CR11.md, S-cr21): `HashMap::get`.
    #[verifier::external_body]
    #[inline(always)]
    fn map_get<U: Unit>(m: &Entries<U>, addr: usize) -> (r: Option<&(u64, Arc<Regex<U>>)>)
        ensures
            r is Some <==> view(*m).dom().contains(addr),
            r matches Some(e) ==> *e == view(*m)[addr],
    {
        m.0.get(&addr)
    }

    /// A shard's entry: the tail hash and the pattern.
    pub(crate) type Entry<U> = (u64, Arc<Regex<U>>);

    /// Puts `e` at `addr`, returning what was there. When the table has
    /// no room for another entry and cannot grow, `Err(e)`, with the
    /// entries as they were. An entry already there is replaced in place:
    /// `HashMap::insert` reserves room for one more first, and so can
    /// grow a full table even when the key is there.
    ///
    /// Trusted (CR11.md, S-cr21): `HashMap::try_reserve` and
    /// `HashMap::insert`.
    #[verifier::external_body]
    #[inline(always)]
    fn map_insert<U: Unit>(m: &mut Entries<U>, addr: usize, e: Entry<U>) -> (r: Result<Option<Entry<U>>, Entry<U>>)
        ensures
            r is Ok ==> view(*final(m)) == view(*old(m)).insert(addr, e),
            r matches Ok(o) ==> (o is Some <==> view(*old(m)).dom().contains(addr)),
            r matches Ok(Some(o)) ==> o == view(*old(m))[addr],
            r matches Err(x) ==> view(*final(m)) == view(*old(m)) && x == e,
            r is Err ==> !view(*old(m)).dom().contains(addr),
    {
        if let Some(v) = m.0.get_mut(&addr) {
            return Ok(Some(core::mem::replace(v, e)));
        }
        if m.0.try_reserve(1).is_err() {
            return Err(e);
        }
        Ok(m.0.insert(addr, e))
    }

    /// Takes the entry at `addr` out.
    ///
    /// Trusted (CR11.md, S-cr21): `HashMap::remove`.
    #[verifier::external_body]
    #[inline(always)]
    fn map_remove<U: Unit>(m: &mut Entries<U>, addr: usize) -> (r: Option<(u64, Arc<Regex<U>>)>)
        ensures
            view(*final(m)) == view(*old(m)).remove(addr),
            r is Some <==> view(*old(m)).dom().contains(addr),
            r matches Some(o) ==> o == view(*old(m))[addr],
    {
        m.0.remove(&addr)
    }

    // ---- The epoch ----

    /// The epoch's ghost state: its value (`auth`, which the atomic's
    /// invariant holds) and a lower bound on it (`low`, which a reader
    /// holds).
    #[allow(dead_code, unreachable_pub)]
    pub ghost enum Mono {
        Valid { auth: Option<nat>, low: nat },
        Invalid,
    }

    impl ResourceAlgebra for Mono {
        open spec fn valid(self) -> bool {
            match self {
                Mono::Valid { auth, low } => auth matches Some(n) ==> low <= n,
                Mono::Invalid => false,
            }
        }

        open spec fn op(a: Self, b: Self) -> Self {
            match (a, b) {
                (Mono::Valid { auth: a1, low: l1 }, Mono::Valid { auth: a2, low: l2 }) => {
                    if a1 is Some && a2 is Some {
                        Mono::Invalid
                    } else {
                        Mono::Valid {
                            auth: if a1 is Some { a1 } else { a2 },
                            low: if l1 >= l2 { l1 } else { l2 },
                        }
                    }
                },
                _ => Mono::Invalid,
            }
        }

        proof fn associative(a: Self, b: Self, c: Self) {
        }

        proof fn commutative(a: Self, b: Self) {
        }

        proof fn valid_op(a: Self, b: Self) {
        }
    }

    impl PCM for Mono {
        open spec fn unit() -> Self {
            Mono::Valid { auth: None, low: 0 }
        }

        proof fn op_unit(self) {
        }

        proof fn unit_valid() {
        }
    }

    /// The atomic holds the epoch's value, and its ghost state that value
    /// as `auth`.
    #[allow(unreachable_pub)]
    pub struct EpochPred;

    impl AtomicInvariantPredicate<Loc, u64, Resource<Mono>> for EpochPred {
        open spec fn atomic_inv(k: Loc, v: u64, g: Resource<Mono>) -> bool {
            g.loc() == k && g.value() == (Mono::Valid { auth: Some(v as nat), low: v as nat })
        }
    }

    /// A width's epoch: counts the registry's changes, and only rises.
    pub(crate) struct Epoch {
        atomic: GhostAtomicU64<Loc, Resource<Mono>, EpochPred>,
    }

    /// `r` shows that epoch `e` was at least `n`.
    pub(crate) open spec fn seen(r: Resource<Mono>, e: Epoch, n: nat) -> bool {
        r.loc() == e.loc() && r.value() == (Mono::Valid { auth: None, low: n })
    }

    /// `t` shows that epoch `e` was past `n`.
    pub(crate) open spec fn past(t: Resource<Mono>, e: Epoch, n: nat) -> bool {
        t.loc() == e.loc() && (t.value() matches Mono::Valid { auth: None, low } && low > n)
    }

    /// The premise that the epoch never reaches `u64::MAX`: at a change a
    /// nanosecond, that takes 584 years. It holds only of the value the
    /// epoch holds: `g` is the epoch's authoritative resource (its loc, and
    /// an `auth` part, which only the epoch's invariant holds), with `v` as
    /// its value, so no other value can be passed.
    ///
    /// Trusted (CR11.md, S-cr21).
    #[verifier::external_body]
    proof fn room(e: Epoch, tracked g: &Resource<Mono>, v: int)
        requires
            0 <= v,
            g.loc() == e.loc(),
            g.value() == (Mono::Valid { auth: Some(v as nat), low: v as nat }),
        ensures
            v < u64::MAX,
    {
    }

    impl Epoch {
        pub(crate) closed spec fn wf(&self) -> bool {
            self.atomic.well_formed()
        }

        pub(crate) closed spec fn loc(&self) -> Loc {
            self.atomic.constant()
        }

        /// A new epoch, at 0: a constant, so that each width's epoch is a
        /// static of its own ([`epoch_of`]).
        pub(crate) const fn new() -> (e: Epoch)
            ensures
                e.wf(),
        {
            let tracked r = Resource::<Mono>::alloc(Mono::Valid { auth: Some(0), low: 0 });
            Epoch { atomic: GhostAtomicU64::new(Ghost(r.loc()), 0, Tracked(r)) }
        }

        /// A token for the epoch's value now, without reading it.
        pub(crate) fn observe(&self) -> (r: (Ghost<nat>, Tracked<Resource<Mono>>))
            requires
                self.wf(),
            ensures
                seen(r.1@, *self, r.0@),
        {
            let tracked mut out: Resource<Mono>;
            let ghost mut n: nat;
            atomic_with_ghost!(&self.atomic => no_op(); update prev -> next; ghost g => {
                let tracked (a, b) = g.split(
                    Mono::Valid { auth: Some(prev as nat), low: prev as nat },
                    Mono::Valid { auth: None, low: prev as nat },
                );
                g = a;
                out = b;
                n = prev as nat;
            });
            (Ghost(n), Tracked(out))
        }

        /// The epoch now: at least any `n` a held token `lb` shows, with a
        /// token for the value read.
        pub(crate) fn read(&self, Tracked(lb): Tracked<&Resource<Mono>>, Ghost(n): Ghost<nat>) -> (r: (
            u64,
            Tracked<Resource<Mono>>,
        ))
            requires
                self.wf(),
                seen(*lb, *self, n),
            ensures
                r.0 as nat >= n,
                seen(r.1@, *self, r.0 as nat),
        {
            let tracked mut out: Resource<Mono>;
            let v = atomic_with_ghost!(&self.atomic => load(); returning ret; ghost g => {
                g.validate_2(lb);
                let tracked (a, b) = g.split(
                    Mono::Valid { auth: Some(ret as nat), low: ret as nat },
                    Mono::Valid { auth: None, low: ret as nat },
                );
                g = a;
                out = b;
            });
            (v, Tracked(out))
        }

        /// Bumps the epoch by one: the new value is past any `n` a held
        /// token `lb` shows, with a token for it.
        pub(crate) fn bump(&self, Tracked(lb): Tracked<&Resource<Mono>>, Ghost(n): Ghost<nat>) -> (r: (
            Ghost<nat>,
            Tracked<Resource<Mono>>,
        ))
            requires
                self.wf(),
                seen(*lb, *self, n),
            ensures
                r.0@ > n,
                seen(r.1@, *self, r.0@),
        {
            let tracked mut out: Resource<Mono>;
            let ghost mut w: nat;
            atomic_with_ghost!(&self.atomic => fetch_add(1); update prev -> next; ghost g => {
                g.validate_2(lb);
                room(*self, &g, prev);
                let tracked g2 = g.update(Mono::Valid { auth: Some(next as nat), low: next as nat });
                let tracked (a, b) = g2.split(
                    Mono::Valid { auth: Some(next as nat), low: next as nat },
                    Mono::Valid { auth: None, low: next as nat },
                );
                g = a;
                out = b;
                w = next as nat;
            });
            (Ghost(w), Tracked(out))
        }
    }

    impl Default for Epoch {
        fn default() -> (e: Epoch) {
            Epoch::new()
        }
    }

    /// This width's epoch ([`epoch_of`]).
    pub(crate) uninterp spec fn the_epoch<U: Unit>() -> Epoch;

    /// This width's epoch, the static [`Epoch::new`] made for it: one load
    /// on every match call, with no check that the width's tables are built.
    ///
    /// Trusted (CR11.md, S-cr21): the statics are outside `verus!`; each is
    /// the one `Epoch::new` made, and a static never moves.
    #[verifier::external_body]
    #[inline(always)]
    fn epoch_of<U: Unit>() -> (e: &'static Epoch)
        ensures
            e.wf(),
            *e == the_epoch::<U>(),
    {
        match U::TAG {
            0 => &EPOCH_8.0,
            16 => &EPOCH_16.0,
            _ => &EPOCH_32.0,
        }
    }

    // ---- The shards ----

    /// A visit under a shard's read lock.
    pub(crate) trait Look<U: Unit>: Sized {
        spec fn post(&self, m: Map<usize, (u64, Arc<Regex<U>>)>, r: Option<Arc<Regex<U>>>) -> bool;

        fn look(self, m: &Entries<U>) -> (r: Option<Arc<Regex<U>>>)
            ensures
                self.post(view(*m), r),
        ;
    }

    /// What a change under a shard's write lock gives: the pattern it took
    /// out (to be dropped outside the lock), and a token for the epoch it
    /// bumped to, if it changed the map.
    /// The third field is `false` only for an [`Insert`] that found no
    /// room for the entry.
    pub(crate) type Changed<U> = (Option<Arc<Regex<U>>>, Tracked<Option<Resource<Mono>>>, bool);

    /// A visit under a shard's write lock.
    pub(crate) trait Change<U: Unit>: Sized {
        /// What the visit needs to run: its epoch is well formed and its
        /// token is that epoch's.
        spec fn ready(&self) -> bool;

        spec fn post(
            &self,
            m0: Map<usize, (u64, Arc<Regex<U>>)>,
            m1: Map<usize, (u64, Arc<Regex<U>>)>,
            r: Changed<U>,
        ) -> bool;

        fn change(self, m: &mut Entries<U>) -> (r: Changed<U>)
            requires
                self.ready(),
            ensures
                self.post(view(*old(m)), view(*final(m)), r),
        ;
    }

    /// Runs `v` on `addr`'s shard under its read lock.
    ///
    /// Trusted (CR11.md, S-cr21): `RwLock::read`, which Verus does not
    /// support.
    #[verifier::external_body]
    #[inline(always)]
    fn with_read<U: Unit, V: Look<U>>(addr: usize, v: V) -> (r: Option<Arc<Regex<U>>>)
        ensures
            exists|m: Map<usize, (u64, Arc<Regex<U>>)>| #[trigger] v.post(m, r),
    {
        v.look(&shard::<U>(addr).read().unwrap_or_else(PoisonError::into_inner))
    }

    /// Runs `v` on `addr`'s shard under its write lock, which is held
    /// until `v` returns.
    ///
    /// Trusted (CR11.md, S-cr21): `RwLock::write`, which Verus does not
    /// support.
    #[verifier::external_body]
    #[inline(always)]
    fn with_write<U: Unit, V: Change<U>>(addr: usize, v: V) -> (r: Changed<U>)
        requires
            v.ready(),
        ensures
            exists|m0: Map<usize, (u64, Arc<Regex<U>>)>, m1: Map<usize, (u64, Arc<Regex<U>>)>|
                #[trigger] v.post(m0, m1, r),
    {
        v.change(&mut shard::<U>(addr).write().unwrap_or_else(PoisonError::into_inner))
    }

    /// The lookup: the pattern registered at `addr` with tail hash `hash`.
    pub(crate) struct Get {
        pub(crate) addr: usize,
        pub(crate) hash: u64,
    }

    impl<U: Unit> Look<U> for Get {
        open spec fn post(&self, m: Map<usize, (u64, Arc<Regex<U>>)>, r: Option<Arc<Regex<U>>>) -> bool {
            &&& r is Some <==> m.dom().contains(self.addr) && m[self.addr].0 == self.hash
            &&& r matches Some(re) ==> re == m[self.addr].1
        }

        #[inline(always)]
        fn look(self, m: &Entries<U>) -> Option<Arc<Regex<U>>> {
            match map_get(m, self.addr) {
                Some(e) => {
                    if e.0 == self.hash {
                        Some(Arc::clone(&e.1))
                    } else {
                        None
                    }
                },
                None => None,
            }
        }
    }

    /// A registration: `regex` at `addr` with tail hash `hash`, bumping
    /// `epoch` past `n`, which the token `seen` shows, when it replaces an
    /// entry. A registration at a free address changes no answer a cache
    /// can hold: caches record only patterns found, and a release bumps
    /// the epoch (CR11.md, "Why a slot is sound").
    #[verifier::reject_recursive_types(U)]
    pub(crate) struct Insert<'e, U: Unit> {
        pub(crate) addr: usize,
        pub(crate) hash: u64,
        pub(crate) regex: Arc<Regex<U>>,
        pub(crate) epoch: &'e Epoch,
        pub(crate) seen: Tracked<Resource<Mono>>,
        pub(crate) n: Ghost<nat>,
    }

    impl<'e, U: Unit> Change<U> for Insert<'e, U> {
        open spec fn ready(&self) -> bool {
            self.epoch.wf() && seen(self.seen@, *self.epoch, self.n@)
        }

        open spec fn post(
            &self,
            m0: Map<usize, (u64, Arc<Regex<U>>)>,
            m1: Map<usize, (u64, Arc<Regex<U>>)>,
            r: Changed<U>,
        ) -> bool {
            &&& r.2 ==> m1 == m0.insert(self.addr, (self.hash, self.regex))
            &&& r.2 && m0.dom().contains(self.addr) ==> (r.1@ matches Some(t) && past(t, *self.epoch, self.n@))
            &&& r.2 && !m0.dom().contains(self.addr) ==> r.0 is None && r.1@ is None
            &&& !r.2 ==> m1 == m0 && r.0 == Some(self.regex) && r.1@ is None
        }

        #[inline(always)]
        fn change(self, m: &mut Entries<U>) -> Changed<U> {
            let Tracked(lb) = self.seen;
            match map_insert(m, self.addr, (self.hash, self.regex)) {
                Ok(Some(o)) => {
                    let (Ghost(w), Tracked(t)) = self.epoch.bump(Tracked(&lb), self.n);
                    (Some(o.1), Tracked(Some(t)), true)
                },
                Ok(None) => (None, Tracked(None), true),
                Err(e) => (Some(e.1), Tracked(None), false),
            }
        }
    }

    /// A release: the pattern at `addr` if its tail hash is `hash`, taken
    /// out, bumping `epoch` past `n`, which the token `seen` shows; nothing
    /// otherwise.
    pub(crate) struct Remove<'e> {
        pub(crate) addr: usize,
        pub(crate) hash: u64,
        pub(crate) epoch: &'e Epoch,
        pub(crate) seen: Tracked<Resource<Mono>>,
        pub(crate) n: Ghost<nat>,
    }

    impl<'e, U: Unit> Change<U> for Remove<'e> {
        open spec fn ready(&self) -> bool {
            self.epoch.wf() && seen(self.seen@, *self.epoch, self.n@)
        }

        open spec fn post(
            &self,
            m0: Map<usize, (u64, Arc<Regex<U>>)>,
            m1: Map<usize, (u64, Arc<Regex<U>>)>,
            r: Changed<U>,
        ) -> bool {
            if m0.dom().contains(self.addr) && m0[self.addr].0 == self.hash {
                &&& m1 == m0.remove(self.addr)
                &&& r.0 == Some(m0[self.addr].1)
                &&& r.1@ matches Some(t) && past(t, *self.epoch, self.n@)
            } else {
                &&& m1 == m0
                &&& r.0 is None && r.1@ is None
            }
        }

        #[inline(always)]
        fn change(self, m: &mut Entries<U>) -> Changed<U> {
            let Tracked(lb) = self.seen;
            let found = match map_get(m, self.addr) {
                Some(e) => e.0 == self.hash,
                None => false,
            };
            if !found {
                return (None, Tracked(None), true);
            }
            let removed = map_remove(m, self.addr);
            let (Ghost(w), Tracked(t)) = self.epoch.bump(Tracked(&lb), self.n);
            match removed {
                Some(o) => (Some(o.1), Tracked(Some(t)), true),
                None => (None, Tracked(Some(t)), true),
            }
        }
    }

    /// A swap: the pattern at `addr` replaced by `regex` if its tail hash
    /// is `hash` and the pattern there is at address `old` (the one the
    /// caller resolved), bumping `epoch` past `n`, which the token `seen`
    /// shows; nothing otherwise, and `regex` comes back. A swap that lost a
    /// race with a release or another swap so changes nothing.
    #[verifier::reject_recursive_types(U)]
    pub(crate) struct Swap<'e, U: Unit> {
        pub(crate) addr: usize,
        pub(crate) hash: u64,
        pub(crate) old: usize,
        pub(crate) regex: Arc<Regex<U>>,
        pub(crate) epoch: &'e Epoch,
        pub(crate) seen: Tracked<Resource<Mono>>,
        pub(crate) n: Ghost<nat>,
    }

    impl<'e, U: Unit> Change<U> for Swap<'e, U> {
        open spec fn ready(&self) -> bool {
            self.epoch.wf() && seen(self.seen@, *self.epoch, self.n@)
        }

        open spec fn post(
            &self,
            m0: Map<usize, (u64, Arc<Regex<U>>)>,
            m1: Map<usize, (u64, Arc<Regex<U>>)>,
            r: Changed<U>,
        ) -> bool {
            ||| {
                &&& m0.dom().contains(self.addr) && m0[self.addr].0 == self.hash
                &&& m1 == m0.insert(self.addr, (self.hash, self.regex))
                &&& r.0 == Some(m0[self.addr].1)
                &&& r.1@ matches Some(t) && past(t, *self.epoch, self.n@)
            }
            ||| {
                &&& m1 == m0
                &&& r.0 == Some(self.regex) && r.1@ is None
            }
        }

        #[inline(always)]
        fn change(self, m: &mut Entries<U>) -> Changed<U> {
            let Tracked(lb) = self.seen;
            let found = match map_get(m, self.addr) {
                Some(e) => e.0 == self.hash && super::regex_addr(&e.1) == self.old,
                None => false,
            };
            if !found {
                return (Some(self.regex), Tracked(None), true);
            }
            // The entry is there, so `map_insert` does not reserve and
            // cannot fail (its `Err` needs a new key).
            let displaced = match map_insert(m, self.addr, (self.hash, self.regex)) {
                Ok(d) => d,
                Err(e) => return (Some(e.1), Tracked(None), true),
            };
            let (Ghost(w), Tracked(t)) = self.epoch.bump(Tracked(&lb), self.n);
            match displaced {
                Some(o) => (Some(o.1), Tracked(Some(t)), true),
                None => (None, Tracked(Some(t)), true),
            }
        }
    }

    /// [`get`] after reading the epoch, for the tests.
    #[cfg(test)]
    pub(super) fn get_now<U: Unit>(addr: usize, hash: u64) -> Option<Arc<Regex<U>>> {
        let (_n, Tracked(t)) = epoch::<U>();
        get(addr, hash, Tracked(&t), Ghost(_n as nat))
    }

    /// The width's epoch now ([`Epoch::read`]), with a token that shows it
    /// was read: [`get`] takes one, so a lookup comes after the read of the
    /// epoch it is recorded under (CR11.md, step 2).
    #[inline(always)]
    pub(super) fn epoch<U: Unit>() -> (r: (u64, Tracked<Resource<Mono>>))
        ensures
            seen(r.1@, the_epoch::<U>(), r.0 as nat),
    {
        let e = epoch_of::<U>();
        let (Ghost(n), Tracked(lb)) = e.observe();
        e.read(Tracked(&lb), Ghost(n))
    }

    /// The pattern of the original registered at `addr` with tail hash
    /// `hash`. The caller has read the epoch (`n`, shown by the token
    /// `read`), so the answer is recorded under an epoch read before it.
    #[inline(always)]
    pub(super) fn get<U: Unit>(
        addr: usize,
        hash: u64,
        Tracked(read): Tracked<&Resource<Mono>>,
        Ghost(n): Ghost<nat>,
    ) -> Option<Arc<Regex<U>>>
        requires
            seen(*read, the_epoch::<U>(), n),
    {
        with_read::<U, _>(addr, Get { addr, hash })
    }

    /// Registers the original at `addr`. An entry left by an original
    /// released with plain `free()` is replaced; its pattern is dropped
    /// after the lock. `false`, with nothing registered, when the shard
    /// has no room and cannot grow.
    pub(super) fn insert<U: Unit>(addr: usize, hash: u64, regex: Arc<Regex<U>>) -> bool {
        let epoch = epoch_of::<U>();
        let (n, seen) = epoch.observe();
        with_write::<U, _>(addr, Insert { addr, hash, regex, epoch, seen, n }).2
    }

    /// Removes the original at `addr` if it has tail hash `hash`,
    /// returning its pattern (dropped by the caller, outside the lock).
    pub(super) fn remove<U: Unit>(addr: usize, hash: u64) -> Option<Arc<Regex<U>>> {
        let epoch = epoch_of::<U>();
        let (n, seen) = epoch.observe();
        with_write::<U, _>(addr, Remove { addr, hash, epoch, seen, n }).0
    }

    /// Replaces the pattern of the original at `addr`, if it has tail hash
    /// `hash` and is `old`, with `regex` ([`Swap`]). Returns the pattern
    /// that comes out (the old one, or `regex` when nothing changed),
    /// for the caller to drop outside the lock.
    pub(super) fn swap<U: Unit>(addr: usize, hash: u64, old: &Arc<Regex<U>>, regex: Arc<Regex<U>>) -> Option<
        Arc<Regex<U>>,
    > {
        let epoch = epoch_of::<U>();
        let (n, seen) = epoch.observe();
        let old = super::regex_addr(old);
        with_write::<U, _>(addr, Swap { addr, hash, old, regex, epoch, seen, n }).0
    }

    } // verus!

    #[cfg(test)]
    mod insert_room {
        use super::*;

        /// An insert over an entry allocates nothing, even into a full
        /// table, so a `Swap` cannot fail (#1658). `try_reserve(1)` on a
        /// full table rehashes, which a failed allocation would refuse.
        #[test]
        #[allow(clippy::unwrap_used)]
        fn an_insert_over_an_entry_does_not_allocate() {
            let re =
                Arc::new(Regex::<u8>::new(b"a", &cg_pcre2::CompileOptions::default()).unwrap());
            let mut m: Entries<u8> = Entries(HashMap::default());
            let mut k = 1usize;
            m.0.insert(0, (0, Arc::clone(&re)));
            while m.0.len() < m.0.capacity() {
                m.0.insert(k * 16, (0, Arc::clone(&re)));
                k += 1;
            }
            let cap = m.0.capacity();
            let (r, n) =
                crate::alloc_count::counted(|| map_insert(&mut m, 0, (1, Arc::clone(&re))));
            assert!(matches!(r, Ok(Some(_))));
            assert_eq!((n, m.0.capacity()), (0, cap));
            // A new key in the full table does reserve, and gets in.
            let r = map_insert(&mut m, k * 16, (1, Arc::clone(&re)));
            assert!(matches!(r, Ok(None)));
        }
    }

    #[cfg(test)]
    mod lines {
        use super::*;

        /// The 128-byte units of each width's live tables: every shard and
        /// the epoch starts one of its own, so no two of them, and nothing
        /// else in the static, share a cache line.
        fn check<U: Unit>() {
            let tables = U::code_tables();
            let base = core::ptr::from_ref(tables) as usize;
            assert_eq!(base % 128, 0, "the tables at {base:#x}");
            let mut units: Vec<usize> = tables
                .registry
                .0
                .iter()
                .map(|line| core::ptr::from_ref(line) as usize)
                .collect();
            units.push(super::epoch_line::<U>());
            for &a in &units {
                assert_eq!(a % 128, 0, "a line at {a:#x}");
            }
            units.sort_unstable();
            for pair in units.windows(2) {
                assert!(
                    pair[1] - pair[0] >= 128,
                    "lines at {:#x} and {:#x}",
                    pair[0],
                    pair[1]
                );
            }
        }

        #[test]
        fn shards_and_epoch_sit_alone() {
            check::<u8>();
            check::<u16>();
            check::<u32>();
        }
    }
}

/// Compiled patterns by their exact compile inputs (verus/theorems/CK1.md):
/// the pattern's units and every compile option, the character tables by
/// content. A compile whose inputs match an entry shares its pattern, with
/// the engines built in it on first use, and its tail, as
/// `pcre2_code_copy` shares a pattern. Compiles with a recursion guard are
/// never cached, since the guard is a callback the compile must call, and
/// neither are errors. Bounded in entries and in bytes (the tails plus the
/// compiled programs, as the copy cache counts them), least recently used
/// out first; one cache per width. A thread's front answers most repeat
/// compiles before the cache (`Front`), and one of its hits in
/// `FRONT_REFRESH` goes on to the cache to mark the entry used.
pub(crate) mod compiled {
    use super::*;
    use core::hash::Hash;
    use core::sync::atomic::AtomicU64;
    use std::sync::MutexGuard;

    verus! {

    /// At most this many patterns.
    pub(super) const MAX_ENTRIES: usize = 64;
    /// At most this many bytes of tails and compiled programs
    /// (`Info::size`); a pattern bigger than this on its own is compiled
    /// every time.
    pub(super) const MAX_BYTES: usize = 16 << 20;
    /// The bits of the filter of keys seen ([`Lru::seen_before`]); it is
    /// cleared when a quarter of them are set.
    pub(super) const SEEN_BITS: usize = 65536;
    /// The filter's words.
    const SEEN_WORDS: usize = 1024;
    /// When the cache is full, one admissible compile in this many replaces
    /// the least recently used entry.
    pub(super) const FULL_ADMIT_EVERY: u32 = 8;
    /// The index's buckets, each the head of a chain of slots
    /// ([`Index`]); twice [`MAX_ENTRIES`], so chains stay short.
    const BUCKETS: usize = 128;
    /// No slot: the end of a list.
    const NIL: usize = usize::MAX;

    /// A tail and its lengths ([`build_tail`]'s answer).
    pub(super) type Parts = Arc<(Vec<u8>, usize, usize, usize)>;

    /// A cached pattern and its tail, as a hit hands them out.
    pub(super) type Hit<U> = (Arc<Regex<U>>, Parts);

    /// What a slot holds: the options it was compiled with (its units are
    /// its pattern's, `Regex::pattern`), the pattern and its tail.
    #[verifier::reject_recursive_types(U)]
    struct Entry<U: Unit> {
        options: cg_pcre2::CompileOptions,
        regex: Arc<Regex<U>>,
        parts: Parts,
    }

    /// The recency list over slot numbers: `newer[i]` and `older[i]` are
    /// slot `i`'s neighbours, most recently used first.
    struct Order {
        newer: Vec<usize>,
        older: Vec<usize>,
        newest: usize,
        oldest: usize,
    }

    /// The index from a key to its slots: `heads[key % BUCKETS]` is the
    /// first slot of the key's bucket, `next[i]` the one after slot `i`,
    /// and `keys[i]` slot `i`'s key.
    struct Index {
        heads: Vec<usize>,
        next: Vec<usize>,
        keys: Vec<u64>,
        /// Each bucket's slots, in order: what `heads` and `next` link
        /// (ghost, [`Index::wf`]).
        #[allow(dead_code)]
        chains: Ghost<Seq<Seq<usize>>>,
    }

    /// One width's cache: slots on a recency list, and an index from a
    /// keyed hash of the inputs to the slots with it. A lookup and an
    /// insert, with its evictions, take constant time beyond the hashing
    /// and comparing of their inputs.
    #[verifier::reject_recursive_types(U)]
    pub(crate) struct Lru<U: Unit> {
        slots: Vec<Option<Entry<U>>>,
        /// Each slot's charge: its tail and compiled program, in bytes.
        costs: Vec<usize>,
        order: Order,
        index: Index,
        free: Vec<usize>,
        entries: usize,
        bytes: usize,
        max_entries: usize,
        max_bytes: usize,
        /// A bit per key hash of compiles seen ([`Lru::seen_before`]),
        /// made on first use, and how many are set.
        seen: Vec<u64>,
        seen_set: usize,
        /// Admissible compiles while full, counted ([`Lru::room`]).
        full_turn: u32,
    }

    /// `v[i]`, or [`NIL`] past the end (a link is always a slot number or
    /// [`NIL`], so never).
    fn at(v: &[usize], i: usize) -> (r: usize)
        ensures
            i < v@.len() ==> r == v@[i as int],
            i >= v@.len() ==> r == NIL,
    {
        if i < v.len() {
            v[i]
        } else {
            NIL
        }
    }

    /// Sets `v[i]`, when `i` is within `v` (as above, always).
    // Verus specifies `IndexMut` for `Vec`, not for a mutable slice.
    #[allow(clippy::ptr_arg)]
    fn set(v: &mut Vec<usize>, i: usize, x: usize)
        ensures
            i < old(v)@.len() ==> final(v)@ == old(v)@.update(i as int, x),
            i >= old(v)@.len() ==> final(v)@ == old(v)@,
    {
        if i < v.len() {
            v[i] = x;
        }
    }

    /// The bucket of a key.
    #[allow(clippy::cast_possible_truncation)] // below BUCKETS
    fn bucket(key: u64) -> (r: usize)
        ensures
            r < BUCKETS,
            r as int == bucket_of(key),
    {
        (key % (BUCKETS as u64)) as usize
    }

    impl Order {
        fn new() -> Self {
            Order { newer: Vec::new(), older: Vec::new(), newest: NIL, oldest: NIL }
        }

        /// One more slot, on neither side of any.
        fn grow(&mut self) {
            self.newer.push(NIL);
            self.older.push(NIL);
        }

        /// Takes slot `i` off the list.
        fn unlink(&mut self, i: usize) {
            let newer = at(&self.newer, i);
            let older = at(&self.older, i);
            if newer == NIL {
                self.newest = older;
            } else {
                set(&mut self.older, newer, older);
            }
            if older == NIL {
                self.oldest = newer;
            } else {
                set(&mut self.newer, older, newer);
            }
        }

        /// Puts slot `i` at the front of the list.
        fn push_newest(&mut self, i: usize) {
            let old_newest = self.newest;
            set(&mut self.newer, i, NIL);
            set(&mut self.older, i, old_newest);
            if old_newest == NIL {
                self.oldest = i;
            } else {
                set(&mut self.newer, old_newest, i);
            }
            self.newest = i;
        }
    }

    /// The bucket of a key ([`bucket`]).
    spec fn bucket_of(key: u64) -> int {
        (key % (BUCKETS as u64)) as int
    }

    /// `c` is the list of slots from `head` along `next`: distinct slots,
    /// each linked to the one after it and the last to [`NIL`].
    #[verifier::opaque]
    spec fn is_chain(next: Seq<usize>, head: usize, c: Seq<usize>) -> bool {
        &&& c.no_duplicates()
        &&& forall|k: int| 0 <= k < c.len() ==> (#[trigger] c[k]) < next.len()
        &&& head == if c.len() == 0 { NIL } else { c[0] }
        &&& forall|k: int| 0 <= k < c.len() ==> next[#[trigger] c[k] as int] == if k + 1 < c.len() { c[k + 1] } else { NIL }
    }

    proof fn lemma_chain_bounds(next: Seq<usize>, head: usize, c: Seq<usize>)
        requires
            is_chain(next, head, c),
        ensures
            forall|k: int| 0 <= k < c.len() ==> (#[trigger] c[k]) < next.len(),
            c.no_duplicates(),
            c.len() == 0 ==> head == NIL,
            c.len() > 0 ==> head == c[0],
    {
        reveal(is_chain);
    }

    proof fn lemma_chain_at(next: Seq<usize>, head: usize, c: Seq<usize>, k: int)
        requires
            is_chain(next, head, c),
            0 <= k < c.len(),
        ensures
            c[k] < next.len(),
            next[c[k] as int] == if k + 1 < c.len() { c[k + 1] } else { NIL },
    {
        reveal(is_chain);
    }

    /// A list stays one when no link of it changes.
    proof fn lemma_chain_frame(next1: Seq<usize>, next2: Seq<usize>, head: usize, c: Seq<usize>)
        requires
            is_chain(next1, head, c),
            next2.len() >= next1.len(),
            forall|k: int| 0 <= k < c.len() ==> next2[#[trigger] c[k] as int] == next1[c[k] as int],
        ensures
            is_chain(next2, head, c),
    {
        reveal(is_chain);
    }

    /// `i` put first.
    proof fn lemma_chain_cons(next1: Seq<usize>, next2: Seq<usize>, head: usize, c: Seq<usize>, i: usize)
        requires
            is_chain(next1, head, c),
            i < next1.len(),
            !c.contains(i),
            next2 == next1.update(i as int, head),
        ensures
            is_chain(next2, i, seq![i].add(c)),
    {
        reveal(is_chain);
        let d = seq![i].add(c);
        assert forall|k: int| 1 <= k < d.len() implies d[k] == c[k - 1] by {}
        assert forall|k: int| 0 <= k < c.len() implies c[k] != i by {
            assert(c.contains(c[k]));
        }
        assert(d.no_duplicates()) by {
            assert forall|x: int, y: int| 0 <= x < d.len() && 0 <= y < d.len() && x != y implies d[x] != d[y] by {
                if x > 0 && y > 0 {
                    assert(c[x - 1] != c[y - 1]);
                }
            }
        }
        assert forall|k: int| 0 <= k < d.len() implies next2[#[trigger] d[k] as int] == if k + 1 < d.len() { d[k + 1] } else { NIL } by {
            if k > 0 {
                assert(d[k] == c[k - 1]);
                assert(next1[c[k - 1] as int] == if k < c.len() { c[k] } else { NIL });
            }
        }
    }

    /// The first slot taken off.
    proof fn lemma_chain_tail(next: Seq<usize>, head: usize, c: Seq<usize>)
        requires
            is_chain(next, head, c),
            c.len() > 0,
        ensures
            is_chain(next, next[c[0] as int], c.drop_first()),
    {
        reveal(is_chain);
        let d = c.drop_first();
        assert forall|k: int| 0 <= k < d.len() implies next[#[trigger] d[k] as int] == if k + 1 < d.len() { d[k + 1] } else { NIL } by {
            assert(d[k] == c[k + 1]);
        }
        assert(d.no_duplicates()) by {
            assert forall|x: int, y: int| 0 <= x < d.len() && 0 <= y < d.len() && x != y implies d[x] != d[y] by {
                assert(c[x + 1] != c[y + 1]);
            }
        }
    }

    /// The slot at `q > 0` taken off: its predecessor links past it.
    #[verifier::spinoff_prover]
    proof fn lemma_chain_unlink(next1: Seq<usize>, next2: Seq<usize>, head: usize, c: Seq<usize>, q: int)
        requires
            is_chain(next1, head, c),
            0 < q < c.len(),
            next2 == next1.update(c[q - 1] as int, next1[c[q] as int]),
        ensures
            is_chain(next2, head, c.remove(q)),
    {
        reveal(is_chain);
        let d = c.remove(q);
        assert forall|k: int| 0 <= k < d.len() implies d[k] == if k < q { c[k] } else { c[k + 1] } by {}
        assert(d.no_duplicates()) by {
            assert forall|x: int, y: int| 0 <= x < d.len() && 0 <= y < d.len() && x != y implies d[x] != d[y] by {
                let cx = if x < q { x } else { x + 1 };
                let cy = if y < q { y } else { y + 1 };
                assert(c[cx] != c[cy]);
            }
        }
        assert forall|k: int| 0 <= k < d.len() implies next2[#[trigger] d[k] as int] == if k + 1 < d.len() { d[k + 1] } else { NIL } by {
            let ck = if k < q { k } else { k + 1 };
            if ck == q - 1 {
                assert(next2[d[k] as int] == next1[c[q] as int]);
            } else {
                assert(c[ck] != c[q - 1]);
            }
        }
    }

    /// A list of distinct slots below `n` is no longer than `n`.
    proof fn lemma_chain_len(n: nat, c: Seq<usize>)
        requires
            c.no_duplicates(),
            forall|k: int| 0 <= k < c.len() ==> (#[trigger] c[k]) < n,
        ensures
            c.len() <= n,
    {
        let m = c.map_values(|x: usize| x as int);
        assert(m.no_duplicates()) by {
            assert forall|x: int, y: int| 0 <= x < m.len() && 0 <= y < m.len() && x != y implies m[x] != m[y] by {
                assert(c[x] != c[y]);
            }
        }
        m.unique_seq_to_set();
        let r = vstd::set_lib::set_int_range(0, n as int);
        vstd::set_lib::lemma_int_range(0, n as int);
        assert(m.to_set().subset_of(r)) by {
            assert forall|v: int| #[trigger] m.to_set().contains(v) implies r.contains(v) by {
                let k = choose|k: int| 0 <= k < m.len() && m[k] == v;
                assert(c[k] < n);
            }
        }
        vstd::set_lib::lemma_len_subset(m.to_set(), r);
    }

    impl Index {
        /// The lists are the buckets of `n` slots.
        spec fn wf(&self, n: nat) -> bool {
            &&& self.next@.len() == n
            &&& self.keys@.len() == n
            &&& self.chains@.len() == BUCKETS
            &&& self.heads@.len() == BUCKETS || (self.heads@.len() == 0 && forall|b: int| 0 <= b < BUCKETS ==> (#[trigger] self.chains@[b]).len() == 0)
            &&& self.heads@.len() == BUCKETS ==> forall|b: int| 0 <= b < BUCKETS ==> is_chain(self.next@, self.heads@[b], #[trigger] self.chains@[b])
            &&& forall|b: int, k: int| 0 <= b < BUCKETS && 0 <= k < self.chains@[b].len()
                ==> bucket_of(self.keys@[#[trigger] self.chains@[b][k] as int]) == b
            &&& forall|b: int, k: int| 0 <= b < BUCKETS && 0 <= k < self.chains@[b].len()
                ==> (#[trigger] self.chains@[b][k]) < n
        }

        /// Slot `i` is on its key's bucket's list.
        spec fn indexed(&self, i: int) -> bool {
            self.chains@[bucket_of(self.keys@[i])].contains(i as usize)
        }

        /// Slot `i` is on no list.
        spec fn unlisted(&self, i: usize) -> bool {
            forall|b: int| 0 <= b < BUCKETS ==> !(#[trigger] self.chains@[b]).contains(i)
        }

        fn new() -> (r: Self)
            ensures
                r.wf(0),
        {
            Index { heads: Vec::new(), next: Vec::new(), keys: Vec::new(), chains: Ghost(Seq::new(BUCKETS as nat, |b: int| Seq::empty())) }
        }

        /// One more slot, on no list.
        fn grow(&mut self)
            ensures
                old(self).wf(old(self).next@.len()) ==> final(self).wf(old(self).next@.len() + 1),
                final(self).chains@ == old(self).chains@,
                final(self).keys@.len() == old(self).keys@.len() + 1,
                forall|i: int| 0 <= i < old(self).keys@.len() ==> final(self).keys@[i] == old(self).keys@[i],
        {
            let ghost s0 = *self;
            self.next.push(NIL);
            self.keys.push(0);
            proof {
                if s0.wf(s0.next@.len()) && self.heads@.len() == BUCKETS {
                    assert forall|b: int| 0 <= b < BUCKETS implies is_chain(self.next@, self.heads@[b], #[trigger] self.chains@[b]) by {
                        let c = self.chains@[b];
                        lemma_chain_bounds(s0.next@, s0.heads@[b], c);
                        lemma_chain_frame(s0.next@, self.next@, s0.heads@[b], c);
                    }
                }
            }
        }

        /// Puts slot `i` first in `key`'s bucket.
        fn add(&mut self, i: usize, key: u64)
            ensures
                old(self).wf(old(self).next@.len()) && i < old(self).next@.len() && old(self).unlisted(i) ==> {
                    &&& final(self).wf(old(self).next@.len())
                    &&& final(self).keys@ == old(self).keys@.update(i as int, key)
                    &&& final(self).chains@ == old(self).chains@.update(bucket_of(key), seq![i].add(old(self).chains@[bucket_of(key)]))
                },
        {
            let ghost s0 = *self;
            let ghost pre = s0.wf(s0.next@.len()) && i < s0.next@.len() && s0.unlisted(i);
            if self.heads.len() != BUCKETS {
                // Filled in place: [`Lru::reserve_slot`] reserved the
                // buckets, so this does not allocate.
                self.heads.clear();
                while self.heads.len() < BUCKETS
                    invariant
                        self.heads@.len() <= BUCKETS,
                        forall|j: int| 0 <= j < self.heads@.len() ==> #[trigger] self.heads@[j] == NIL,
                        self.next@ == s0.next@,
                        self.keys@ == s0.keys@,
                        self.chains == s0.chains,
                    decreases BUCKETS - self.heads@.len(),
                {
                    self.heads.push(NIL);
                }
                proof {
                    if pre {
                        assert forall|b: int| 0 <= b < BUCKETS implies is_chain(self.next@, self.heads@[b], #[trigger] self.chains@[b]) by {
                            reveal(is_chain);
                        }
                    }
                }
            }
            let ghost s1 = *self;
            let b = bucket(key);
            let head = self.heads[b];
            set(&mut self.next, i, head);
            if i < self.keys.len() {
                self.keys[i] = key;
            }
            self.heads[b] = i;
            proof {
                if pre {
                    let old_c = s1.chains@[b as int];
                    self.chains@ = s1.chains@.update(b as int, seq![i].add(old_c));
                    assert forall|bb: int| 0 <= bb < BUCKETS implies is_chain(self.next@, self.heads@[bb], #[trigger] self.chains@[bb]) by {
                        let c = s1.chains@[bb];
                        assert(!c.contains(i));
                        if bb == b {
                            lemma_chain_cons(s1.next@, self.next@, head, c, i);
                        } else {
                            lemma_chain_bounds(s1.next@, s1.heads@[bb], c);
                            assert forall|k: int| 0 <= k < c.len() implies self.next@[#[trigger] c[k] as int] == s1.next@[c[k] as int] by {
                                assert(c.contains(c[k]));
                            }
                            lemma_chain_frame(s1.next@, self.next@, s1.heads@[bb], c);
                        }
                    }
                    assert forall|bb: int, k: int| 0 <= bb < BUCKETS && 0 <= k < self.chains@[bb].len()
                        implies bucket_of(self.keys@[#[trigger] self.chains@[bb][k] as int]) == bb
                            && self.chains@[bb][k] < s0.next@.len() by {
                        let x = self.chains@[bb][k];
                        if bb == b && k > 0 {
                            assert(x == s1.chains@[b as int][k - 1]);
                            assert(s1.chains@[b as int].contains(x));
                        } else if bb != b {
                            assert(s1.chains@[bb].contains(x));
                        }
                    }
                }
            }
        }

        /// Takes slot `i` out of `key`'s bucket.
        fn remove(&mut self, i: usize, key: u64)
            ensures
                final(self).keys@ == old(self).keys@,
                old(self).wf(old(self).next@.len()) && i < old(self).next@.len() && key == old(self).keys@[i as int]
                    && old(self).indexed(i as int) ==> {
                    &&& final(self).wf(old(self).next@.len())
                    &&& final(self).keys@ == old(self).keys@
                    &&& final(self).unlisted(i)
                    &&& forall|b: int, x: usize| 0 <= b < BUCKETS && x != i ==>
                        (#[trigger] final(self).chains@[b].contains(x) <==> old(self).chains@[b].contains(x))
                },
        {
            let ghost s0 = *self;
            let ghost pre = s0.wf(s0.next@.len()) && i < s0.next@.len() && key == s0.keys@[i as int] && s0.indexed(i as int);
            let b = bucket(key);
            if self.heads.len() != BUCKETS {
                proof {
                    if pre {
                        assert(s0.chains@[b as int].len() == 0);
                        assert(s0.chains@[b as int].contains(i));
                    }
                }
                return;
            }
            let ghost c = self.chains@[b as int];
            let ghost q: int = if pre { choose|q: int| 0 <= q < c.len() && c[q] == i } else { 0 };
            proof {
                if pre {
                    lemma_chain_bounds(s0.next@, s0.heads@[b as int], c);
                    lemma_chain_len(s0.next@.len(), c);
                }
            }
            if self.heads[b] == i {
                self.heads[b] = at(&self.next, i);
                proof {
                    if pre {
                        assert(q == 0);
                        lemma_chain_at(s0.next@, s0.heads@[b as int], c, 0);
                        lemma_chain_tail(s0.next@, s0.heads@[b as int], c);
                        self.chains@ = s0.chains@.update(b as int, c.drop_first());
                        Self::lemma_removed(s0, *self, i, b as int, 0);
                    }
                }
                return;
            }
            let mut j = self.heads[b];
            let mut steps = 0;
            while j != NIL && steps < self.next.len()
                invariant
                    self.heads@.len() == BUCKETS,
                    *self == s0,
                    s0 == *old(self),
                    b < BUCKETS,
                    b as int == bucket_of(key),
                    c == s0.chains@[b as int],
                    pre == (s0.wf(s0.next@.len()) && i < s0.next@.len() && key == s0.keys@[i as int] && s0.indexed(i as int)),
                    pre ==> is_chain(s0.next@, s0.heads@[b as int], c) && 0 < q < c.len() && c[q] == i
                        && c.len() <= s0.next@.len() && steps < q && j == c[steps as int],
                decreases self.next@.len() - steps,
            {
                let n = at(&self.next, j);
                proof {
                    if pre {
                        lemma_chain_at(s0.next@, s0.heads@[b as int], c, steps as int);
                    }
                }
                if n == i {
                    let after = at(&self.next, i);
                    set(&mut self.next, j, after);
                    proof {
                        if pre {
                            lemma_chain_bounds(s0.next@, s0.heads@[b as int], c);
                            assert(c[steps as int + 1] == i);
                            assert(steps + 1 == q);
                            lemma_chain_at(s0.next@, s0.heads@[b as int], c, q);
                            lemma_chain_unlink(s0.next@, self.next@, s0.heads@[b as int], c, q);
                            self.chains@ = s0.chains@.update(b as int, c.remove(q));
                            Self::lemma_removed(s0, *self, i, b as int, q);
                        }
                    }
                    return;
                }
                j = n;
                steps += 1;
            }
            let _len = self.next.len();
            proof {
                if pre {
                    lemma_chain_at(s0.next@, s0.heads@[b as int], c, steps as int);
                    assert(j < _len);
                    assert(false);
                }
            }
        }

        /// After slot `i`, at position `q` of bucket `b`'s list, is taken out.
        proof fn lemma_removed(s0: Self, s1: Self, i: usize, b: int, q: int)
            requires
                s0.wf(s0.next@.len()),
                0 <= b < BUCKETS,
                s0.heads@.len() == BUCKETS,
                0 <= q < s0.chains@[b].len(),
                s0.chains@[b][q] == i,
                s1.chains@ == s0.chains@.update(b, s0.chains@[b].remove(q)),
                s1.keys@ == s0.keys@,
                s1.next@.len() == s0.next@.len(),
                s1.heads@.len() == BUCKETS,
                is_chain(s1.next@, s1.heads@[b], s1.chains@[b]),
                forall|bb: int| 0 <= bb < BUCKETS && bb != b ==> s1.heads@[bb] == s0.heads@[bb],
                q == 0 ==> s1.next@ == s0.next@,
                q > 0 ==> s1.next@ == s0.next@.update(s0.chains@[b][q - 1] as int, s0.next@[i as int]),
            ensures
                s1.wf(s0.next@.len()),
                s1.unlisted(i),
                forall|bb: int, x: usize| 0 <= bb < BUCKETS && x != i ==>
                    (#[trigger] s1.chains@[bb].contains(x) <==> s0.chains@[bb].contains(x)),
        {
            let c = s0.chains@[b];
            lemma_chain_bounds(s0.next@, s0.heads@[b], c);
            assert forall|bb: int| 0 <= bb < BUCKETS && bb != b implies is_chain(s1.next@, s1.heads@[bb], #[trigger] s1.chains@[bb]) by {
                let d = s0.chains@[bb];
                lemma_chain_bounds(s0.next@, s0.heads@[bb], d);
                if q > 0 {
                    let p = c[q - 1];
                    assert forall|k: int| 0 <= k < d.len() implies s1.next@[#[trigger] d[k] as int] == s0.next@[d[k] as int] by {
                        // `d[k]` is in bucket `bb`, `p` in bucket `b`.
                        assert(bucket_of(s0.keys@[d[k] as int]) == bb);
                        assert(bucket_of(s0.keys@[c[q - 1] as int]) == b);
                    }
                }
                lemma_chain_frame(s0.next@, s1.next@, s0.heads@[bb], d);
            }
            assert forall|bb: int| 0 <= bb < BUCKETS implies !(#[trigger] s1.chains@[bb]).contains(i) by {
                if bb == b {
                    let d = c.remove(q);
                    assert forall|k: int| 0 <= k < d.len() implies d[k] != i by {
                        let ck = if k < q { k } else { k + 1 };
                        assert(c[ck] != c[q]);
                    }
                } else {
                    if s0.chains@[bb].contains(i) {
                        let k = choose|k: int| 0 <= k < s0.chains@[bb].len() && s0.chains@[bb][k] == i;
                        assert(bucket_of(s0.keys@[i as int]) == bb);
                        assert(bucket_of(s0.keys@[c[q] as int]) == b);
                    }
                }
            }
            assert forall|bb: int, x: usize| 0 <= bb < BUCKETS && x != i implies
                (#[trigger] s1.chains@[bb].contains(x) <==> s0.chains@[bb].contains(x)) by {
                if bb == b {
                    let d = c.remove(q);
                    if c.contains(x) {
                        let k = choose|k: int| 0 <= k < c.len() && c[k] == x;
                        assert(k != q);
                        assert(d[if k < q { k } else { k - 1 }] == x);
                    }
                    if d.contains(x) {
                        let k = choose|k: int| 0 <= k < d.len() && d[k] == x;
                        assert(c[if k < q { k } else { k + 1 }] == x);
                    }
                }
            }
            assert forall|bb: int, k: int| 0 <= bb < BUCKETS && 0 <= k < s1.chains@[bb].len()
                implies bucket_of(s1.keys@[#[trigger] s1.chains@[bb][k] as int]) == bb && s1.chains@[bb][k] < s0.next@.len() by {
                if bb == b {
                    let ck = if k < q { k } else { k + 1 };
                    assert(s1.chains@[bb][k] == c[ck]);
                }
            }
        }
    }


    /// The inputs a cached compile is keyed by: none with a recursion guard.
    pub(super) fn cacheable(options: &cg_pcre2::CompileOptions) -> (r: bool)
        ensures
            r == options.recursion_guard is None,
    {
        options.recursion_guard.is_none()
    }

    /// The key of these inputs in a width's cache, or `None` when they are
    /// not cached ([`cacheable`]). Made once per compile, for [`probe`]
    /// and [`insert`].
    pub(super) fn key<U: Unit>(units: &[U], options: &cg_pcre2::CompileOptions) -> (r: Option<u64>)
        ensures
            r == if cacheable_spec(*options) { Some(key_of(units@, options.key())) } else { None::<u64> },
    {
        if cacheable(options) {
            Some(key_hash(units, options))
        } else {
            None
        }
    }

    /// The key of these inputs: what [`key_hash`] gives them, a function of
    /// the units and the options' key (`CompileKey`), which it hashes whole.
    pub(super) uninterp spec fn key_of<U: Unit>(units: Seq<U>, options: cg_pcre2::options::CompileKey) -> u64;

    /// [`cacheable`]'s answer.
    pub(super) open spec fn cacheable_spec(options: cg_pcre2::CompileOptions) -> bool {
        options.recursion_guard is None
    }

    /// A keyed hash of the units and every option, the tables by content.
    ///
    /// Trusted (verus/theorems/CK1.md, S-ce12): SipHash under the process's
    /// key (`CHECK_KEY`), as [`tail_hash`]; it only buckets. Its value is a
    /// function of the units and of exactly the fields of `CompileKey`
    /// (`key_of`).
    #[verifier::external_body]
    fn key_hash<U: Unit>(units: &[U], o: &cg_pcre2::CompileOptions) -> (r: u64)
        ensures
            r == key_of(units@, o.key()),
    {
        let mut h = cg_pcre2::lazy::get_or_init(&CHECK_KEY, RandomState::new).build_hasher();
        h.write_usize(units.len());
        // A unit's own bytes, gathered so the hasher takes them in a few
        // writes: one write per unit costs more than the hashing.
        let width = size_of::<U>();
        let mut buf = [0u8; 64];
        let mut n = 0;
        for &u in units {
            if n + width > buf.len() {
                h.write(&buf[..n]);
                n = 0;
            }
            buf[n..n + width].copy_from_slice(&u.ne_bytes()[..width]);
            n += width;
        }
        h.write(&buf[..n]);
        for n in [
            o.options,
            o.extra_options,
            o.newline,
            o.bsr,
            o.parens_nest_limit,
            o.max_varlookbehind,
            o.optimization_flags,
        ] {
            h.write_u32(n);
        }
        h.write_usize(o.max_pattern_length);
        h.write_usize(o.max_pattern_compiled_length);
        match &o.tables {
            Some(t) => t[..].hash(&mut h),
            None => h.write_u8(0),
        }
        h.finish()
    }

    /// Whether two patterns are the same units.
    #[inline(always)]
    fn same_units<U: Unit>(a: &[U], b: &[U]) -> (r: bool)
        ensures
            r == (a@ == b@),
    {
        if a.len() != b.len() {
            return false;
        }
        let mut i = 0;
        while i < a.len()
            invariant
                i <= a@.len(),
                a@.len() == b@.len(),
                forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
            decreases a@.len() - i,
        {
            if a[i].value() != b[i].value() {
                return false;
            }
            proof {
                U::lemma_value_injective(a@[i as int], b@[i as int]);
            }
            i += 1;
        }
        assert(a@ =~= b@);
        true
    }

    /// Whether an entry was compiled from these inputs (verus/theorems/CD1.md):
    /// its pattern's units are `units` (`Regex::pattern`) and its options
    /// have the same key as `options` (`CompileOptions::same_key`: every
    /// field, the tables by content). A guarded compile is never cached
    /// ([`cacheable`]), so neither side has a guard.
    #[inline(always)]
    fn same_inputs<U: Unit>(e: &Entry<U>, units: &[U], options: &cg_pcre2::CompileOptions) -> (r: bool)
        ensures
            r == (cg_pcre2::regex_pattern(*e.regex) == units@ && e.options.recursion_guard is None
                && options.recursion_guard is None && e.options.key() == options.key()),
    {
        same_units(e.regex.pattern(), units) && e.options.same_key(options)
    }

    /// The slots holding an entry.
    spec fn live<U: Unit>(s: Seq<Option<Entry<U>>>) -> nat
        decreases s.len(),
    {
        if s.len() == 0 {
            0
        } else {
            live(s.drop_last()) + if s.last() is Some { 1nat } else { 0nat }
        }
    }

    proof fn lemma_live_update<U: Unit>(s: Seq<Option<Entry<U>>>, i: int, v: Option<Entry<U>>)
        requires
            0 <= i < s.len(),
        ensures
            live(s.update(i, v)) as int == live(s) as int - (if s[i] is Some { 1int } else { 0int })
                + (if v is Some { 1int } else { 0int }),
        decreases s.len(),
    {
        if i == s.len() - 1 {
            assert(s.update(i, v).drop_last() =~= s.drop_last());
        } else {
            lemma_live_update(s.drop_last(), i, v);
            assert(s.update(i, v).drop_last() =~= s.drop_last().update(i, v));
        }
    }

    proof fn lemma_live_push<U: Unit>(s: Seq<Option<Entry<U>>>, v: Option<Entry<U>>)
        ensures
            live(s.push(v)) == live(s) + if v is Some { 1nat } else { 0nat },
    {
        assert(s.push(v).drop_last() =~= s);
    }

    proof fn lemma_live_pos<U: Unit>(s: Seq<Option<Entry<U>>>, i: int)
        requires
            0 <= i < s.len(),
            s[i] is Some,
        ensures
            live(s) >= 1,
        decreases s.len(),
    {
        if i < s.len() - 1 {
            lemma_live_pos(s.drop_last(), i);
        }
    }

    /// The units of a shared pattern.
    pub(super) open spec fn arc_pattern<U: Unit>(r: Arc<Regex<U>>) -> Seq<U> {
        cg_pcre2::regex_pattern(*r)
    }

    /// The key of entry `e`'s inputs.
    spec fn entry_key<U: Unit>(e: Entry<U>) -> u64 {
        key_of(cg_pcre2::regex_pattern(*e.regex), e.options.key())
    }

    /// Entries `a` and `b` were compiled from the same inputs.
    spec fn same_entry<U: Unit>(a: Entry<U>, b: Entry<U>) -> bool {
        cg_pcre2::regex_pattern(*a.regex) == cg_pcre2::regex_pattern(*b.regex) && a.options.key() == b.options.key()
    }

    impl<U: Unit> Lru<U> {
        /// Within its bounds: at most `max_entries` entries and `max_bytes`
        /// bytes.
        pub(super) closed spec fn within_bounds(self) -> bool {
            self.entries <= self.max_entries && self.bytes <= self.max_bytes
        }

        /// At most one entry for any inputs: CK1's "one entry per key".
        pub(super) closed spec fn one_per_key(self) -> bool {
            forall|i: int, j: int|
                #![trigger self.slots@[i], self.slots@[j]]
                0 <= i < self.slots@.len() && 0 <= j < self.slots@.len() && i != j
                    && self.slots@[i] is Some && self.slots@[j] is Some
                    ==> !same_entry(self.slots@[i]->Some_0, self.slots@[j]->Some_0)
        }

        /// The cache's structure: the index lists exactly the slots that hold
        /// an entry, each under its inputs' key, none guarded; the free slots
        /// are distinct and empty; and one entry per key ([`Lru::one_per_key`]).
        pub(super) closed spec fn inv(self) -> bool {
            &&& self.index.wf(self.slots@.len())
            &&& forall|i: int| 0 <= i < self.slots@.len() ==> (#[trigger] self.slots@[i] is Some <==> self.index.indexed(i))
            &&& forall|i: int| 0 <= i < self.slots@.len() && #[trigger] self.slots@[i] is Some ==> {
                &&& self.index.keys@[i] == entry_key(self.slots@[i]->Some_0)
                &&& self.slots@[i]->Some_0.options.recursion_guard is None
            }
            &&& self.free@.no_duplicates()
            &&& forall|k: int| 0 <= k < self.free@.len() ==> {
                &&& (#[trigger] self.free@[k]) < self.slots@.len()
                &&& self.slots@[self.free@[k] as int] is None
            }
            &&& self.entries == live(self.slots@)
            &&& self.one_per_key()
        }
    }

    impl<U: Unit> Lru<U> {
        /// The room an insert needs, made before it, so that recording an
        /// entry does not reallocate: the slot tables ([`Lru::reserve_slot`])
        /// and a vector for the patterns the insert can evict (each entry
        /// at most once, and a claimed one). `None` when an allocation
        /// fails: the caller then records nothing.
        pub(super) fn insert_room(&mut self) -> Option<Vec<Arc<Regex<U>>>> {
            if !self.reserve_slot() {
                return None;
            }
            let mut room = Vec::new();
            if cg_pcre2::budget::try_reserve_exact(&mut room, self.entries.saturating_add(1)).is_err() {
                return None;
            }
            Some(room)
        }

        /// Reserves room for one more slot in each per-slot table, and the
        /// buckets on first use, so that recording an entry does not
        /// reallocate. `false` when an allocation fails: the caller then
        /// records nothing.
        pub(super) fn reserve_slot(&mut self) -> bool {
            if self.index.heads.is_empty() && cg_pcre2::budget::try_reserve_exact(&mut self.index.heads, BUCKETS).is_err() {
                return false;
            }
            // An eviction gives its slot back to `free`, which then holds
            // at most every slot, the new one included.
            let free_room = self.slots.len().saturating_add(1).saturating_sub(self.free.len());
            if cg_pcre2::budget::try_reserve(&mut self.free, free_room).is_err() {
                return false;
            }
            cg_pcre2::budget::try_reserve(&mut self.slots, 1).is_ok() && cg_pcre2::budget::try_reserve(&mut self.costs, 1).is_ok()
                && cg_pcre2::budget::try_reserve(&mut self.order.newer, 1).is_ok() && cg_pcre2::budget::try_reserve(
                &mut self.order.older,
                1,
            ).is_ok() && cg_pcre2::budget::try_reserve(&mut self.index.next, 1).is_ok() && cg_pcre2::budget::try_reserve(
                &mut self.index.keys,
                1,
            ).is_ok()
        }

        pub(super) fn with_bounds(max_entries: usize, max_bytes: usize) -> (r: Self)
            ensures
                r.within_bounds(),
                r.inv(),
        {
            Lru {
                slots: Vec::new(),
                costs: Vec::new(),
                order: Order::new(),
                index: Index::new(),
                free: Vec::new(),
                entries: 0,
                bytes: 0,
                max_entries,
                max_bytes,
                seen: Vec::new(),
                seen_set: 0,
                full_turn: 0,
            }
        }

        /// Slot `j` holds an entry for these inputs under `key`.
        spec fn holds(self, j: int, key: u64, units: Seq<U>, options: cg_pcre2::CompileOptions) -> bool {
            &&& 0 <= j < self.slots@.len()
            &&& self.slots@[j] is Some
            &&& self.index.keys@[j] == key
            &&& cg_pcre2::regex_pattern(*self.slots@[j]->Some_0.regex) == units
            &&& self.slots@[j]->Some_0.options.key() == options.key()
        }

        /// The slot holding these inputs, or [`NIL`]: a slot in the key's
        /// bucket with the same key and the same inputs ([`same_inputs`]).
        /// In a cache that keeps its invariant, under the inputs' key, `NIL`
        /// means no slot holds them.
        #[allow(clippy::collapsible_if)] // Verus does not take `if let` chains.
        fn find(&self, key: u64, units: &[U], options: &cg_pcre2::CompileOptions) -> (r: usize)
            ensures
                r == NIL || r < self.slots@.len(),
                r != NIL ==> (self.slots@[r as int] matches Some(e) && cg_pcre2::regex_pattern(*e.regex) == units@
                    && e.options.key() == options.key()),
                self.inv() && key == key_of(units@, options.key()) && options.recursion_guard is None && r == NIL
                    ==> forall|j: int| !self.holds(j, key, units@, *options),
        {
            let ghost pre = self.inv() && key == key_of(units@, options.key()) && options.recursion_guard is None;
            if self.index.heads.len() != BUCKETS {
                proof {
                    if pre {
                        assert forall|j: int| !self.holds(j, key, units@, *options) by {
                            if self.holds(j, key, units@, *options) {
                                assert(self.index.indexed(j));
                                assert(self.index.chains@[bucket_of(self.index.keys@[j])].len() == 0);
                            }
                        }
                    }
                }
                return NIL;
            }
            let b = bucket(key);
            let ghost c = self.index.chains@[b as int];
            proof {
                if pre {
                    lemma_chain_bounds(self.index.next@, self.index.heads@[b as int], c);
                    lemma_chain_len(self.slots@.len(), c);
                }
            }
            let _n = self.slots.len();
            let mut j = self.index.heads[b];
            let mut steps = 0;
            while j != NIL && steps < self.slots.len()
                invariant
                    b < BUCKETS,
                    b as int == bucket_of(key),
                    c == self.index.chains@[b as int],
                    pre == (self.inv() && key == key_of(units@, options.key()) && options.recursion_guard is None),
                    _n == self.slots@.len(),
                    pre ==> {
                        &&& self.index.heads@.len() == BUCKETS
                        &&& is_chain(self.index.next@, self.index.heads@[b as int], c)
                        &&& c.len() <= self.slots@.len()
                        &&& steps <= c.len()
                        &&& j == if steps < c.len() { c[steps as int] } else { NIL }
                        &&& forall|k: int| 0 <= k < steps ==> !self.holds(#[trigger] c[k] as int, key, units@, *options)
                    },
                decreases self.slots@.len() - steps,
            {
                proof {
                    if pre && steps < c.len() {
                        lemma_chain_at(self.index.next@, self.index.heads@[b as int], c, steps as int);
                    }
                }
                if j < self.slots.len() && j < self.index.keys.len() && self.index.keys[j] == key {
                    if let Some(e) = &self.slots[j] {
                        if same_inputs(e, units, options) {
                            return j;
                        }
                    }
                }
                j = at(&self.index.next, j);
                steps += 1;
            }
            proof {
                if pre {
                    if steps < c.len() {
                        lemma_chain_at(self.index.next@, self.index.heads@[b as int], c, steps as int);
                    }
                    assert(steps == c.len());
                    assert forall|x: int| !self.holds(x, key, units@, *options) by {
                        if self.holds(x, key, units@, *options) {
                            assert(self.index.indexed(x));
                            let k = choose|k: int| 0 <= k < c.len() && c[k] == x as usize;
                            assert(!self.holds(c[k] as int, key, units@, *options));
                        }
                    }
                }
            }
            NIL
        }

        /// The entry for these inputs ([`Lru::find`], then [`Lru::claim`]):
        /// its pattern and tail, marked used, or the evicted pattern of an
        /// entry whose DFA build failed.
        pub(super) fn lookup_at(
            &mut self,
            key: u64,
            units: &[U],
            options: &cg_pcre2::CompileOptions,
        ) -> (r: (Option<Hit<U>>, Option<Arc<Regex<U>>>))
            ensures
                old(self).inv() ==> final(self).inv(),
        {
            if !cacheable(options) {
                return (None, None);
            }
            let i = self.find(key, units, options);
            if i == NIL {
                return (None, None);
            }
            self.claim(i)
        }

        /// Slot `i`'s entry, claimed for a compile with its inputs: its
        /// pattern and tail, now the most recently used. When its pattern
        /// keeps a failed DFA build (`Regex::dfa_failed`, an allocation
        /// failure in `pcre2_dfa_match`), the entry is evicted instead and
        /// its pattern returned, for the caller to drop outside the lock,
        /// so that the compile builds afresh, as PCRE2's does.
        fn claim(&mut self, i: usize) -> (r: (Option<Hit<U>>, Option<Arc<Regex<U>>>))
            ensures
                final(self).entries <= old(self).entries,
                final(self).bytes <= old(self).bytes,
                final(self).max_entries == old(self).max_entries,
                final(self).max_bytes == old(self).max_bytes,
                old(self).inv() ==> final(self).inv(),
                final(self).slots@.len() == old(self).slots@.len(),
                final(self).index.keys@ == old(self).index.keys@,
                forall|j: int| 0 <= j < old(self).slots@.len() && j != i ==> #[trigger] final(self).slots@[j] == old(self).slots@[j],
                old(self).inv() && r.0 is None && i < old(self).slots@.len() ==> final(self).slots@[i as int] is None,
        {
            if i >= self.slots.len() {
                return (None, None);
            }
            let hit = match &self.slots[i] {
                Some(e) => {
                    if e.regex.dfa_failed() {
                        None
                    } else {
                        Some((Arc::clone(&e.regex), Arc::clone(&e.parts)))
                    }
                },
                None => return (None, None),
            };
            match hit {
                Some(hit) => {
                    if self.order.newest != i {
                        self.order.unlink(i);
                        self.order.push_newest(i);
                    }
                    (Some(hit), None)
                },
                None => (None, self.evict(i)),
            }
        }

        /// Whether this key was seen before; it is now. A key is seen when
        /// its bit in the filter is set: keys that share a bit are seen
        /// from their first compile, and none is unseen until the filter
        /// clears, when a quarter of its bits are set. Every cached key was
        /// seen, until a clear: such a key then misses once more.
        fn seen_before(&mut self, key: u64) -> bool
            ensures
                final(self).slots == old(self).slots,
                final(self).index == old(self).index,
                final(self).free == old(self).free,
                final(self).entries == old(self).entries,
        {
            if self.seen.len() != SEEN_WORDS {
                // Unseen when the filter cannot be made: the compile then
                // goes uncached.
                if cg_pcre2::budget::resize_with(&mut self.seen, SEEN_WORDS, 0).is_err() {
                    return false;
                }
            }
            #[allow(clippy::cast_possible_truncation)] // below SEEN_BITS
            let bit = (key % (SEEN_BITS as u64)) as usize;
            let word = bit / 64;
            let mask = 1u64 << ((bit % 64) as u64);
            if self.seen[word] & mask != 0 {
                return true;
            }
            if self.seen_set >= SEEN_BITS / 4 {
                let mut k = 0;
                while k < SEEN_WORDS
                    invariant
                        self.seen@.len() == SEEN_WORDS,
                        self.slots == old(self).slots,
                        self.index == old(self).index,
                        self.free == old(self).free,
                        self.entries == old(self).entries,
                    decreases SEEN_WORDS - k,
                {
                    self.seen[k] = 0;
                    k += 1;
                }
                self.seen_set = 0;
            }
            let w = self.seen[word] | mask;
            self.seen[word] = w;
            self.seen_set += 1;
            false
        }

        /// Whether a seen compile is recorded now: always while there is
        /// room, and one in [`FULL_ADMIT_EVERY`] while full.
        fn room(&mut self) -> (r: bool)
            ensures
                final(self).entries == old(self).entries,
                final(self).bytes == old(self).bytes,
                final(self).max_entries == old(self).max_entries,
                final(self).max_bytes == old(self).max_bytes,
                final(self).slots == old(self).slots,
                final(self).index == old(self).index,
                final(self).free == old(self).free,
        {
            if self.entries < self.max_entries {
                return true;
            }
            self.full_turn = self.full_turn.wrapping_add(1);
            self.full_turn.is_multiple_of(FULL_ADMIT_EVERY)
        }

        /// Evicts the least recently used entry, returning its pattern;
        /// `None` only when there is none.
        fn evict_oldest(&mut self) -> (r: Option<Arc<Regex<U>>>)
            ensures
                r is Some ==> final(self).entries < old(self).entries,
                r is None ==> final(self).entries == old(self).entries,
                final(self).bytes <= old(self).bytes,
                final(self).max_entries == old(self).max_entries,
                final(self).max_bytes == old(self).max_bytes,
                old(self).inv() ==> final(self).inv(),
                final(self).slots@.len() == old(self).slots@.len(),
                final(self).index.keys@ == old(self).index.keys@,
                forall|j: int| 0 <= j < old(self).slots@.len() ==>
                    (#[trigger] final(self).slots@[j] == old(self).slots@[j] || final(self).slots@[j] is None),
        {
            let i = self.order.oldest;
            self.evict(i)
        }

        /// Evicts slot `i`'s entry, returning its pattern; `None` when the
        /// slot holds none.
        fn evict(&mut self, i: usize) -> (r: Option<Arc<Regex<U>>>)
            ensures
                r is Some ==> final(self).entries < old(self).entries,
                r is None ==> final(self).entries == old(self).entries,
                final(self).bytes <= old(self).bytes,
                final(self).max_entries == old(self).max_entries,
                final(self).max_bytes == old(self).max_bytes,
                old(self).inv() ==> final(self).inv(),
                final(self).slots@.len() == old(self).slots@.len(),
                final(self).index.keys@ == old(self).index.keys@,
                forall|j: int| 0 <= j < old(self).slots@.len() && j != i ==> #[trigger] final(self).slots@[j] == old(self).slots@[j],
                i < old(self).slots@.len() ==> (final(self).slots@[i as int] is None || final(self).slots@[i as int] == old(self).slots@[i as int]),
                old(self).inv() && i < old(self).slots@.len() ==> final(self).slots@[i as int] is None,
        {
            let ghost s0 = *self;
            let _len = self.slots.len();
            if i == NIL || i >= self.slots.len() || self.entries == 0 {
                proof {
                    if s0.inv() && i < s0.slots@.len() && s0.slots@[i as int] is Some {
                        lemma_live_pos(s0.slots@, i as int);
                    }
                }
                return None;
            }
            let mut taken = None;
            core::mem::swap(&mut self.slots[i], &mut taken);
            let e = match taken {
                Some(e) => e,
                None => {
                    proof {
                        assert(self.slots@ =~= s0.slots@);
                    }
                    return None;
                },
            };
            self.order.unlink(i);
            let key = if i < self.index.keys.len() {
                self.index.keys[i]
            } else {
                0
            };
            self.index.remove(i, key);
            self.free.push(i);
            self.entries -= 1;
            self.bytes = self.bytes.saturating_sub(at(&self.costs, i));
            proof {
                if s0.inv() {
                    assert(self.slots@ == s0.slots@.update(i as int, None));
                    lemma_live_update(s0.slots@, i as int, None);
                    assert(!s0.free@.contains(i)) by {
                        if s0.free@.contains(i) {
                            let k = choose|k: int| 0 <= k < s0.free@.len() && s0.free@[k] == i;
                        }
                    }
                    assert(self.free@ == s0.free@.push(i));
                    assert forall|j: int| 0 <= j < self.slots@.len() implies (#[trigger] self.slots@[j] is Some <==> self.index.indexed(j)) by {
                        if j != i as int {
                            assert(s0.slots@[j] is Some <==> s0.index.indexed(j));
                            assert(self.index.chains@[bucket_of(self.index.keys@[j])].contains(j as usize)
                                <==> s0.index.chains@[bucket_of(s0.index.keys@[j])].contains(j as usize));
                        } else {
                            assert(!self.index.chains@[bucket_of(self.index.keys@[j])].contains(i));
                        }
                    }
                    assert(self.free@.no_duplicates()) by {
                        assert forall|x: int, y: int| 0 <= x < self.free@.len() && 0 <= y < self.free@.len() && x != y
                            implies self.free@[x] != self.free@[y] by {
                            if x < s0.free@.len() as int && y < s0.free@.len() as int {
                                assert(s0.free@[x] != s0.free@[y]);
                            } else if x < s0.free@.len() as int {
                                assert(s0.free@.contains(s0.free@[x]));
                            } else if y < s0.free@.len() as int {
                                assert(s0.free@.contains(s0.free@[y]));
                            }
                        }
                    }
                    assert forall|k: int| 0 <= k < self.free@.len() implies {
                        &&& (#[trigger] self.free@[k]) < self.slots@.len()
                        &&& self.slots@[self.free@[k] as int] is None
                    } by {
                        if k < s0.free@.len() as int {
                            assert(s0.slots@[s0.free@[k] as int] is None);
                        }
                    }
                    assert(self.one_per_key()) by {
                        assert forall|a: int, b: int|
                            #![trigger self.slots@[a], self.slots@[b]]
                            0 <= a < self.slots@.len() && 0 <= b < self.slots@.len() && a != b
                                && self.slots@[a] is Some && self.slots@[b] is Some
                                implies !same_entry(self.slots@[a]->Some_0, self.slots@[b]->Some_0) by {
                            assert(s0.slots@[a] == self.slots@[a] && s0.slots@[b] == self.slots@[b]);
                        }
                    }
                }
            }
            Some(e.regex)
        }

        /// [`Lru::insert_with`] when the cache has room ([`Lru::room`]).
        pub(super) fn insert_if_room(
            &mut self,
            key: u64,
            options: &cg_pcre2::CompileOptions,
            regex: &Arc<Regex<U>>,
            parts: &Parts,
            evicted: Vec<Arc<Regex<U>>>,
        ) -> (r: (Vec<Arc<Regex<U>>>, Option<Hit<U>>))
            ensures
                old(self).within_bounds() ==> final(self).within_bounds(),
                old(self).inv() && key == key_of(arc_pattern(*regex), options.key()) ==> final(self).inv(),
        {
            self.insert_with(key, options, regex, parts, true, evicted)
        }

        /// Records a compile's options and results under `key`, unless the
        /// cache already holds an entry for the same inputs (a compile that
        /// raced this one): that entry is claimed ([`Lru::claim`]) and
        /// returned, for the caller to share in place of its own, so the
        /// inputs keep one entry. Otherwise, when `gated`, only if the cache
        /// has room ([`Lru::room`]); the least recently used entries are
        /// evicted first to stay within the bounds, and the entry costs its
        /// tail and its compiled program. Returns the evicted patterns, for
        /// the caller to drop outside the lock, pushed onto `evicted`, which
        /// the caller reserves for them. Nothing is recorded for a
        /// guarded compile or one bigger than the byte bound on its own. A
        /// cache within its bounds stays within them, and the eviction
        /// ends. Under the inputs' key, a cache that keeps its invariant
        /// keeps it: in particular one entry per key.
        fn insert_with(
            &mut self,
            key: u64,
            options: &cg_pcre2::CompileOptions,
            regex: &Arc<Regex<U>>,
            parts: &Parts,
            gated: bool,
            evicted: Vec<Arc<Regex<U>>>,
        ) -> (r: (Vec<Arc<Regex<U>>>, Option<Hit<U>>))
            ensures
                old(self).within_bounds() ==> final(self).within_bounds(),
                old(self).inv() && key == key_of(arc_pattern(*regex), options.key()) ==> final(self).inv(),
        {
            let ghost pre = old(self).inv() && key == key_of(arc_pattern(*regex), options.key());
            let ghost units = arc_pattern(*regex);
            let mut evicted = evicted;
            if !cacheable(options) {
                return (evicted, None);
            }
            let held = self.find(key, regex.pattern(), options);
            proof {
                if pre && held == NIL {
                    assert(forall|j: int| !self.holds(j, key, units, *options));
                }
            }
            if held != NIL {
                let ghost s1 = *self;
                let (hit, failed) = self.claim(held);
                if let Some(r) = failed {
                    evicted.push(r);
                }
                if hit.is_some() {
                    return (evicted, hit);
                }
                proof {
                    if pre {
                        // The one entry for these inputs was at `held`, and is gone.
                        assert forall|j: int| !self.holds(j, key, units, *options) by {
                            if self.holds(j, key, units, *options) {
                                if j != held as int {
                                    assert(s1.slots@[j] == self.slots@[j]);
                                    assert(s1.slots@[held as int] is Some);
                                    assert(same_entry(s1.slots@[held as int]->Some_0, s1.slots@[j]->Some_0));
                                }
                            }
                        }
                    }
                }
            }
            let ghost s4 = *self;
            proof {
                if pre {
                    assert(s4.inv());
                    assert(forall|j: int| !s4.holds(j, key, units, *options));
                }
            }
            if gated && !self.room() {
                return (evicted, None);
            }
            proof {
                if pre {
                    assert(self.inv());
                    assert forall|j: int| !self.holds(j, key, units, *options) by {
                        assert(!s4.holds(j, key, units, *options));
                    }
                }
            }
            let size = parts.0.len().saturating_add(regex.info_current().size);
            if size > self.max_bytes || self.max_entries == 0 {
                return (evicted, None);
            }
            while self.entries >= self.max_entries || self.bytes.saturating_add(size) > self.max_bytes
                invariant
                    size <= self.max_bytes,
                    old(self).within_bounds() ==> self.within_bounds(),
                    pre == (old(self).inv() && key == key_of(arc_pattern(*regex), options.key())),
                    units == arc_pattern(*regex),
                    options.recursion_guard is None,
                    pre ==> self.inv() && forall|j: int| !self.holds(j, key, units, *options),
                decreases self.entries,
            {
                let ghost s2 = *self;
                match self.evict_oldest() {
                    Some(r) => evicted.push(r),
                    None => return (evicted, None),
                }
                proof {
                    if pre {
                        assert forall|j: int| !self.holds(j, key, units, *options) by {
                            if self.holds(j, key, units, *options) {
                                assert(self.slots@[j] == s2.slots@[j]);
                                assert(s2.holds(j, key, units, *options));
                            }
                        }
                    }
                }
            }
            let entry = Some(Entry { options: options.unguarded_copy(), regex: Arc::clone(regex), parts: Arc::clone(parts) });
            let ghost e = entry->Some_0;
            let ghost s3 = *self;
            let ghost n = s3.slots@.len();
            let i = match self.free.pop() {
                Some(i) => {
                    if i >= self.slots.len() {
                        proof {
                            if pre {
                                assert(s3.free@[s3.free@.len() - 1] == i);
                            }
                        }
                        return (evicted, None);
                    }
                    self.slots[i] = entry;
                    proof {
                        if pre {
                            assert(s3.free@[s3.free@.len() - 1] == i);
                            assert(s3.slots@[i as int] is None);
                            assert(self.slots@ == s3.slots@.update(i as int, Some(e)));
                            lemma_live_update(s3.slots@, i as int, Some(e));
                            assert(self.free@ =~= s3.free@.drop_last());
                        }
                    }
                    i
                },
                None => {
                    self.slots.push(entry);
                    self.costs.push(0);
                    self.order.grow();
                    self.index.grow();
                    proof {
                        if pre {
                            lemma_live_push(s3.slots@, Some(e));
                        }
                    }
                    self.slots.len() - 1
                },
            };
            let ghost s5 = *self;
            proof {
                if pre {
                    // `i` is on no list: it was empty (or new).
                    assert forall|b: int| 0 <= b < BUCKETS implies !(#[trigger] s5.index.chains@[b]).contains(i) by {
                        if s5.index.chains@[b].contains(i) {
                            let k = choose|k: int| 0 <= k < s5.index.chains@[b].len() && s5.index.chains@[b][k] == i;
                            if (i as int) < n {
                                assert(s3.index.chains@[b][k] == i);
                                assert(bucket_of(s3.index.keys@[i as int]) == b);
                                assert(s3.index.indexed(i as int));
                            } else {
                                assert(s3.index.chains@[b][k] < n);
                            }
                        }
                    }
                }
            }
            set(&mut self.costs, i, size);
            self.order.push_newest(i);
            self.index.add(i, key);
            self.entries += 1;
            self.bytes = self.bytes.saturating_add(size);
            let _m = self.slots.len();
            proof {
                if pre {
                    Self::lemma_inserted(s3, s5, *self, i as int, key, units, *options, e);
                }
            }
            (evicted, None)
        }

        /// The cache after the entry `e` for these inputs went into slot `i`.
        proof fn lemma_inserted(s3: Self, s5: Self, s6: Self, i: int, key: u64, units: Seq<U>, options: cg_pcre2::CompileOptions, e: Entry<U>)
            requires
                s3.inv(),
                forall|j: int| !s3.holds(j, key, units, options),
                key == key_of(units, options.key()),
                options.recursion_guard is None,
                cg_pcre2::regex_pattern(*e.regex) == units,
                e.options.key() == options.key(),
                e.options.recursion_guard is None,
                0 <= i < s5.slots@.len(),
                s5.slots@[i] == Some(e),
                s5.slots@.len() <= usize::MAX,
                s5.index.wf(s5.slots@.len()),
                s5.index.unlisted(i as usize),
                (i < s3.slots@.len() && s5.slots@ == s3.slots@.update(i, Some(e)) && s5.index == s3.index
                    && s3.slots@[i] is None && s5.free@ == s3.free@.drop_last()
                    && s3.free@.len() > 0 && s3.free@[s3.free@.len() - 1] == i as usize)
                || (i == s3.slots@.len() && s5.slots@ == s3.slots@.push(Some(e)) && s5.index.chains@ == s3.index.chains@
                    && s5.free@ == s3.free@ && s3.free@.len() == 0
                    && forall|j: int| 0 <= j < s3.slots@.len() ==> s5.index.keys@[j] == s3.index.keys@[j]),
                s5.entries == live(s3.slots@),
                live(s5.slots@) == live(s3.slots@) + 1,
                s6.slots == s5.slots,
                s6.free == s5.free,
                s6.entries == s5.entries + 1,
                s6.index.wf(s5.slots@.len()),
                s6.index.keys@ == s5.index.keys@.update(i, key),
                s6.index.chains@ == s5.index.chains@.update(bucket_of(key), seq![i as usize].add(s5.index.chains@[bucket_of(key)])),
            ensures
                s6.inv(),
        {
            let m = s3.slots@.len();
            // Every other slot is as it was, with its key.
            assert forall|j: int| 0 <= j < s6.slots@.len() && j != i implies
                #[trigger] s6.slots@[j] == s3.slots@[j] && s6.index.keys@[j] == s3.index.keys@[j] && j < m by {}
            assert forall|j: int| 0 <= j < s6.slots@.len() implies (#[trigger] s6.slots@[j] is Some <==> s6.index.indexed(j)) by {
                if j == i {
                    assert(s6.index.chains@[bucket_of(key)][0] == i as usize);
                } else {
                    let bj = bucket_of(s3.index.keys@[j]);
                    assert(s6.index.chains@[bj].contains(j as usize) <==> s3.index.chains@[bj].contains(j as usize)) by {
                        if bj == bucket_of(key) {
                            let c = s5.index.chains@[bj];
                            let d = seq![i as usize].add(c);
                            if d.contains(j as usize) {
                                let k = choose|k: int| 0 <= k < d.len() && d[k] == j as usize;
                                assert(d[0] == i as usize);
                                assert(k > 0);
                                assert(c[k - 1] == j as usize);
                            }
                            if c.contains(j as usize) {
                                let k = choose|k: int| 0 <= k < c.len() && c[k] == j as usize;
                                assert(d[k + 1] == j as usize);
                            }
                        }
                    }
                }
            }
            assert forall|j: int| 0 <= j < s6.slots@.len() && #[trigger] s6.slots@[j] is Some implies {
                &&& s6.index.keys@[j] == entry_key(s6.slots@[j]->Some_0)
                &&& s6.slots@[j]->Some_0.options.recursion_guard is None
            } by {}
            assert(s6.free@.no_duplicates()) by {
                assert forall|x: int, y: int| 0 <= x < s6.free@.len() && 0 <= y < s6.free@.len() && x != y implies s6.free@[x] != s6.free@[y] by {
                    assert(s3.free@[x] != s3.free@[y]);
                }
            }
            assert forall|k: int| 0 <= k < s6.free@.len() implies {
                &&& (#[trigger] s6.free@[k]) < s6.slots@.len()
                &&& s6.slots@[s6.free@[k] as int] is None
            } by {
                assert(s3.free@[k] != s3.free@[s3.free@.len() - 1]);
                assert(s3.slots@[s3.free@[k] as int] is None);
            }
            assert(s6.one_per_key()) by {
                assert forall|a: int, b: int|
                    #![trigger s6.slots@[a], s6.slots@[b]]
                    0 <= a < s6.slots@.len() && 0 <= b < s6.slots@.len() && a != b
                        && s6.slots@[a] is Some && s6.slots@[b] is Some
                        implies !same_entry(s6.slots@[a]->Some_0, s6.slots@[b]->Some_0) by {
                    if a == i {
                        assert(!s3.holds(b, key, units, options));
                    } else if b == i {
                        assert(!s3.holds(a, key, units, options));
                    } else {
                        assert(s3.slots@[a] == s6.slots@[a] && s3.slots@[b] == s6.slots@[b]);
                    }
                }
            }
        }

        /// Notes the key as seen, and looks it up when it was seen before
        /// ([`Lru::lookup_at`]), with the pattern of an entry it evicted.
        pub(super) fn probe_at(
            &mut self,
            key: u64,
            units: &[U],
            options: &cg_pcre2::CompileOptions,
        ) -> (r: (Probe<U>, Option<Arc<Regex<U>>>))
            ensures
                old(self).inv() ==> final(self).inv(),
        {
            if !self.seen_before(key) {
                return (Probe::Unseen, None);
            }
            match self.lookup_at(key, units, options) {
                (Some((regex, parts)), _) => (Probe::Hit(regex, parts), None),
                (None, evicted) => (Probe::Seen, evicted),
            }
        }
    }

    /// What this width's cache has for a compile's key ([`probe`]).
    #[verifier::reject_recursive_types(U)]
    pub(super) enum Probe<U: Unit> {
        /// The cached pattern and tail.
        Hit(Arc<Regex<U>>, Parts),
        /// Seen before but not cached: worth recording ([`insert`]).
        Seen,
        /// Not seen before: noted, and compiled as without a cache.
        Unseen,
    }

    /// [`Lru::probe_at`] in this width's cache, under its lock; an evicted
    /// pattern is dropped after it is released.
    ///
    /// Trusted (verus/theorems/CK1.md, S-ce12): the cache is a `Mutex`,
    /// which Verus does not model; it states nothing.
    #[verifier::external_body]
    #[inline(always)]
    pub(super) fn probe<U: Unit>(key: u64, units: &[U], options: &cg_pcre2::CompileOptions) -> Probe<U> {
        let (probe, evicted) = lock::<U>().probe_at(key, units, options);
        if evicted.is_some() {
            // The fronts' generation moves (`Front`).
            GENS[(U::TAG >> 4) as usize].0.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        }
        drop(evicted);
        probe
    }

    /// [`Lru::insert_if_room`] in this width's cache, under its lock; the
    /// evicted patterns are dropped after it is released. Returns the
    /// entry the cache already held for the same inputs, if any, for the
    /// caller to share in place of its own.
    ///
    /// Trusted (verus/theorems/CK1.md, S-ce12), as [`probe`].
    #[verifier::external_body]
    #[inline(always)]
    pub(super) fn insert<U: Unit>(
        key: u64,
        options: &cg_pcre2::CompileOptions,
        regex: &Arc<Regex<U>>,
        parts: &Parts,
    ) -> Option<Hit<U>>
        requires
            key == key_of(arc_pattern(*regex), options.key()),
    {
        let mut lru = lock::<U>();
        let room = lru.insert_room()?;
        let (evicted, held) = lru.insert_if_room(key, options, regex, parts, room);
        drop(lru);
        if !evicted.is_empty() {
            // The fronts' generation moves (`Front`).
            GENS[(U::TAG >> 4) as usize].0.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        }
        drop(evicted);
        held
    }

    /// The most entries a thread's [`Front`] holds, per width: as many as
    /// the cache.
    pub(super) const FRONT_SLOTS: usize = MAX_ENTRIES;
    /// One front hit in this many goes on to the cache instead
    /// ([`front_create_in`]), so that the cache's hit marks its entry the
    /// most recently used: the patterns a front answers most stay the
    /// cache's newest, as they would without fronts.
    pub(super) const FRONT_REFRESH: u32 = 16;

    /// A thread's front of one width's cache (#1334): the cache's own
    /// entries that this thread's compiles found, looked up before the
    /// cache and without its lock. httpd compiles an `.htaccess` file's
    /// rules on every request from every thread, and the cache's one
    /// lock then has threads waiting on it. A front holds its entries
    /// only while the cache's generation ([`GENS`]) is the one they
    /// were found at: any eviction moves it, and the next look empties
    /// the front, so a front keeps alive only patterns the cache held
    /// when they were found.
    #[verifier::reject_recursive_types(U)]
    pub(crate) struct Front<U: Unit> {
        keys: Vec<u64>,
        entries: Vec<Entry<U>>,
        /// The cache's generation when the entries were found.
        era: u64,
        /// The slot that answered last: a caller that compiles the same
        /// patterns in the same order finds the next one in the slot after.
        last: usize,
        /// The slot the next entry replaces once the front is full.
        next: usize,
        /// Hits since the last one sent on to the cache ([`FRONT_REFRESH`]).
        hits: u32,
    }

    /// A thread's fronts, one per width ([`Unit::front_of`]).
    #[allow(missing_debug_implementations)] // A `Front` holds `Entry`s, which have no `Debug`.
    pub(crate) struct Fronts {
        pub(crate) f8: Front<u8>,
        pub(crate) f16: Front<u16>,
        pub(crate) f32: Front<u32>,
    }

    /// Empty fronts, made on a thread's first front entry.
    pub(super) fn new_fronts() -> Box<Fronts> {
        Box::new(Fronts { f8: Front::new(), f16: Front::new(), f32: Front::new() })
    }

    /// What a front hit answers: an entry compiled from these units and
    /// options, as [`Lru::find`]'s (CD1.md).
    pub(super) open spec fn front_answers<U: Unit>(
        regex: Arc<Regex<U>>,
        entry_options: cg_pcre2::CompileOptions,
        units: Seq<U>,
        options: cg_pcre2::CompileOptions,
    ) -> bool {
        cg_pcre2::regex_pattern(*regex) == units && entry_options.recursion_guard is None
            && options.recursion_guard is None && entry_options.key() == options.key()
    }

    impl<U: Unit> Front<U> {
        pub(super) fn new() -> Self {
            Front { keys: Vec::new(), entries: Vec::new(), era: 0, last: 0, next: 0, hits: 0 }
        }

        /// Whether slot `i` holds an entry for these inputs whose pattern
        /// keeps no failed DFA build (as [`Lru::claim`] hands out).
        #[inline(always)]
        fn answers(&self, i: usize, key: u64, units: &[U], options: &cg_pcre2::CompileOptions) -> (r: bool)
            requires
                i < self.keys@.len(),
                i < self.entries@.len(),
            ensures
                r ==> front_answers(self.entries@[i as int].regex, self.entries@[i as int].options, units@, *options),
        {
            self.keys[i] == key && same_inputs(&self.entries[i], units, options) && !self.entries[i].regex.dfa_failed()
        }

        /// The slot answering these inputs, tried first in the slot after
        /// the last one that answered; it becomes the last one.
        fn find(&mut self, key: u64, units: &[U], options: &cg_pcre2::CompileOptions) -> (r: Option<usize>)
            ensures
                final(self).entries@ == old(self).entries@,
                r matches Some(i) ==> i < final(self).entries@.len() && front_answers(
                    final(self).entries@[i as int].regex,
                    final(self).entries@[i as int].options,
                    units@,
                    *options,
                ),
        {
            let n = if self.keys.len() < self.entries.len() {
                self.keys.len()
            } else {
                self.entries.len()
            };
            let first = if self.last < n && self.last + 1 < n {
                self.last + 1
            } else {
                0
            };
            if first < n && self.answers(first, key, units, options) {
                self.last = first;
                return Some(first);
            }
            let mut i = 0;
            while i < n
                invariant
                    i <= n,
                    n <= self.keys@.len(),
                    n <= self.entries@.len(),
                    self.entries@ == old(self).entries@,
                decreases n - i,
            {
                if self.answers(i, key, units, options) {
                    self.last = i;
                    return Some(i);
                }
                i += 1;
            }
            None
        }

        /// Empties the front, now of generation `era`.
        fn flush(&mut self, era: u64) {
            self.keys.clear();
            self.entries.clear();
            self.era = era;
            self.last = 0;
            self.next = 0;
        }

        /// Records the cache's entry for `key` (its units, options,
        /// pattern and tail), found at generation `era`: in a free slot,
        /// else in place of the oldest recorded. Nothing when the front
        /// already answers these inputs (a hit [`FRONT_REFRESH`] sent on),
        /// or when the room for a slot cannot be allocated.
        pub(super) fn put(
            &mut self,
            key: u64,
            units: &[U],
            options: &cg_pcre2::CompileOptions,
            regex: &Arc<Regex<U>>,
            parts: &Parts,
            era: u64,
        ) {
            if self.era != era {
                self.flush(era);
            }
            if self.find(key, units, options).is_some() {
                return;
            }
            let entry = Entry { options: options.unguarded_copy(), regex: Arc::clone(regex), parts: Arc::clone(parts) };
            let n = self.entries.len();
            if n < FRONT_SLOTS && self.keys.len() == n {
                if object::vec_try_reserve(&mut self.entries, FRONT_SLOTS - n).is_err()
                    || object::vec_try_reserve(&mut self.keys, FRONT_SLOTS - n).is_err() {
                    return;
                }
                object::vec_push(&mut self.entries, entry);
                object::vec_push(&mut self.keys, key);
                return;
            }
            if n == 0 || self.keys.len() != n {
                return;
            }
            let i = if self.next < n {
                self.next
            } else {
                0
            };
            self.entries[i] = entry;
            self.keys[i] = key;
            self.next = i + 1;
        }
    }

    /// A code object around the entry `front` holds for these inputs, if
    /// any (`None` for the cache), as [`super::compile_cached`]'s hit
    /// makes it ([`create_shared`]). A front of an older generation than
    /// `era` is emptied first, and answers nothing; one hit in
    /// [`FRONT_REFRESH`] answers nothing too, for the cache to refresh.
    pub(crate) fn front_create_in<U: Unit>(
        front: &mut Front<U>,
        key: u64,
        units: &[U],
        options: &cg_pcre2::CompileOptions,
        memctl: Memctl,
        era: u64,
    ) -> (r: Option<Result<*mut Code<U>, CompileError>>)
        ensures
            r matches Some(Err(e)) ==> e.offset == 0,
    {
        if front.era != era {
            front.flush(era);
            return None;
        }
        match front.find(key, units, options) {
            Some(i) => {
                if front.hits >= FRONT_REFRESH - 1 {
                    front.hits = 0;
                    return None;
                }
                front.hits += 1;
                let e = &front.entries[i];
                Some(create_shared(Arc::clone(&e.regex), &e.parts, memctl))
            },
            None => None,
        }
    }

    /// Records a cache hit in this thread's front of `U`'s width, its
    /// fronts made on first use.
    #[allow(clippy::single_match)] // Verus takes `match`, not `if let`.
    pub(crate) fn front_put_in<U: Unit>(
        fronts: &mut Option<Box<Fronts>>,
        key: u64,
        units: &[U],
        options: &cg_pcre2::CompileOptions,
        regex: &Arc<Regex<U>>,
        parts: &Parts,
        era: u64,
    ) {
        if fronts.is_none() {
            *fronts = Some(new_fronts());
        }
        match fronts {
            Some(f) => U::front_of(f).put(key, units, options, regex, parts, era),
            None => {},
        }
    }

    /// A visit to this thread's fronts (`local::front_visit`): with `put`,
    /// records a cache hit ([`front_put_in`]) and answers `None`; without,
    /// the code object the front of `U`'s width answers ([`front_create_in`]).
    #[allow(clippy::too_many_arguments)] // The visit's inputs and its two modes, as `local::front_visit` passes them.
    pub(crate) fn front_visit_in<U: Unit>(
        fronts: &mut Option<Box<Fronts>>,
        key: u64,
        units: &[U],
        options: &cg_pcre2::CompileOptions,
        memctl: Memctl,
        era: u64,
        put: Option<(&Arc<Regex<U>>, &Parts)>,
    ) -> (r: Option<Result<*mut Code<U>, CompileError>>)
        ensures
            r matches Some(Err(e)) ==> e.offset == 0,
    {
        match put {
            Some((regex, parts)) => {
                front_put_in(fronts, key, units, options, regex, parts, era);
                None
            },
            None => match fronts {
                Some(f) => front_create_in(U::front_of(f), key, units, options, memctl, era),
                None => None,
            },
        }
    }

    impl<U: Unit> Default for Lru<U> {
        fn default() -> Self {
            Lru::with_bounds(MAX_ENTRIES, MAX_BYTES)
        }
    }

    } // verus!

    impl<U: Unit> core::fmt::Debug for Lru<U> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("Lru")
                .field("entries", &self.entries)
                .field("bytes", &self.bytes)
                .finish()
        }
    }

    verus! {

    /// This width's cache, under its lock.
    pub(super) fn lock<U: Unit>() -> MutexGuard<'static, Lru<U>> {
        mutex_lock(&U::code_tables().compiled)
    }

    } // verus!

    /// Each width's cache generation, by `Unit::TAG >> 4`, each on a line
    /// of its own: it moves whenever the cache evicts an entry, which
    /// empties every thread's front ([`Front`]).
    pub(super) static GENS: [Line<AtomicU64>; 3] = [
        Line(AtomicU64::new(0)),
        Line(AtomicU64::new(0)),
        Line(AtomicU64::new(0)),
    ];

    #[cfg(test)]
    impl<U: Unit> Lru<U> {
        /// Records a compile's options and results under `key`
        /// ([`Lru::insert_with`]), whether or not the cache is full.
        pub(super) fn insert_at(
            &mut self,
            key: u64,
            options: &cg_pcre2::CompileOptions,
            regex: &Arc<Regex<U>>,
            parts: &Parts,
        ) -> (Vec<Arc<Regex<U>>>, Option<Hit<U>>) {
            self.insert_with(key, options, regex, parts, false, Vec::new())
        }

        /// [`Lru::insert_at`] with the slot tables and `evicted` reserved,
        /// as `compiled::insert` reserves them.
        #[allow(clippy::unwrap_used)]
        pub(super) fn insert_reserved(
            &mut self,
            key: u64,
            options: &cg_pcre2::CompileOptions,
            regex: &Arc<Regex<U>>,
            parts: &Parts,
        ) -> (Vec<Arc<Regex<U>>>, usize) {
            let room = self.insert_room().unwrap();
            let ((evicted, _), n) = crate::alloc_count::counted(|| {
                self.insert_with(key, options, regex, parts, false, room)
            });
            (evicted, n)
        }

        /// The entry for these inputs, marked used ([`Lru::lookup_at`]).
        pub(super) fn lookup(
            &mut self,
            units: &[U],
            options: &cg_pcre2::CompileOptions,
        ) -> Option<Hit<U>> {
            self.lookup_at(key_hash(units, options), units, options).0
        }

        /// [`Lru::insert_at`] under these units' key.
        pub(super) fn insert(
            &mut self,
            units: &[U],
            options: &cg_pcre2::CompileOptions,
            regex: &Arc<Regex<U>>,
            parts: &Parts,
        ) -> Vec<Arc<Regex<U>>> {
            self.insert_at(key_hash(units, options), options, regex, parts)
                .0
        }

        /// [`Lru::insert_at`] under these units' key, with the entry already
        /// held for them, if any.
        pub(super) fn insert_sharing(
            &mut self,
            units: &[U],
            options: &cg_pcre2::CompileOptions,
            regex: &Arc<Regex<U>>,
            parts: &Parts,
        ) -> (Vec<Arc<Regex<U>>>, Option<Hit<U>>) {
            self.insert_at(key_hash(units, options), options, regex, parts)
        }

        /// Whether a compile that missed, with this key, is recorded: from
        /// the second compile of the same key, and, while the cache is
        /// full, one such compile in [`FULL_ADMIT_EVERY`].
        pub(super) fn admit(&mut self, key: u64) -> bool {
            self.seen_before(key) && self.room()
        }

        /// (entries, bytes).
        pub(super) fn usage(&self) -> (usize, usize) {
            (self.entries, self.bytes)
        }

        /// The entries held.
        pub(super) fn len(&self) -> usize {
            self.entries
        }
    }

    /// The cached pattern for these inputs, if any, without noting them.
    #[cfg(test)]
    pub(super) fn get<U: Unit>(
        key: u64,
        units: &[U],
        options: &cg_pcre2::CompileOptions,
    ) -> Option<Hit<U>> {
        lock::<U>().lookup_at(key, units, options).0
    }
}

/// Each thread's recently found originals, which
/// [`resolve_cached_checked`] consults before the registry, so that a
/// thread matching the same code objects over and over (with a fresh
/// match data each time, as HAProxy's `regex_exec2` does) touches no
/// shared cache line: no lock, and no reference count, since a pattern is
/// lent out of its slot and given back ([`give_back`]) rather than cloned.
///
/// A slot is the registry's answer for an address and tail hash at one
/// epoch, and is used only while the registry's epoch is still that one.
/// Every release, every swap, and every registration that replaces an
/// entry, bumps the epoch (a registration at a free address changes no answer a slot
/// can hold, since slots hold only patterns found), so the registry would
/// give the same answer again (the argument [`registry::epoch`] makes for
/// a match data's held pattern, made here for a thread's). A code object
/// freed and another created at the same address therefore never finds
/// the old pattern, whatever its tail. A thread drops its slots of an
/// older epoch when it next looks up a pattern of that width, and all of
/// them when it exits: a thread keeps at most `SETS * WAYS` (256)
/// patterns of each width alive past their release, until its next match.
///
/// The cache and its operations are verified (verus/theorems/CR11.md,
/// "Why a slot is sound"): each visit's [`Visit::post`] states what it does
/// to a width's cache. Only [`with`], the thread-local access, is trusted.
pub(crate) mod local {
    use super::*;
    use cg_pcre2::vm::CodeUnit;
    use core::cell::RefCell;

    verus! {

    /// Sets of [`WAYS`] slots. An address's own set is chosen by its hash
    /// ([`place_of`]); a key whose set is full goes to the next set with
    /// room among the [`SPAN`] from its own ([`lend_in`]), and a slot is
    /// taken from another only once those are full. With 64 sets, a few
    /// dozen patterns (PHP's router's 60) seldom fill one, so nearly every
    /// key is in its own set, where a lookup is cheapest.
    pub(super) const SETS: usize = 64;
    pub(super) const WAYS: usize = 4;

    /// The sets a key may be recorded in: its own and the 4 after it
    /// (wrapping). A lookup visits at most `SPAN` sets however many
    /// patterns the thread has, so a miss on a full cache costs `SPAN`
    /// sets' compares in [`take_in`] and again in [`spot`]. 5 is the least
    /// span under which no layout of 60 or of 64 patterns missed in a
    /// simulation (`local::tests::span_simulation`, 2,000,000 layouts
    /// each; a span of 4 left 0 of 60 and 7 of 64 with a miss, a span of
    /// 3 left 77 and 179). A layout is distinct addresses, each uniform
    /// over the 16-byte-aligned ones in [4 KiB, 2^47), used in turn by
    /// one match data, three passes to warm up and a fourth counted; the
    /// placement is [`place_of`]'s over these `SETS` and `WAYS`, and the
    /// real cache runs every layout at `SPAN` to check the model. `cargo
    /// test` runs 2,000 layouts of each size at `SPAN`; the full count is
    /// `cargo test --release -p cg-pcre2-capi --lib -- --ignored
    /// span_simulation --nocapture` (about a minute).
    pub(super) const SPAN: usize = 5;

    /// The registry's answer for `addr` (0 for an empty slot: no block is
    /// at 0) and `hash` at `epoch`, a pattern at address `regex`; `held`
    /// is `None` while it is lent out.
    #[verifier::reject_recursive_types(U)]
    pub(crate) struct Slot<U: CodeUnit> {
        addr: usize,
        hash: u64,
        epoch: u64,
        regex: usize,
        held: Option<Arc<Regex<U>>>,
    }

    /// One width's slots.
    #[verifier::reject_recursive_types(U)]
    pub(crate) struct Cache<U: CodeUnit> {
        /// `SETS` sets once the thread first looks (none before: the
        /// thread-local is a constant, with no lazy initialization).
        sets: Vec<[Slot<U>; WAYS]>,
        /// Each set's next slot to replace, two bits a set ([`next_of`]):
        /// small, so the thread-local fits a `dlopen`ed library's static
        /// TLS, whose accesses are then a load (systemd's journalctl,
        /// #1280).
        next: [u64; NEXT_WORDS],
        /// The epoch of the slots.
        epoch: u64,
    }

    /// The words of [`Cache::next`]: `SETS * 2` bits.
    pub(super) const NEXT_WORDS: usize = 2;

    /// Set `s`'s two bits of `next`.
    pub(super) open spec fn next_bits(next: [u64; NEXT_WORDS], s: int) -> u64 {
        (next@[s / 32] >> (((s % 32) * 2) as u64)) & 3u64
    }

    /// Writing `i` at pair `p` of `w` sets those two bits to `i` and
    /// leaves every other pair.
    proof fn lemma_pair_write(w: u64, p: u64, p2: u64, i: u64)
        requires
            p < 32,
            p2 < 32,
            i < 4,
        ensures
            (((w & !(3u64 << (p * 2))) | (i << (p * 2))) >> (p2 * 2)) & 3u64
                == if p2 == p { i } else { (w >> (p2 * 2)) & 3u64 },
    {
        assert((((w & !(3u64 << (p * 2))) | (i << (p * 2))) >> (p2 * 2)) & 3u64
            == if p2 == p { i } else { (w >> (p2 * 2)) & 3u64 }) by (bit_vector)
            requires p < 32, p2 < 32, i < 4;
    }

    /// Set `s`'s next slot to replace.
    #[allow(clippy::cast_possible_truncation)] // below WAYS
    #[inline(always)]
    fn next_of(next: &[u64; NEXT_WORDS], s: usize) -> (i: usize)
        requires
            s < SETS,
        ensures
            i < WAYS,
            i as u64 == next_bits(*next, s as int),
    {
        assert(s / 32 < NEXT_WORDS) by (nonlinear_arith)
            requires s < SETS, SETS == 64, NEXT_WORDS == 2;
        let sh = ((s % 32) * 2) as u64;
        let word = next[s / 32];
        let v = (word >> sh) & 3u64;
        assert(v < 4) by (bit_vector)
            requires v == (word >> sh) & 3u64;
        v as usize
    }

    /// Makes `i` set `s`'s next slot to replace, leaving every other set's.
    #[inline(always)]
    fn set_next(next: &mut [u64; NEXT_WORDS], s: usize, i: usize)
        requires
            s < SETS,
            i < WAYS,
        ensures
            forall|s2: int| 0 <= s2 < SETS ==> #[trigger] next_bits(*final(next), s2)
                == if s2 == s { i as u64 } else { next_bits(*old(next), s2) },
    {
        assert(s / 32 < NEXT_WORDS) by (nonlinear_arith)
            requires s < SETS, SETS == 64, NEXT_WORDS == 2;
        let sh = ((s % 32) * 2) as u64;
        let k = s / 32;
        let ghost w = next@[k as int];
        next[k] = (next[k] & !(3u64 << sh)) | ((i as u64) << sh);
        assert forall|s2: int| 0 <= s2 < SETS implies #[trigger] next_bits(*next, s2)
            == if s2 == s { i as u64 } else { next_bits(*old(next), s2) } by {
            if s2 / 32 == k as int {
                let p = (s % 32) as u64;
                let p2 = (s2 % 32) as u64;
                assert(p2 == p <==> s2 == s);
                assert(sh == p * 2 && ((s2 % 32) * 2) as u64 == p2 * 2);
                lemma_pair_write(w, p, p2, i as u64);
            }
        }
    }

    /// The thread's caches, one per width, so that each holds its width's
    /// patterns as they are (no `dyn Any`).
    #[allow(missing_debug_implementations)]
    pub(crate) struct Caches {
        pub(crate) c8: Cache<u8>,
        pub(crate) c16: Cache<u16>,
        pub(crate) c32: Cache<u32>,
        /// The thread's compile cache fronts ([`compiled::Front`]), boxed
        /// so that they add one word to the thread-local.
        pub(crate) fronts: Option<Box<compiled::Fronts>>,
    }

    /// A visit to a width's cache, run on this thread's by [`with`]. One
    /// type per visit, so that each call site's thread-local access is
    /// its own small function, inlined as a closure would be.
    pub(crate) trait Visit<U: CodeUnit>: Sized {
        /// What the visit did: the cache went from `c0` to `c1`, the match
        /// data's pattern (passed as `held`) from `h0` to `h1`, and `r` is
        /// the pattern lent.
        spec fn post(
            &self,
            c0: Cache<U>,
            c1: Cache<U>,
            h0: Option<Arc<Regex<U>>>,
            h1: Option<Arc<Regex<U>>>,
            r: Option<Arc<Regex<U>>>,
        ) -> bool;

        fn visit(self, c: &mut Cache<U>, held: &mut Option<Arc<Regex<U>>>) -> (r: Option<Arc<Regex<U>>>)
            ensures
                self.post(*old(c), *final(c), *old(held), *final(held), r),
                r is None ==> *final(held) == *old(held),
                r is Some ==> (*final(held)) is None,
        ;
    }

    /// Lend the pattern for `key` (whose `regex` is not read; `key.epoch`
    /// is the registry's, just read), and when there is one, give back
    /// the pattern the match data holds (`held`), at address `held_at`
    /// and found as `held_key`, in the same visit ([`give_back`]): a match
    /// data used with patterns in turn (PHP's) costs one thread-local
    /// access per call. [`exchanged`] states it.
    pub(crate) struct Exchange {
        pub(crate) key: RegistryKey,
        pub(crate) held_at: usize,
        pub(crate) held_key: Option<RegistryKey>,
    }

    /// Record the registry's answer `key`, whose pattern is lent out
    /// until [`give_back`] returns it; `key.epoch` is the registry's
    /// epoch, read before the lookup. [`lent_out`] states it.
    pub(crate) struct Lend {
        pub(crate) key: RegistryKey,
    }

    /// Put `regex`, at address `at` and found as `key`, back into the
    /// slot it was lent from, or drop it. [`gave_back`] states it.
    #[verifier::reject_recursive_types(U)]
    pub(crate) struct GiveBack<U: CodeUnit> {
        pub(crate) regex: Arc<Regex<U>>,
        pub(crate) at: usize,
        pub(crate) key: RegistryKey,
    }

    spec fn slot_at<U: CodeUnit>(c: Cache<U>, s: int, j: int) -> Slot<U> {
        c.sets@[s]@[j]
    }

    /// Slot `slot` is `key`'s, its pattern aside.
    spec fn answers<U: CodeUnit>(slot: Slot<U>, key: RegistryKey) -> bool {
        slot.addr == key.addr && slot.hash == key.hash && slot.epoch == key.epoch
    }

    spec fn is_empty<U: CodeUnit>(slot: Slot<U>) -> bool {
        slot.addr == 0 && slot.held is None
    }

    /// Slot `slot` records `key`, its pattern lent out.
    spec fn recorded<U: CodeUnit>(slot: Slot<U>, key: RegistryKey) -> bool {
        &&& answers(slot, key)
        &&& slot.regex == key.regex
        &&& slot.held is None
    }

    /// `c1` is `c0`, slot `(s, j)` aside (and, unless `next_too`, the
    /// replacement counters).
    spec fn others_kept<U: CodeUnit>(c0: Cache<U>, c1: Cache<U>, s: int, j: int, next_too: bool) -> bool {
        &&& c1.sets@.len() == c0.sets@.len()
        &&& !next_too ==> c1.next == c0.next
        &&& c1.epoch == c0.epoch
        &&& forall|s2: int, j2: int| 0 <= s2 < c0.sets@.len() && 0 <= j2 < WAYS && (s2 != s || j2 != j)
            ==> #[trigger] slot_at(c1, s2, j2) == slot_at(c0, s2, j2)
    }

    spec fn kept<U: CodeUnit>(c0: Cache<U>, c1: Cache<U>) -> bool {
        &&& c1.sets@.len() == c0.sets@.len()
        &&& c1.next == c0.next
        &&& c1.epoch == c0.epoch
        &&& forall|s2: int, j2: int| 0 <= s2 < c0.sets@.len() && 0 <= j2 < WAYS
            ==> #[trigger] slot_at(c1, s2, j2) == slot_at(c0, s2, j2)
    }

    /// Every slot of `c1` holding a pattern it did not hold in `c0` holds
    /// `regex`, at address `at`, and is the slot that lent it: it answers
    /// `key` and records `key.regex == at`, and `key` is of `c1`'s epoch.
    spec fn gave_back_only<U: CodeUnit>(c0: Cache<U>, c1: Cache<U>, regex: Arc<Regex<U>>, at: usize, key: RegistryKey) -> bool {
        forall|s: int, j: int| 0 <= s < c1.sets@.len() && 0 <= j < WAYS
            && #[trigger] slot_at(c1, s, j).held is Some
            && (s >= c0.sets@.len() || slot_at(c1, s, j).held != slot_at(c0, s, j).held)
            ==> {
                &&& at == key.regex && key.epoch == c1.epoch
                &&& answers(slot_at(c1, s, j), key) && slot_at(c1, s, j).regex == key.regex
                &&& slot_at(c1, s, j).held == Some(regex)
            }
    }

    /// No slot of `c1` holds a pattern it did not hold in `c0`.
    spec fn gave_back_none<U: CodeUnit>(c0: Cache<U>, c1: Cache<U>) -> bool {
        forall|s: int, j: int| 0 <= s < c1.sets@.len() && 0 <= j < WAYS
            && #[trigger] slot_at(c1, s, j).held is Some
            ==> s < c0.sets@.len() && slot_at(c1, s, j).held == slot_at(c0, s, j).held
    }

    /// [`Exchange`]: the slots are of `key`'s epoch; when they were of
    /// another, nothing is lent (they were all dropped first). A pattern
    /// is lent only from a slot that answers `key` (its address, tail hash
    /// and epoch); the match data's pattern is then given back, only into
    /// the slot that lent it, and otherwise kept.
    spec fn exchanged<U: CodeUnit>(
        c0: Cache<U>,
        c1: Cache<U>,
        key: RegistryKey,
        held_at: usize,
        held_key: Option<RegistryKey>,
        h0: Option<Arc<Regex<U>>>,
        h1: Option<Arc<Regex<U>>>,
        r: Option<Arc<Regex<U>>>,
    ) -> bool {
        &&& c1.epoch == key.epoch
        &&& c0.epoch != key.epoch ==> r is None
        &&& r is Some ==> h1 is None && exists|s: int, j: int| 0 <= s < c1.sets@.len() && 0 <= j < WAYS
            && answers(#[trigger] slot_at(c1, s, j), key)
        &&& r is None ==> h1 == h0
        &&& match (r, h0, held_key) {
            (Some(_), Some(a), Some(k)) => gave_back_only(c0, c1, a, held_at, k),
            _ => gave_back_none(c0, c1),
        }
    }

    /// [`Lend`]: a slot of `key`'s epoch records `key`, lent out.
    spec fn lent_out<U: CodeUnit>(c0: Cache<U>, c1: Cache<U>, key: RegistryKey) -> bool {
        &&& c1.epoch == key.epoch
        &&& exists|s: int, j: int| 0 <= s < c1.sets@.len() && 0 <= j < WAYS && recorded(#[trigger] slot_at(c1, s, j), key)
        &&& gave_back_none(c0, c1)
    }

    /// [`GiveBack`]: `regex` goes only into the slot that lent it, which
    /// records its address, and only while the slots are of `key`'s epoch.
    spec fn gave_back<U: CodeUnit>(c0: Cache<U>, c1: Cache<U>, regex: Arc<Regex<U>>, at: usize, key: RegistryKey) -> bool {
        &&& c1.epoch == c0.epoch
        &&& gave_back_only(c0, c1, regex, at, key)
    }

    impl<U: CodeUnit> Visit<U> for Exchange {
        closed spec fn post(
            &self,
            c0: Cache<U>,
            c1: Cache<U>,
            h0: Option<Arc<Regex<U>>>,
            h1: Option<Arc<Regex<U>>>,
            r: Option<Arc<Regex<U>>>,
        ) -> bool {
            exchanged(c0, c1, self.key, self.held_at, self.held_key, h0, h1, r)
        }

        #[inline(always)]
        fn visit(self, c: &mut Cache<U>, held: &mut Option<Arc<Regex<U>>>) -> Option<Arc<Regex<U>>> {
            exchange_in(c, self.key, self.held_at, self.held_key, held)
        }
    }

    impl<U: CodeUnit> Visit<U> for Lend {
        closed spec fn post(
            &self,
            c0: Cache<U>,
            c1: Cache<U>,
            h0: Option<Arc<Regex<U>>>,
            h1: Option<Arc<Regex<U>>>,
            r: Option<Arc<Regex<U>>>,
        ) -> bool {
            r is None && h1 == h0 && lent_out(c0, c1, self.key)
        }

        #[inline(always)]
        fn visit(self, c: &mut Cache<U>, _held: &mut Option<Arc<Regex<U>>>) -> Option<Arc<Regex<U>>> {
            lend_op(c, self.key);
            None
        }
    }

    impl<U: CodeUnit> Visit<U> for GiveBack<U> {
        closed spec fn post(
            &self,
            c0: Cache<U>,
            c1: Cache<U>,
            h0: Option<Arc<Regex<U>>>,
            h1: Option<Arc<Regex<U>>>,
            r: Option<Arc<Regex<U>>>,
        ) -> bool {
            r is None && h1 == h0 && gave_back(c0, c1, self.regex, self.at, self.key)
        }

        #[inline(always)]
        fn visit(self, c: &mut Cache<U>, _held: &mut Option<Arc<Regex<U>>>) -> Option<Arc<Regex<U>>> {
            give_back_op(c, self.regex, self.at, self.key);
            None
        }
    }

    fn empty_slot<U: CodeUnit>() -> (s: Slot<U>)
        ensures
            is_empty(s),
    {
        Slot { addr: 0, hash: 0, epoch: 0, regex: 0, held: None }
    }

    fn empty_set<U: CodeUnit>() -> (a: [Slot<U>; WAYS])
        ensures
            forall|j: int| 0 <= j < WAYS ==> is_empty(#[trigger] a@[j]),
    {
        let a = [empty_slot(), empty_slot(), empty_slot(), empty_slot()];
        assert(is_empty(a@[0]) && is_empty(a@[1]) && is_empty(a@[2]) && is_empty(a@[3]));
        a
    }

    /// The set for the block address `addr`: the top six bits of
    /// MurmurHash3's 64-bit finalizer, both of its rounds, since blocks of
    /// one size from one allocator sit at a fixed stride. A product's low
    /// bits depend only on the address's low bits: the low six put 64
    /// blocks 4 KiB apart in 4 to 6 sets, more than [`SPAN`] sets hold.
    /// One round's top bits do not spread every stride either: below
    /// 2^33, where the first shift leaves an address as it is, they are
    /// the top bits of the address times a multiplier 2^64 / 376 short of
    /// 2^64, so 64 blocks 752 bytes apart all get one set. The second
    /// round multiplies the first's bits, its top bits shifted into its
    /// low ones (`fixed_strides_spread_over_the_sets` sweeps the strides).
    #[cfg(test)]
    pub(super) fn set_of(addr: usize) -> (s: usize)
        ensures
            s < SETS,
    {
        place_of(addr).0
    }

    /// The set for the block address `addr` ([`set_of`]), and the way in
    /// it that the address's slot goes to first ([`lend_in`]), and so the
    /// one a lookup tries first: from the same hash, the two bits below.
    #[allow(clippy::cast_possible_truncation)]
    #[inline(always)]
    fn place_of(addr: usize) -> (p: (usize, usize))
        ensures
            p.0 < SETS,
            p.1 < WAYS,
    {
        let mut h = addr as u64;
        h = h ^ (h >> 33u64);
        h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
        h = h ^ (h >> 33u64);
        h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        // The finalizer's last shift is left out: it would not change the
        // top bits. 58 and 56: the top six bits for the 64 sets, the two
        // below for the 4 ways.
        (((h >> 58u64) % SETS as u64) as usize, ((h >> 56u64) % WAYS as u64) as usize)
    }

    /// Whether `slot` is `key`'s, its pattern aside.
    #[inline(always)]
    fn slot_answers<U: CodeUnit>(slot: &Slot<U>, key: &RegistryKey) -> (r: bool)
        ensures
            r == answers(*slot, *key),
    {
        slot.addr == key.addr && slot.hash == key.hash && slot.epoch == key.epoch
    }

    /// Makes the sets on first use, then, when `current` (the registry's
    /// epoch is now `epoch`, just read), drops every slot of another
    /// epoch. Whether the visit goes on: when not `current`, only if the
    /// slots are of `epoch`.
    #[inline(always)]
    fn ready<U: CodeUnit>(c: &mut Cache<U>, epoch: u64, current: bool) -> (go: bool)
        ensures
            final(c).sets@.len() >= SETS,
            final(c).sets@.len() >= old(c).sets@.len(),
            final(c).next == old(c).next,
            go == (current || old(c).epoch == epoch),
            go ==> final(c).epoch == epoch,
            !go ==> final(c).epoch == old(c).epoch,
            old(c).epoch != epoch && current ==> forall|s: int, j: int| 0 <= s < final(c).sets@.len() && 0 <= j < WAYS
                ==> is_empty(#[trigger] slot_at(*final(c), s, j)),
            old(c).epoch == epoch || !current ==> forall|s: int, j: int| 0 <= s < old(c).sets@.len() && 0 <= j < WAYS
                ==> #[trigger] slot_at(*final(c), s, j) == slot_at(*old(c), s, j),
            forall|s: int, j: int| old(c).sets@.len() <= s < final(c).sets@.len() && 0 <= j < WAYS
                ==> is_empty(#[trigger] slot_at(*final(c), s, j)),
    {
        if c.sets.len() < SETS {
            grow(c);
        }
        if c.epoch != epoch {
            if !current {
                return false;
            }
            flush(c);
            let ghost f = *c;
            c.epoch = epoch;
            assert(forall|s: int, j: int| #[trigger] slot_at(*c, s, j) == slot_at(f, s, j));
        }
        true
    }

    /// Reserves room for the sets the thread lacks, so that [`grow`]'s
    /// pushes do not reallocate. `false` when the allocation fails: the
    /// visit is then skipped, as when the cache is in use ([`with`]).
    #[inline(always)]
    pub(crate) fn make_room<U: CodeUnit>(c: &mut Cache<U>) -> bool {
        if c.sets.len() >= SETS {
            return true;
        }
        room_for_sets(c)
    }

    /// [`make_room`]'s reservation, once per thread, out of line.
    #[cold]
    #[inline(never)]
    fn room_for_sets<U: CodeUnit>(c: &mut Cache<U>) -> bool
        requires
            old(c).sets@.len() < SETS,
    {
        let more = SETS - c.sets.len();
        cg_pcre2::budget::try_reserve_exact(&mut c.sets, more).is_ok()
    }

    /// Makes the sets the thread lacks, each empty: once per thread, out
    /// of line so that [`ready`]'s callers keep a small frame.
    #[cold]
    #[inline(never)]
    fn grow<U: CodeUnit>(c: &mut Cache<U>)
        ensures
            final(c).sets@.len() >= SETS,
            final(c).sets@.len() >= old(c).sets@.len(),
            final(c).next == old(c).next,
            final(c).epoch == old(c).epoch,
            forall|s: int, j: int| 0 <= s < old(c).sets@.len() && 0 <= j < WAYS
                ==> #[trigger] slot_at(*final(c), s, j) == slot_at(*old(c), s, j),
            forall|s: int, j: int| old(c).sets@.len() <= s < final(c).sets@.len() && 0 <= j < WAYS
                ==> is_empty(#[trigger] slot_at(*final(c), s, j)),
    {
        let ghost c0 = *c;
        while c.sets.len() < SETS
            invariant
                c.sets@.len() >= c0.sets@.len(),
                c.next == c0.next,
                c.epoch == c0.epoch,
                forall|s: int, j: int| 0 <= s < c0.sets@.len() && 0 <= j < WAYS
                    ==> #[trigger] slot_at(*c, s, j) == slot_at(c0, s, j),
                forall|s: int, j: int| c0.sets@.len() <= s < c.sets@.len() && 0 <= j < WAYS
                    ==> is_empty(#[trigger] slot_at(*c, s, j)),
            decreases SETS - c.sets@.len(),
        {
            let ghost before = *c;
            let set = empty_set();
            let ghost g = set;
            c.sets.push(set);
            assert(forall|s: int| #![trigger c.sets@[s]] 0 <= s < before.sets@.len() ==> c.sets@[s] == before.sets@[s]);
            assert(c.sets@[before.sets@.len() as int] == g);
            assert(forall|s: int, j: int| 0 <= s < before.sets@.len() && 0 <= j < WAYS
                ==> #[trigger] slot_at(*c, s, j) == slot_at(before, s, j));
            assert(forall|j: int| 0 <= j < WAYS ==> is_empty(#[trigger] slot_at(*c, before.sets@.len() as int, j)));
        }
    }

    /// Empties every slot: on an epoch change, out of line.
    #[cold]
    #[inline(never)]
    fn flush<U: CodeUnit>(c: &mut Cache<U>)
        ensures
            final(c).sets@.len() == old(c).sets@.len(),
            final(c).next == old(c).next,
            final(c).epoch == old(c).epoch,
            forall|s: int, j: int| 0 <= s < final(c).sets@.len() && 0 <= j < WAYS
                ==> is_empty(#[trigger] slot_at(*final(c), s, j)),
    {
        let ghost c0 = *c;
        let mut s = 0;
        while s < c.sets.len()
            invariant
                c.sets@.len() == c0.sets@.len(),
                c.next == c0.next,
                c.epoch == c0.epoch,
                s <= c.sets@.len(),
                forall|s2: int, j: int| 0 <= s2 < s && 0 <= j < WAYS ==> is_empty(#[trigger] slot_at(*c, s2, j)),
            decreases c.sets@.len() - s,
        {
            let mut j = 0;
            while j < WAYS
                invariant
                    c.sets@.len() == c0.sets@.len(),
                    c.next == c0.next,
                    c.epoch == c0.epoch,
                    s < c.sets@.len(),
                    j <= WAYS,
                    forall|s2: int, j2: int| 0 <= s2 < s && 0 <= j2 < WAYS ==> is_empty(#[trigger] slot_at(*c, s2, j2)),
                    forall|j2: int| 0 <= j2 < j ==> is_empty(#[trigger] slot_at(*c, s as int, j2)),
                decreases WAYS - j,
            {
                // Only a slot in use is written: under compile churn the
                // epoch moves between calls, and most slots are empty.
                if c.sets[s][j].addr != 0 || c.sets[s][j].held.is_some() {
                    let ghost before = *c;
                    c.sets[s][j] = empty_slot();
                    assert(forall|s2: int| #![trigger c.sets@[s2]] 0 <= s2 < c.sets@.len() && s2 != s
                        ==> c.sets@[s2] == before.sets@[s2]);
                    assert(forall|j2: int| #![trigger c.sets@[s as int]@[j2]] 0 <= j2 < WAYS && j2 != j
                        ==> c.sets@[s as int]@[j2] == before.sets@[s as int]@[j2]);
                    assert(is_empty(slot_at(*c, s as int, j as int)));
                    assert(forall|s2: int, j2: int| 0 <= s2 < s && 0 <= j2 < WAYS
                        ==> #[trigger] slot_at(*c, s2, j2) == slot_at(before, s2, j2));
                    assert(forall|j2: int| 0 <= j2 < j ==> #[trigger] slot_at(*c, s as int, j2) == slot_at(before, s as int, j2));
                }
                assert(is_empty(slot_at(*c, s as int, j as int)));
                j += 1;
            }
            s += 1;
        }
    }

    /// The set after `t`, wrapping around.
    #[inline(always)]
    fn next_set(t: usize) -> (u: usize)
        requires
            t < SETS,
        ensures
            u < SETS,
    {
        if t + 1 < SETS {
            t + 1
        } else {
            0
        }
    }

    /// The pattern a slot that answers `key` holds, lent out of it: way
    /// `w` of set `s` (the key's own, [`place_of`]) when it answers, else
    /// the first that does in set `s`, then in each set after it, up to
    /// [`SPAN`] sets, while the set looked in is full ([`lend_in`] puts a
    /// key past its own set only when that set and those between are full,
    /// and never past the [`SPAN`] sets from its own).
    #[inline(always)]
    fn take_in<U: CodeUnit>(c: &mut Cache<U>, s: usize, w: usize, key: &RegistryKey) -> (r: Option<Arc<Regex<U>>>)
        requires
            s < SETS,
            SETS <= old(c).sets@.len(),
            w < WAYS,
        ensures
            r is None ==> kept(*old(c), *final(c)),
            r is Some ==> exists|t: int, j: int| 0 <= t < old(c).sets@.len() && 0 <= j < WAYS && {
                &&& answers(#[trigger] slot_at(*old(c), t, j), *key)
                &&& slot_at(*old(c), t, j).held == r
                &&& slot_at(*final(c), t, j) == (Slot { held: None, ..slot_at(*old(c), t, j) })
                &&& others_kept(*old(c), *final(c), t, j, false)
            },
    {
        if slot_answers(&c.sets[s][w], key) {
            let r = c.sets[s][w].held.take();
            assert(slot_at(*c, s as int, w as int) == (Slot { held: None, ..slot_at(*old(c), s as int, w as int) }));
            return r;
        }
        let mut t = s;
        let mut k = 0;
        while k < SPAN
            invariant
                k <= SPAN,
                t < SETS,
                SETS <= c.sets@.len(),
                *c == *old(c),
            decreases SPAN - k,
        {
            let mut j = 0;
            while j < WAYS
                invariant
                    j <= WAYS,
                    t < SETS,
                    SETS <= c.sets@.len(),
                    *c == *old(c),
                decreases WAYS - j,
            {
                if slot_answers(&c.sets[t][j], key) {
                    let r = c.sets[t][j].held.take();
                    assert(slot_at(*c, t as int, j as int) == (Slot { held: None, ..slot_at(*old(c), t as int, j as int) }));
                    return r;
                }
                j += 1;
            }
            if find_addr(&c.sets[t], 0) < WAYS {
                return None;
            }
            t = next_set(t);
            k += 1;
        }
        None
    }

    /// Stores `regex`, at address `at`, into the slot that lent it: one
    /// that answers `key`, records `key.regex == at` and is lent out, while
    /// the slots are of `key.epoch`; looked for as [`take_in`] does, from
    /// way `w` of set `s` (the key's own, [`place_of`]). Otherwise `regex`
    /// is dropped.
    #[inline(always)]
    fn give_back_in<U: CodeUnit>(c: &mut Cache<U>, s: usize, w: usize, regex: Arc<Regex<U>>, at: usize, key: &RegistryKey) -> (stored: bool)
        requires
            s < SETS,
            SETS <= old(c).sets@.len(),
            w < WAYS,
        ensures
            !stored ==> kept(*old(c), *final(c)),
            stored ==> at == key.regex && key.epoch == old(c).epoch && exists|t: int, j: int| 0 <= t < old(c).sets@.len() && 0 <= j < WAYS && {
                &&& recorded(#[trigger] slot_at(*old(c), t, j), *key)
                &&& slot_at(*final(c), t, j) == (Slot { held: Some(regex), ..slot_at(*old(c), t, j) })
                &&& others_kept(*old(c), *final(c), t, j, false)
            },
    {
        if at != key.regex || key.epoch != c.epoch {
            return false;
        }
        if slot_answers(&c.sets[s][w], key) && c.sets[s][w].regex == key.regex && c.sets[s][w].held.is_none() {
            c.sets[s][w].held = Some(regex);
            assert(slot_at(*c, s as int, w as int) == (Slot { held: Some(regex), ..slot_at(*old(c), s as int, w as int) }));
            return true;
        }
        let mut t = s;
        let mut k = 0;
        while k < SPAN
            invariant
                k <= SPAN,
                t < SETS,
                SETS <= c.sets@.len(),
                *c == *old(c),
                at == key.regex,
                key.epoch == c.epoch,
            decreases SPAN - k,
        {
            let mut j = 0;
            while j < WAYS
                invariant
                    j <= WAYS,
                    t < SETS,
                    SETS <= c.sets@.len(),
                    *c == *old(c),
                    at == key.regex,
                    key.epoch == c.epoch,
                decreases WAYS - j,
            {
                if slot_answers(&c.sets[t][j], key) && c.sets[t][j].regex == key.regex && c.sets[t][j].held.is_none() {
                    c.sets[t][j].held = Some(regex);
                    assert(slot_at(*c, t as int, j as int) == (Slot { held: Some(regex), ..slot_at(*old(c), t as int, j as int) }));
                    return true;
                }
                j += 1;
            }
            if find_addr(&c.sets[t], 0) < WAYS {
                return false;
            }
            t = next_set(t);
            k += 1;
        }
        false
    }

    /// The first slot of `set` for `addr`, or `WAYS`.
    #[inline(always)]
    fn find_addr<U: CodeUnit>(set: &[Slot<U>; WAYS], addr: usize) -> (i: usize)
        ensures
            i <= WAYS,
    {
        let mut j = 0;
        while j < WAYS
            invariant
                j <= WAYS,
            decreases WAYS - j,
        {
            if set[j].addr == addr {
                return j;
            }
            j += 1;
        }
        WAYS
    }

    /// The slot [`lend_in`] records `addr` in, starting at set `s` (the
    /// address's own, [`place_of`]): in the first set that holds the
    /// address or has room among the [`SPAN`] sets from `s`, the slot for
    /// the address, or way `w` of set `s` when it is empty, or the set's
    /// first empty one. `None` when those sets are full without the
    /// address.
    #[inline(always)]
    fn spot<U: CodeUnit>(c: &Cache<U>, s: usize, w: usize, addr: usize) -> (r: Option<(usize, usize)>)
        requires
            s < SETS,
            SETS <= c.sets@.len(),
            w < WAYS,
        ensures
            r matches Some((t, i)) ==> t < SETS && i < WAYS,
    {
        let mut t = s;
        let mut k = 0;
        while k < SPAN
            invariant
                k <= SPAN,
                s < SETS,
                t < SETS,
                w < WAYS,
                SETS <= c.sets@.len(),
            decreases SPAN - k,
        {
            let i = find_addr(&c.sets[t], addr);
            if i < WAYS {
                return Some((t, i));
            }
            if t == s && c.sets[s][w].addr == 0 {
                return Some((s, w));
            }
            let i = find_addr(&c.sets[t], 0);
            if i < WAYS {
                return Some((t, i));
            }
            t = next_set(t);
            k += 1;
        }
        None
    }

    /// Records `key`, lent out, in the slot [`spot`] finds from set `s`
    /// and way `w` (the key's own, [`place_of`]), or, when the [`SPAN`] sets
    /// from `s` are full, set `s`'s next.
    fn lend_in<U: CodeUnit>(c: &mut Cache<U>, s: usize, w: usize, key: &RegistryKey)
        requires
            SETS <= old(c).sets@.len(),
            s < SETS,
            w < WAYS,
        ensures
            exists|t: int, j: int| 0 <= t < old(c).sets@.len() && 0 <= j < WAYS && {
                &&& recorded(#[trigger] slot_at(*final(c), t, j), *key)
                &&& others_kept(*old(c), *final(c), t, j, true)
            },
    {
        let (t, i) = match spot(c, s, w, key.addr) {
            Some(p) => p,
            None => {
                let i = next_of(&c.next, s);
                set_next(&mut c.next, s, (i + 1) % WAYS);
                (s, i)
            },
        };
        let ghost before = *c;
        c.sets[t][i] = Slot { addr: key.addr, hash: key.hash, epoch: key.epoch, regex: key.regex, held: None };
        assert(recorded(slot_at(*c, t as int, i as int), *key));
        assert(forall|s2: int| #![trigger c.sets@[s2]] 0 <= s2 < c.sets@.len() && s2 != t ==> c.sets@[s2] == before.sets@[s2]);
        assert(forall|j2: int| #![trigger c.sets@[t as int]@[j2]] 0 <= j2 < WAYS && j2 != i
            ==> c.sets@[t as int]@[j2] == before.sets@[t as int]@[j2]);
    }

    #[inline(always)]
    #[allow(clippy::collapsible_if)] // Verus does not take `if let` chains.
    fn exchange_in<U: CodeUnit>(
        c: &mut Cache<U>,
        key: RegistryKey,
        held_at: usize,
        held_key: Option<RegistryKey>,
        held: &mut Option<Arc<Regex<U>>>,
    ) -> (r: Option<Arc<Regex<U>>>)
        ensures
            exchanged(*old(c), *final(c), key, held_at, held_key, *old(held), *final(held), r),
    {
        let ghost c0 = *c;
        ready(c, key.epoch, true);
        let ghost mid = *c;
        let (s, w) = place_of(key.addr);
        let found = take_in(c, s, w, &key);
        let ghost mid2 = *c;
        assert forall|s2: int, j2: int| 0 <= s2 < mid2.sets@.len() && 0 <= j2 < WAYS
            && #[trigger] slot_at(mid2, s2, j2).held is Some
            implies s2 < c0.sets@.len() && slot_at(mid2, s2, j2).held == slot_at(c0, s2, j2).held by {
            assert(slot_at(mid2, s2, j2) == slot_at(mid, s2, j2) || slot_at(mid2, s2, j2).held is None);
            if s2 < c0.sets@.len() && c0.epoch == key.epoch {
                assert(slot_at(mid, s2, j2) == slot_at(c0, s2, j2));
            } else {
                assert(is_empty(slot_at(mid, s2, j2)));
            }
        }
        match found {
            Some(regex) => {
                let ghost (t, j) = choose|t: int, j: int| 0 <= t < mid.sets@.len() && 0 <= j < WAYS
                    && answers(slot_at(mid, t, j), key)
                    && #[trigger] slot_at(mid2, t, j) == (Slot { held: None, ..slot_at(mid, t, j) });
                assert(answers(slot_at(mid2, t, j), key));
                if let Some(old) = held.take() {
                    if let Some(k) = held_key {
                        let (hs, hw) = place_of(k.addr);
                        give_back_in(c, hs, hw, old, held_at, &k);
                    }
                }
                assert(answers(slot_at(*c, t, j), key));
                assert(c0.epoch != key.epoch ==> slot_at(mid, t, j).held is None);
                Some(regex)
            },
            None => None,
        }
    }

    #[inline(always)]
    fn lend_op<U: CodeUnit>(c: &mut Cache<U>, key: RegistryKey)
        ensures
            lent_out(*old(c), *final(c), key),
    {
        let ghost c0 = *c;
        ready(c, key.epoch, true);
        let ghost mid = *c;
        let (s, w) = place_of(key.addr);
        lend_in(c, s, w, &key);
        assert forall|s2: int, j2: int| 0 <= s2 < c.sets@.len() && 0 <= j2 < WAYS
            && #[trigger] slot_at(*c, s2, j2).held is Some
            implies s2 < c0.sets@.len() && slot_at(*c, s2, j2).held == slot_at(c0, s2, j2).held by {
            if s2 < c0.sets@.len() && c0.epoch == key.epoch {
                assert(slot_at(mid, s2, j2) == slot_at(c0, s2, j2));
            } else {
                assert(is_empty(slot_at(mid, s2, j2)));
            }
        }
    }

    #[inline(always)]
    fn give_back_op<U: CodeUnit>(c: &mut Cache<U>, regex: Arc<Regex<U>>, at: usize, key: RegistryKey)
        ensures
            gave_back(*old(c), *final(c), regex, at, key),
    {
        let ghost c0 = *c;
        if ready(c, key.epoch, false) {
            let ghost mid = *c;
            let (s, w) = place_of(key.addr);
            give_back_in(c, s, w, regex, at, &key);
            assert forall|s2: int, j2: int| 0 <= s2 < c.sets@.len() && 0 <= j2 < WAYS
                && #[trigger] slot_at(*c, s2, j2).held is Some
                && (s2 >= c0.sets@.len() || slot_at(*c, s2, j2).held != slot_at(c0, s2, j2).held)
                implies at == key.regex && key.epoch == c.epoch && answers(slot_at(*c, s2, j2), key)
                    && slot_at(*c, s2, j2).regex == key.regex && slot_at(*c, s2, j2).held == Some(regex) by {
                if s2 < c0.sets@.len() {
                    assert(slot_at(mid, s2, j2) == slot_at(c0, s2, j2));
                } else {
                    assert(is_empty(slot_at(mid, s2, j2)));
                }
            }
        } else {
            assert forall|s2: int, j2: int| 0 <= s2 < c.sets@.len() && 0 <= j2 < WAYS
                && #[trigger] slot_at(*c, s2, j2).held is Some
                implies s2 < c0.sets@.len() && slot_at(*c, s2, j2).held == slot_at(c0, s2, j2).held by {
                if s2 < c0.sets@.len() {
                    assert(slot_at(*c, s2, j2) == slot_at(c0, s2, j2));
                } else {
                    assert(is_empty(slot_at(*c, s2, j2)));
                }
            }
        }
    }

    /// Runs `v` on this thread's cache of `U`'s width ([`Visit::visit`],
    /// through [`Unit::run_local`]), with `held`. `None`, with `held`
    /// untouched (and the pattern a [`GiveBack`] carries dropped), when
    /// the cache is gone (the thread is exiting) or in use.
    ///
    /// Trusted (verus/theorems/CR11.md, S-ce10): the thread-local and its
    /// `RefCell`, which Verus does not support. The rest is the visit's.
    #[verifier::external_body]
    #[inline(always)]
    pub(super) fn with<U: Unit, V: Visit<U>>(v: V, held: &mut Option<Arc<Regex<U>>>) -> (r: Option<Arc<Regex<U>>>)
        ensures
            (exists|c0: Cache<U>, c1: Cache<U>| #[trigger] v.post(c0, c1, *old(held), *final(held), r))
                || (r is None && *final(held) == *old(held)),
            r is None ==> *final(held) == *old(held),
            r is Some ==> (*final(held)) is None,
    {
        CACHE.try_with(|cell| cell.try_borrow_mut().ok().and_then(|mut c| U::run_local(&mut c, v, held))).ok().flatten()
    }

    /// [`compiled::front_visit_in`] on this thread's fronts, at the cache
    /// generation `era`, or, with `None`, the one read now (`compiled::GENS`);
    /// and that generation. The visit's answer is `None` when the thread's
    /// caches are gone (the thread is exiting) or in use.
    ///
    /// Trusted (verus/theorems/CK1.md, S-ce15): the generation's atomic
    /// load, and the thread-local and its `RefCell`, as [`with`]. The rest
    /// is `front_visit_in`'s.
    #[verifier::external_body]
    #[inline(always)]
    pub(super) fn front_visit<U: Unit>(
        key: u64,
        units: &[U],
        options: &cg_pcre2::CompileOptions,
        memctl: Memctl,
        era: Option<u64>,
        put: Option<(&Arc<Regex<U>>, &compiled::Parts)>,
    ) -> (r: (Option<Result<*mut Code<U>, CompileError>>, u64))
        ensures
            r.0 matches Some(Err(e)) ==> e.offset == 0,
    {
        let era = match era {
            Some(e) => e,
            None => compiled::GENS[(U::TAG >> 4) as usize].0.load(core::sync::atomic::Ordering::Relaxed),
        };
        let r = CACHE
            .try_with(|cell| {
                let mut c = cell.try_borrow_mut().ok()?;
                compiled::front_visit_in(&mut c.fronts, key, units, options, memctl, era, put)
            })
            .ok()
            .flatten();
        (r, era)
    }

    } // verus!

    // `place_of` takes six bits of its hash for the set and two for the way.
    const _: () = assert!(SETS == 64 && WAYS == 4);

    thread_local! {
        static CACHE: RefCell<Caches> = const {
            RefCell::new(Caches {
                c8: Cache { sets: Vec::new(), next: [0; NEXT_WORDS], epoch: 0 },
                c16: Cache { sets: Vec::new(), next: [0; NEXT_WORDS], epoch: 0 },
                c32: Cache { sets: Vec::new(), next: [0; NEXT_WORDS], epoch: 0 },
                fronts: None,
            })
        };
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use cg_pcre2::CompileOptions;

        /// The first `n` 16-byte-aligned addresses whose own set is `set`.
        fn crowded(set: usize, n: usize) -> Vec<usize> {
            (1..)
                .map(|k| k * 16)
                .filter(|&a| set_of(a) == set)
                .take(n)
                .collect()
        }

        /// Keys for `addrs` at `epoch`, all of `regex`'s pattern, each with
        /// its own tail hash.
        fn keys(addrs: &[usize], epoch: u64, regex: &Arc<Regex<u8>>) -> Vec<RegistryKey> {
            let salt = RandomState::new().hash_one(addrs.len());
            addrs
                .iter()
                .zip(0u64..)
                .map(|(&addr, i)| RegistryKey {
                    addr,
                    hash: salt ^ i,
                    epoch,
                    regex: regex_addr(regex),
                })
                .collect()
        }

        /// Records each key's pattern, as the registry's path does, then
        /// runs `rounds` rounds of one match data used with every key in
        /// turn (PHP's shape). Whether every exchange lent its pattern.
        fn all_lent(
            c: &mut Cache<u8>,
            keys: &[RegistryKey],
            regex: &Arc<Regex<u8>>,
            rounds: usize,
        ) -> bool {
            for k in keys {
                lend_op(c, *k);
                give_back_op(c, Arc::clone(regex), k.regex, *k);
            }
            let mut held = None;
            let mut held_key = None;
            let mut every = true;
            for _ in 0..rounds {
                for k in keys {
                    let held_at = if held.is_some() { k.regex } else { 0 };
                    match exchange_in(c, *k, held_at, held_key, &mut held) {
                        Some(r) => held = Some(r),
                        None => {
                            every = false;
                            held = None;
                        }
                    }
                    held_key = Some(*k);
                }
            }
            every
        }

        // Each of sets 0, 31, 32 and 63 (both ends of both words) goes
        // through all four ways, and every other set keeps its own.
        #[test]
        fn set_next_writes_only_its_set() {
            let mut next = [0u64; NEXT_WORDS];
            for s in 0..SETS {
                set_next(&mut next, s, (s * 7 + 1) % WAYS);
            }
            for s in [0, 31, 32, 63] {
                for i in [1, 2, 3, 0, 3] {
                    let before: Vec<usize> = (0..SETS).map(|t| next_of(&next, t)).collect();
                    set_next(&mut next, s, i);
                    for (t, &was) in before.iter().enumerate() {
                        let want = if t == s { i } else { was };
                        assert_eq!(next_of(&next, t), want, "set {s} to {i}: set {t}");
                    }
                }
            }
        }

        fn empty() -> Cache<u8> {
            Cache {
                sets: Vec::new(),
                next: [0; NEXT_WORDS],
                epoch: 0,
            }
        }

        // A thread's cache keeps every pattern while each key's `SPAN` sets
        // have room: as many code objects as those sets hold, all of whose
        // own set is one set (the worst layout; the last set's span wraps
        // to set 0), and 64 at each of two strides (4 KiB, and 752 bytes,
        // below 2^33), are each lent on every call after the first round,
        // and the pattern goes back to its slot each time: once the match
        // data is gone, every slot but the last key's holds one.
        #[test]
        fn every_pattern_is_kept_while_its_sets_have_room() {
            let regex =
                Arc::new(Regex::new(b"cache-wherever", &CompileOptions::default()).unwrap());
            let epoch = RandomState::new().hash_one(0u8) | 1;
            let spread = |stride: usize| (1..=64).map(|k| k * stride + 48).collect::<Vec<_>>();
            for (name, addrs) in [
                ("set 0 crowded", crowded(0, SPAN * WAYS)),
                ("last set crowded", crowded(SETS - 1, SPAN * WAYS)),
                ("64 4 KiB apart", spread(4096)),
                ("64 752 bytes apart", spread(752)),
            ] {
                let mut c = empty();
                let keys = keys(&addrs, epoch, &regex);
                assert!(
                    all_lent(&mut c, &keys, &regex, 3),
                    "{name}: every exchange lent: got = false, wanted = true"
                );
                assert_eq!(Arc::strong_count(&regex), keys.len(), "{name}: references");
            }
        }

        // One pattern more than its sets hold: the cache records it in its
        // own set's next slot, never in a set past its `SPAN`, and lends it
        // on its next call.
        #[test]
        fn a_full_span_takes_a_pattern_in_its_own_set() {
            let regex = Arc::new(Regex::new(b"cache-full", &CompileOptions::default()).unwrap());
            let epoch = RandomState::new().hash_one(1u8) | 1;
            let mut c = empty();
            let keys = keys(&crowded(0, SPAN * WAYS + 1), epoch, &regex);
            for k in &keys {
                lend_op(&mut c, *k);
                give_back_op(&mut c, Arc::clone(&regex), k.regex, *k);
            }
            let last = keys[keys.len() - 1];
            assert!(
                c.sets[0].iter().any(|s| s.addr == last.addr),
                "last key in its own set: got = false, wanted = true"
            );
            let used = (SPAN..SETS)
                .filter(|&s| c.sets[s].iter().any(|x| x.addr != 0))
                .count();
            assert_eq!(used, 0, "sets past the span in use");
            let mut held = None;
            let lent = exchange_in(&mut c, last, 0, None, &mut held);
            assert!(lent.is_some(), "last key lent: got = false, wanted = true");
            assert_eq!(Arc::strong_count(&regex), 1 + SPAN * WAYS, "references");
        }

        // A lookup visits only the `SPAN` sets from the key's own, so a miss
        // costs the same however many patterns the cache holds: with every
        // set of a key's span full, a slot that answers the key in the set
        // just past them is neither lent from nor given back to.
        #[test]
        fn a_lookup_stops_at_its_span() {
            let regex = Arc::new(Regex::new(b"cache-span", &CompileOptions::default()).unwrap());
            let epoch = RandomState::new().hash_one(2u8) | 1;
            let mut c = empty();
            let keys = keys(&crowded(0, SPAN * WAYS + 1), epoch, &regex);
            let (fill, far) = keys.split_at(SPAN * WAYS);
            let far = far[0];
            for k in fill {
                lend_op(&mut c, *k);
                give_back_op(&mut c, Arc::clone(&regex), k.regex, *k);
            }
            c.sets[SPAN][0] = Slot {
                addr: far.addr,
                hash: far.hash,
                epoch: far.epoch,
                regex: far.regex,
                held: Some(Arc::clone(&regex)),
            };
            let mut held = None;
            assert!(
                exchange_in(&mut c, far, 0, None, &mut held).is_none(),
                "lent from past the span: got = true, wanted = false"
            );
            assert!(
                c.sets[SPAN][0].held.is_some(),
                "slot past the span kept its pattern"
            );
            c.sets[SPAN][0].held = None;
            give_back_op(&mut c, Arc::clone(&regex), far.regex, far);
            assert!(
                c.sets[SPAN][0].held.is_none(),
                "given back past the span: got = true, wanted = false"
            );
        }

        /// SplitMix64, so that a simulation's layouts come back from its
        /// seed.
        struct Rng(u64);

        impl Rng {
            fn next(&mut self) -> u64 {
                self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = self.0;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                z ^ (z >> 31)
            }
        }

        /// `n` distinct addresses, each uniform over the 16-byte-aligned
        /// ones in [4 KiB, 2^47): malloc's alignment, in a 47-bit user
        /// address space.
        #[allow(clippy::cast_possible_truncation)]
        fn layout(rng: &mut Rng, n: usize) -> Vec<usize> {
            let mut addrs = Vec::with_capacity(n);
            while addrs.len() < n {
                let a = ((rng.next() >> 21) << 4) as usize;
                if a >= 4096 && !addrs.contains(&a) {
                    addrs.push(a);
                }
            }
            addrs
        }

        /// The cache's placement with `span` sets in place of `SPAN`, over
        /// addresses only: `take_in`'s walk, then on a miss `spot`'s, else
        /// the own set's round-robin victim, as `lend_in` does. With one
        /// match data used with every key in turn, the only slot lent out
        /// is the previous key's, so a key hits exactly when its walk finds
        /// its address.
        struct Model {
            span: usize,
            sets: [[usize; WAYS]; SETS],
            next: [usize; SETS],
        }

        impl Model {
            fn new(span: usize) -> Self {
                Model {
                    span,
                    sets: [[0; WAYS]; SETS],
                    next: [0; SETS],
                }
            }

            /// Whether `addr` hits; on a miss, records it.
            fn access(&mut self, addr: usize) -> bool {
                let (s, w) = place_of(addr);
                if self.sets[s][w] == addr {
                    return true;
                }
                let mut t = s;
                for _ in 0..self.span {
                    if self.sets[t].contains(&addr) {
                        return true;
                    }
                    if self.sets[t].contains(&0) {
                        break;
                    }
                    t = (t + 1) % SETS;
                }
                let mut t = s;
                for _ in 0..self.span {
                    if t == s && self.sets[s][w] == 0 {
                        self.sets[s][w] = addr;
                        return false;
                    }
                    if let Some(i) = self.sets[t].iter().position(|&a| a == 0) {
                        self.sets[t][i] = addr;
                        return false;
                    }
                    t = (t + 1) % SETS;
                }
                let i = self.next[s] % WAYS;
                self.next[s] = (i + 1) % WAYS;
                self.sets[s][i] = addr;
                false
            }
        }

        /// One `resolve_found` with `take`, the match data holding `held`
        /// found as `held_key`: the exchange, or on a miss
        /// `resolve_registry`'s path (record `key`, give back the previous
        /// pattern). Whether the cache lent the pattern.
        fn call(
            c: &mut Cache<u8>,
            key: RegistryKey,
            regex: &Arc<Regex<u8>>,
            held: &mut Option<Arc<Regex<u8>>>,
            held_key: &mut Option<RegistryKey>,
        ) -> bool {
            let held_at = held.as_ref().map_or(0, regex_addr);
            let lent = match exchange_in(c, key, held_at, *held_key, held) {
                Some(r) => {
                    *held = Some(r);
                    true
                }
                None => {
                    lend_op(c, key);
                    if let (Some(previous), Some(k)) = (held.take(), *held_key) {
                        let at = regex_addr(&previous);
                        give_back_op(c, previous, at, k);
                    }
                    *held = Some(Arc::clone(regex));
                    false
                }
            };
            *held_key = Some(key);
            lent
        }

        /// Passes over the working set before the one counted.
        const WARM_UP: usize = 3;

        /// For each span in `spans`, how many of `layouts` layouts (from
        /// `seed`, [`layout`]) of `n` patterns, used in turn by one match
        /// data, have a miss in the pass after [`WARM_UP`]. At `SPAN` the
        /// real cache runs each layout too, and must miss exactly where the
        /// model does.
        fn layouts_with_a_miss(
            n: usize,
            layouts: usize,
            seed: u64,
            spans: core::ops::RangeInclusive<usize>,
        ) -> Vec<(usize, usize)> {
            let regex = Arc::new(Regex::new(b"cache-sim", &CompileOptions::default()).unwrap());
            let epoch = seed | 1;
            let mut rng = Rng(seed);
            let mut missed: Vec<(usize, usize)> = spans.clone().map(|s| (s, 0)).collect();
            for _ in 0..layouts {
                let addrs = layout(&mut rng, n);
                for (span, count) in &mut missed {
                    let mut m = Model::new(*span);
                    for _ in 0..WARM_UP {
                        for &a in &addrs {
                            m.access(a);
                        }
                    }
                    let model: Vec<bool> = addrs.iter().map(|&a| m.access(a)).collect();
                    if model.contains(&false) {
                        *count += 1;
                    }
                    if *span == SPAN {
                        let keys = keys(&addrs, epoch, &regex);
                        let mut c = empty();
                        let (mut held, mut held_key) = (None, None);
                        for _ in 0..WARM_UP {
                            for k in &keys {
                                call(&mut c, *k, &regex, &mut held, &mut held_key);
                            }
                        }
                        let cache: Vec<bool> = keys
                            .iter()
                            .map(|k| call(&mut c, *k, &regex, &mut held, &mut held_key))
                            .collect();
                        assert_eq!(cache, model, "n {n}: the cache's hits against the model's");
                    }
                }
            }
            missed
        }

        // No layout of PHP's router's 60 patterns, or of 64, misses once
        // warm (a few thousand layouts; `span_simulation` runs 2,000,000).
        #[test]
        fn a_working_set_of_64_is_kept_at_random_addresses() {
            // Under Miri a few layouts still run the real cache's walks.
            let layouts = if cfg!(miri) { 4 } else { 2_000 };
            for n in [60, 64] {
                let got = layouts_with_a_miss(n, layouts, 0x5eed_0000 + n as u64, SPAN..=SPAN);
                assert_eq!(got, [(SPAN, 0)], "n {n}: layouts with a miss");
            }
        }

        // The simulation that `SPAN` rests on (`cargo test --release -p
        // cg-pcre2-capi --lib -- --ignored span_simulation --nocapture`).
        #[test]
        #[ignore = "a simulation: run with --release --ignored --nocapture"]
        fn span_simulation() {
            const LAYOUTS: usize = 2_000_000;
            for n in [60, 64] {
                let got = layouts_with_a_miss(n, LAYOUTS, 0x5eed_1000 + n as u64, SPAN - 2..=SPAN);
                for &(span, count) in &got {
                    println!("n {n} span {span}: layouts with a miss {count} of {LAYOUTS}");
                }
                assert_eq!(got.last(), Some(&(SPAN, 0)), "n {n}: layouts with a miss");
            }
        }

        // Blocks of one size from one allocator sit at a fixed stride: for
        // 60 or 64 of them, at every multiple of 16 bytes to 16 KiB and each
        // power of two from there to 1 MiB, from bases below 2^33 (a 32-bit
        // process's heap, or a non-PIE binary's) and above (PIE and mmap
        // heaps), no `SPAN` sets in a row are the own set of more keys than
        // they hold, and none of them misses once warm ([`Model`]).
        #[test]
        fn fixed_strides_spread_over_the_sets() {
            // Under Miri, three: the stride one round of the finalizer puts
            // in one set below 2^33, 4 KiB, and one round's worst at
            // 0x7f12_3456_7890.
            let strides: Vec<usize> = if cfg!(miri) {
                vec![752, 4096, 7168]
            } else {
                (16..=16 << 10)
                    .step_by(16)
                    .chain((15..=20).map(|b| 1 << b))
                    .collect()
            };
            let bases = [
                48u64,
                0x0804_c010,
                0x1_2345_6780,
                0x55d0_0000_1000 + 48,
                0xaaab_3c00_0010,
                0x7f12_3456_7890,
            ];
            let mut failed = Vec::new();
            let mut most = 0;
            for n in [60, 64] {
                for &stride in &strides {
                    // A 32-bit target has only the bases below 2^32.
                    for base in bases.into_iter().filter_map(|b| usize::try_from(b).ok()) {
                        let addrs: Vec<usize> = (0..n).map(|k| base + k * stride).collect();
                        let mut load = [0; SETS];
                        for &a in &addrs {
                            load[set_of(a)] += 1;
                        }
                        let worst = (0..SETS)
                            .map(|s| (0..SPAN).map(|d| load[(s + d) % SETS]).sum::<usize>())
                            .max()
                            .unwrap();
                        most = most.max(worst);
                        let mut m = Model::new(SPAN);
                        for _ in 0..WARM_UP {
                            for &a in &addrs {
                                m.access(a);
                            }
                        }
                        let misses = addrs.iter().filter(|&&a| !m.access(a)).count();
                        if worst > SPAN * WAYS || misses > 0 {
                            failed.push(format!(
                                "n {n} stride {stride} base {base:#x}: most in {SPAN} sets {worst}, misses {misses}"
                            ));
                        }
                    }
                }
            }
            println!("most keys in {SPAN} sets: {most}");
            assert!(
                failed.is_empty(),
                "layouts over {} keys in {SPAN} sets or with a miss: got = {} ({failed:#?}), wanted = 0",
                SPAN * WAYS,
                failed.len()
            );
        }
    }
}

/// The compiled patterns of bytewise copies, keyed by the copy's tail.
/// Bounded in entries and in bytes (the tails plus the patterns' compiled
/// size), least recently used out first; one cache per width.
mod cache {
    use super::*;

    verus! {

    /// At most this many patterns.
    pub(super) const MAX_ENTRIES: usize = 256;
    /// At most this many bytes of tails and compiled patterns; a pattern
    /// bigger than this on its own is recompiled on every use.
    pub(super) const MAX_BYTES: usize = 16 << 20;

    } // verus!

    /// The cache's map: tail bytes to entry.
    #[derive(Debug)]
    struct Map<U: Unit>(HashMap<Box<[u8]>, Slot<U>>);

    verus! {

    #[derive(Debug)]
    #[verifier::reject_recursive_types(U)]
    struct Slot<U: Unit> {
        regex: Arc<Regex<U>>,
        /// The tail's keyed hash, which a header must name to use it.
        hash: u64,
        cost: usize,
        used: u64,
    }

    // The map (std's `HashMap`, which this vstd build, without its `std`
    // feature, does not specify): verified code holds it as an opaque
    // value and reaches it only through the seams below.
    #[cfg(verus_keep_ghost)]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[verifier::reject_recursive_types(U)]
    #[allow(dead_code, missing_debug_implementations, private_interfaces)]
    pub struct ExMap<U: Unit>(Map<U>);

    #[derive(Debug)]
    #[verifier::reject_recursive_types(U)]
    pub(crate) struct Lru<U: Unit = u8> {
        map: Map<U>,
        clock: u64,
        bytes: usize,
    }

    /// Entries of the map.
    uninterp spec fn entries<U: Unit>(m: Map<U>) -> nat;

    /// The map has a key with these bytes.
    uninterp spec fn key_in<U: Unit>(m: Map<U>, key: Seq<u8>) -> bool;

    // The map operations. Trusted (verus/theorems/CE5.md, S-ce10):
    // `HashMap`'s, on boxed byte-slice keys, which vstd's map model does
    // not cover; each states only what the eviction loop relies on.

    /// The entry under `tail`, its last use set to `clock`: its pattern
    /// and tail hash (`map.get_mut(tail)`).
    ///
    /// Trusted (S-ce10).
    #[verifier::external_body]
    #[inline(always)]
    fn touch<U: Unit>(map: &mut Map<U>, tail: &[u8], clock: u64) -> (r: Option<(Arc<Regex<U>>, u64)>)
        ensures
            entries(*final(map)) == entries(*old(map)),
    {
        let slot = map.0.get_mut(tail)?;
        slot.used = clock;
        Some((Arc::clone(&slot.regex), slot.hash))
    }

    /// `map.len()`.
    ///
    /// Trusted (S-ce10).
    #[verifier::external_body]
    #[inline(always)]
    fn len<U: Unit>(map: &Map<U>) -> (r: usize)
        ensures
            r == entries(*map),
    {
        map.0.len()
    }

    /// `map.contains_key(tail)`.
    ///
    /// Trusted (S-ce10).
    #[verifier::external_body]
    #[inline(always)]
    fn contains<U: Unit>(map: &Map<U>, tail: &[u8]) -> (r: bool)
        ensures
            r == key_in(*map, tail@),
    {
        map.0.contains_key(tail)
    }

    /// `map.try_reserve(1).is_ok()`.
    ///
    /// Trusted (S-ce10).
    #[verifier::external_body]
    #[inline(always)]
    fn reserve_one<U: Unit>(map: &mut Map<U>) -> (r: bool)
        ensures
            entries(*final(map)) == entries(*old(map)),
            forall|k: Seq<u8>| key_in(*final(map), k) == key_in(*old(map), k),
    {
        map.0.try_reserve(1).is_ok()
    }

    /// Removes the least recently used entry and returns it: `None` only
    /// for an empty map. The entry is found by its last use and taken out
    /// in place (`extract_if`), so the eviction allocates nothing, as
    /// design 5.3 rule 7 asks of a path whose sizes the input sets (a key
    /// is a pattern's tail).
    ///
    /// Trusted (S-ce10).
    #[verifier::external_body]
    #[inline(always)]
    fn remove_oldest<U: Unit>(map: &mut Map<U>) -> (r: Option<Slot<U>>)
        ensures
            r is None ==> entries(*old(map)) == 0 && entries(*final(map)) == 0,
            r is Some ==> entries(*final(map)) + 1 == entries(*old(map)),
            forall|k: Seq<u8>| key_in(*final(map), k) ==> key_in(*old(map), k),
    {
        let oldest = map.0.values().map(|s| s.used).min()?;
        map.0.extract_if(|_, s| s.used == oldest).next().map(|(_, s)| s)
    }

    /// Adds an entry under a key the map does not have
    /// (`map.insert(key, slot)`).
    ///
    /// Trusted (S-ce10).
    #[verifier::external_body]
    #[inline(always)]
    fn insert_new<U: Unit>(map: &mut Map<U>, key: Box<[u8]>, slot: Slot<U>)
        requires
            !key_in(*old(map), key@),
        ensures
            entries(*final(map)) == entries(*old(map)) + 1,
    {
        map.0.insert(key, slot);
    }

    impl<U: Unit> Lru<U> {
        /// Patterns cached.
        pub(super) closed spec fn entries(self) -> nat {
            entries(self.map)
        }
    }

    impl<U: Unit> Lru<U> {
        /// The pattern cached under `tail` and its tail hash, which now
        /// counts as the most recently used.
        pub(super) fn get(&mut self, tail: &[u8]) -> Option<(Arc<Regex<U>>, u64)> {
            self.clock = self.clock.wrapping_add(1);
            touch(&mut self.map, tail, self.clock)
        }

        /// Adds `regex` under `tail`, evicting the least recently used
        /// entries to stay within the bounds. Nothing is added if it alone
        /// exceeds them or memory runs out. A cache within the entry bound
        /// stays within it, and the eviction ends.
        pub(super) fn insert(&mut self, tail: &[u8], hash: u64, regex: &Arc<Regex<U>>)
            ensures
                old(self).entries() <= MAX_ENTRIES ==> final(self).entries() <= MAX_ENTRIES,
        {
            let cost = tail.len().saturating_add(regex.info_current().size);
            if cost > MAX_BYTES || contains(&self.map, tail) {
                return;
            }
            let mut key = Vec::new();
            if object::vec_try_reserve(&mut key, tail.len()).is_err() || !reserve_one(&mut self.map) {
                return;
            }
            object::vec_extend(&mut key, tail);
            let ghost start = entries(self.map);
            while len(&self.map) >= MAX_ENTRIES || self.bytes.saturating_add(cost) > MAX_BYTES
                invariant
                    entries(self.map) <= start,
                    !key_in(self.map, tail@),
                    key@ == tail@,
                ensures
                    entries(self.map) < MAX_ENTRIES,
                    !key_in(self.map, tail@),
                    key@ == tail@,
                decreases entries(self.map),
            {
                let Some(s) = remove_oldest(&mut self.map) else {
                    break;
                };
                self.bytes = self.bytes.saturating_sub(s.cost);
            }
            let Some(key) = object::boxed(key) else {
                return;
            };
            self.clock = self.clock.wrapping_add(1);
            self.bytes = self.bytes.saturating_add(cost);
            insert_new(
                &mut self.map,
                key,
                Slot { regex: Arc::clone(regex), hash, cost, used: self.clock },
            );
        }
    }

    impl<U: Unit> Default for Lru<U> {
        fn default() -> Self {
            Lru {
                map: Map::default(),
                clock: 0,
                bytes: 0,
            }
        }
    }

    } // verus!

    impl<U: Unit> Default for Map<U> {
        fn default() -> Self {
            Map(HashMap::new())
        }
    }

    impl<U: Unit> Lru<U> {
        /// (entries, bytes), for tests.
        #[cfg(test)]
        pub(super) fn usage(&self) -> (usize, usize) {
            (self.map.0.len(), self.bytes)
        }
    }

    verus! {

    /// The cache, or with `invalid` the cache of the copies'
    /// `PCRE2_MATCH_INVALID_UTF` patterns, under its lock.
    pub(super) fn lock<U: Unit>(invalid: bool) -> MutexGuard<'static, Lru<U>> {
        let tables = U::code_tables();
        if invalid {
            mutex_lock(&tables.invalid)
        } else {
            mutex_lock(&tables.cache)
        }
    }

    } // verus!
}

verus! {

/// Upstream's `ERR0`: the "no error" code `pcre2_compile` stores first.
const NO_ERROR: c_int = cg_pcre2::COMPILE_ERROR_BASE;

/// The allocator of the object at `p` over its token (the compile
/// context, for `pcre2_compile`): the default one for NULL, or
/// `get_opt_in`'s error (`PCRE2_ERROR_BADMAGIC` for a foreign pointer).
fn memctl_or_default<T: Object>(p: *const T, Tracked(obj): Tracked<&object::CObj<T>>) -> (r: Result<
    Memctl,
    c_int,
>)
    requires
        obj.ptr() == p as *mut T,
{
    match object::get_opt_in(p, Tracked(obj)) {
        Ok(Some(o)) => Ok(o.memctl()),
        Ok(None) => Ok(context::DEFAULT_MEMCTL),
        Err(code) => Err(code),
    }
}

/// Compiles the pattern slice `pat` and makes its code object: an error's
/// offset is at most the pattern's length (EO1, from `Regex::new`), and a
/// failed code object allocation is `PCRE2_ERROR_HEAP_FAILED` at offset 0.
fn compile_slice<U: Unit>(pat: &[U], options: &cg_pcre2::CompileOptions, memctl: Memctl) -> (r: Result<
    *mut Code<U>,
    CompileError,
>)
    ensures
        r matches Err(e) ==> e.offset <= pat@.len(),
{
    compile_cached(pat, options, memctl)
}

/// `PCRE2_ERROR_HEAP_FAILED` at offset 0: the code object could not be
/// made.
fn heap_failed() -> (r: CompileError)
    ensures
        r.offset == 0,
{
    CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }
}

/// Compiles `pat` with `options` into a code object from `memctl`, as
/// without the compile cache.
fn compile_uncached<U: Unit>(pat: &[U], options: &cg_pcre2::CompileOptions, memctl: Memctl) -> (r: Result<
    *mut Code<U>,
    CompileError,
>)
    ensures
        r matches Err(e) ==> e.offset <= pat@.len(),
{
    let regex = Regex::<U>::new(pat, options)?;
    match create(Arc::new(regex), memctl) {
        Ok(c) => Ok(c),
        Err(_) => Err(heap_failed()),
    }
}

/// A code object around a cached pattern and its tail ([`create_from`]).
/// The tail's lengths are checked against [`build_tail`]'s `ensures`
/// first: a cached tail always meets them, and one that did not would be
/// built again ([`create`]).
fn create_shared<U: Unit>(regex: Arc<Regex<U>>, parts: &(Vec<u8>, usize, usize, usize), memctl: Memctl) -> (r: Result<
    *mut Code<U>,
    CompileError,
>)
    ensures
        r matches Err(e) ==> e.offset == 0,
{
    let shaped = match parts.1.checked_add(parts.2) {
        Some(n) => match n.checked_add(parts.3) {
            Some(m) => m == parts.0.len() && (parts.2 == 0 || parts.2 == BITMAP_LEN),
            None => false,
        },
        None => false,
    };
    let made = if shaped {
        create_from(regex, parts, memctl, 0)
    } else {
        create(regex, memctl)
    };
    match made {
        Ok(c) => Ok(c),
        Err(_) => Err(heap_failed()),
    }
}

/// Compiles `pat` with `options` into a code object from `memctl`, through
/// the compile cache ([`compiled`], verus/theorems/CK1.md). A hit shares
/// the cached pattern. A compile seen before is recorded when the cache
/// has room; one not seen before is only noted, and compiles as it would
/// without the cache. An error's offset is within the pattern, as
/// `Regex::new`'s.
pub(crate) fn compile_cached<U: Unit>(pat: &[U], options: &cg_pcre2::CompileOptions, memctl: Memctl) -> (r: Result<
    *mut Code<U>,
    CompileError,
>)
    ensures
        r matches Err(e) ==> e.offset <= pat@.len(),
{
    let key = match compiled::key(pat, options) {
        Some(k) => k,
        None => return compile_uncached(pat, options, memctl),
    };
    // This thread's front first: no lock (#1334).
    let era = match local::front_visit(key, pat, options, memctl, None, None) {
        (Some(Ok(c)), _) => return Ok(c),
        (Some(Err(e)), _) => return Err(e),
        (None, era) => era,
    };
    match compiled::probe(key, pat, options) {
        compiled::Probe::Hit(regex, parts) => {
            let _ = local::front_visit(key, pat, options, memctl, Some(era), Some((&regex, &parts)));
            create_shared(regex, &parts, memctl)
        },
        compiled::Probe::Unseen => compile_uncached(pat, options, memctl),
        compiled::Probe::Seen => {
            let regex = Arc::new(Regex::<U>::new(pat, options)?);
            let parts = match build_tail(&regex) {
                Ok(p) => Arc::new(p),
                Err(_) => return Err(heap_failed()),
            };
            // A compile that raced this one may have recorded the same inputs
            // first: share its pattern, and drop this one.
            match compiled::insert(key, options, &regex, &parts) {
                Some((held, held_parts)) => create_shared(held, &held_parts, memctl),
                None => match create_from(regex, &parts, memctl, 0) {
                    Ok(c) => Ok(c),
                    Err(_) => Err(heap_failed()),
                },
            }
        },
    }
}

/// A compile context error, at offset 0.
fn context_error(code: c_int) -> (r: CompileError)
    ensures
        r.code == code && r.offset == 0,
{
    CompileError { code, offset: 0 }
}

/// Reads the compile context, builds the pattern slice and compiles it,
/// after the NULL checks, over the pattern's token. An error's offset is
/// at most the pattern's length: `length` when it is given, and the
/// units before the zero unit for `PCRE2_ZERO_TERMINATED` (the slice
/// [`compile_slice`] compiles).
///
/// # Safety
///
/// As the `pcre2_compile` exports, with `pattern` non-NULL or `length` 0;
/// `p` is the token of the pattern at `pattern` ([`object::c_subject`]'s
/// contract), and `c` the compile context's ([`object::c_object`]'s).
unsafe fn compile_pattern_in<U: Unit>(
    pattern: *const U,
    length: Pcre2Size,
    options: u32,
    ccontext: *const CompileContext<U>,
    Tracked(p): Tracked<&object::CSubject<U>>,
    Tracked(c): Tracked<&object::CObj<CompileContext<U>>>,
) -> (r: Result<*mut Code<U>, CompileError>)
    requires
        c.ptr() == ccontext as *mut CompileContext<U>,
        p.ptr() == pattern,
        p.len() == length,
        pattern@.addr != 0 || length == 0,
    ensures
        r matches Err(e) ==> (length != PCRE2_UNSET ==> e.offset <= length),
{
    let memctl = match memctl_or_default(ccontext, Tracked(c)) {
        Ok(m) => m,
        Err(code) => return Err(context_error(code)),
    };
    let options = match context::compile_options_in(ccontext, options, Tracked(c)) {
        Ok(o) => o,
        Err(code) => return Err(context_error(code)),
    };
    // Upstream checks the option words before it measures the pattern.
    options.check_bits()?;
    let pat: &[U] = if pattern.is_null() {
        &[]
    } else if length == PCRE2_UNSET {
        // SAFETY: with PCRE2_ZERO_TERMINATED the token's contract gives a
        // string ending in a zero unit (not NULL here).
        unsafe { object::c_subject_units(pattern, Tracked(p)) }
    } else if width::byte_len::<U>(length).is_none() {
        // No buffer is that long; upstream would read past the end.
        return Err(CompileError { code: codes::ERROR_PATTERN_STRING_TOO_LONG, offset: 0 });
    } else {
        // SAFETY: the token's contract gives `length` readable, aligned
        // units at `pattern` (not NULL here), and their size is at most
        // isize::MAX bytes (checked just above).
        unsafe { object::c_subject_slice(pattern, length, Tracked(p)) }
    };
    compile_slice(pat, &options, memctl)
}

/// The body of `pcre2_compile`.
///
/// # Safety
///
/// As the exports below.
unsafe fn compile<U: Unit>(
    pattern: *const U,
    length: Pcre2Size,
    options: u32,
    errorcode: *mut c_int,
    erroroffset: *mut Pcre2Size,
    ccontext: *mut CompileContext<U>,
) -> *mut Code<U> {
    guard(ptr::null_mut(), || {
        // SAFETY: the caller contract is c_where's: NULL or a writable int.
        let code_tok = unsafe { object::c_where(errorcode) };
        // SAFETY: the caller contract is c_where's: NULL or a writable
        // PCRE2_SIZE.
        let offset_tok = unsafe { object::c_where(erroroffset) };
        // SAFETY: the caller contract is c_subject's.
        let p = unsafe { object::c_subject(pattern, length) };
        // SAFETY: the caller contract is c_object's: NULL or a live compile
        // context.
        let c = unsafe { object::c_object(ccontext.cast_const()) };
        // SAFETY: the tokens are these arguments'.
        unsafe { compile_in(pattern, length, options, errorcode, erroroffset, ccontext, code_tok, offset_tok, p, c) }
    })
}

/// [`compile`]'s body over its tokens: upstream's NULL checks, then the
/// compile under its own panic guard, then `*errorcode` and
/// `*erroroffset`, the offset at most the pattern's length when the
/// length is given ([`compile_pattern_in`]).
///
/// # Safety
///
/// As [`compile`]; the tokens are its arguments'.
#[allow(clippy::too_many_arguments)]
unsafe fn compile_in<U: Unit>(
    pattern: *const U,
    length: Pcre2Size,
    options: u32,
    errorcode: *mut c_int,
    erroroffset: *mut Pcre2Size,
    ccontext: *mut CompileContext<U>,
    Tracked(code_tok): Tracked<&object::CWhere>,
    Tracked(offset_tok): Tracked<&object::CWhere>,
    Tracked(p): Tracked<&object::CSubject<U>>,
    Tracked(c): Tracked<&object::CObj<CompileContext<U>>>,
) -> *mut Code<U>
    requires
        c.ptr() == ccontext,
        code_tok.addr() == errorcode@.addr,
        offset_tok.addr() == erroroffset@.addr,
        p.ptr() == pattern,
        p.len() == length,
{
    if errorcode.is_null() {
        if !erroroffset.is_null() {
            // SAFETY: the token's contract: non-NULL and writable.
            unsafe { object::where_write(erroroffset, 0, Tracked(offset_tok)) };
        }
        return ptr::null_mut();
    }
    if erroroffset.is_null() {
        // SAFETY: the token's contract: non-NULL and writable.
        unsafe { object::where_write(errorcode, codes::ERROR_NULL_ERROROFFSET, Tracked(code_tok)) };
        return ptr::null_mut();
    }
    let result = if pattern.is_null() && length != 0 {
        Err(CompileError { code: codes::ERROR_NULL_PATTERN, offset: 0 })
    } else {
        let internal = Err(CompileError { code: codes::ERROR_INTERNAL, offset: 0 });
        let cx = ccontext.cast_const();
        guard(
            internal,
            || -> (r: Result<*mut Code<U>, CompileError>)
                requires
                    c.ptr() == cx as *mut CompileContext<U>,
                    p.ptr() == pattern,
                    p.len() == length,
                    pattern@.addr != 0 || length == 0,
                ensures
                    r matches Err(e) ==> (length != PCRE2_UNSET ==> e.offset <= length),
                // SAFETY: caller contract above; `pattern` is non-NULL or
                // `length` is 0 (checked just above).
                { unsafe { compile_pattern_in(pattern, length, options, cx, Tracked(p), Tracked(c)) } },
        )
    };
    let (code, offset, re) = match result {
        Ok(re) => (NO_ERROR, 0, re),
        Err(e) => (e.code, e.offset, ptr::null_mut()),
    };
    // EO1: the offset C reads back is at most the pattern's length.
    assert(length != PCRE2_UNSET ==> offset <= length);
    // SAFETY: both tokens' pointers were checked non-NULL above.
    unsafe { object::where_write(errorcode, code, Tracked(code_tok)) };
    // SAFETY: as above.
    unsafe { object::where_write(erroroffset, offset, Tracked(offset_tok)) };
    re
}

} // verus!
verus! {

/// [`c_code`], owned: the caller hands the code object over to be freed.
///
/// `pcre2_code_free`'s caller contract (verus/theorems/CE5.md, S-ce9), as
/// its token from [`object::c_mint`]. Only an `extern "C"` body calls it,
/// once, with its own argument.
///
/// # Safety
///
/// As [`c_code`], and the caller does not use `p` again and no other
/// thread is using it.
#[inline(always)]
unsafe fn c_code_owned<U>(p: *mut Code<U>) -> (r: Tracked<CCode<U>>)
    ensures
        r@.ptr() == p as *const Code<U>,
{
    // SAFETY: the caller contract above.
    unsafe { object::c_mint(p as *const Code<U>) }
}

/// Overwrites the magic word of the live code object at `p` with
/// [`DEAD_MAGIC`], using up its owned token, and gives the block's token
/// to free it with.
///
/// Trusted (verus/theorems/CE5.md, S-ce9): the magic word is the
/// header's first field, inside the block the owned token hands over;
/// the block came from the allocator its header names (`create` wrote
/// it, or a validated bytewise copy carries the original's, as upstream
/// frees one), which is `CDealloc`'s premise.
///
/// # Safety
///
/// `tok` is `p`'s owned token ([`c_code_owned`]'s contract), and the
/// block is freed to the allocator its header names.
#[verifier::external_body]
#[inline(always)]
#[allow(unused_variables)]
unsafe fn kill_code<U>(p: *mut Code<U>, Tracked(tok): Tracked<CCode<U>>) -> (r: Tracked<CDealloc>)
    requires
        tok.ptr() == p as *const Code<U>,
        tok.is_live(),
    ensures
        r@.ptr() == p as *mut c_void,
{
    // SAFETY: `p` is a live code object block (its token): non-NULL,
    // aligned, its first 8 bytes the magic word, and C hands it over.
    unsafe { p.cast::<u64>().write(DEAD_MAGIC) };
    Tracked::assume_new()
}

/// [`registry::remove`]: the original's pattern if `p` is registered
/// with tail hash `hash`.
#[inline(always)]
fn unregister<U: Unit>(p: *const Code<U>, hash: u64) -> Option<Arc<Regex<U>>> {
    registry::remove::<U>(p.addr(), hash)
}

/// `pcre2_code_free` after the token: NULL and a pointer without the
/// code magic word of the width are ignored; the original releases its
/// compiled pattern; a corrupt copy is left alone, as a foreign pointer
/// is (its allocator cannot be trusted).
///
/// # Safety
///
/// `tok` is `code`'s owned token ([`c_code_owned`]'s contract).
unsafe fn code_free_in<U: Unit>(code: *mut Code<U>, Tracked(tok): Tracked<CCode<U>>)
    requires
        tok.ptr() == code as *const Code<U>,
{
    let p = code as *const Code<U>;
    let Ok(header) = header_in(p, Tracked(&tok)) else {
        return;
    };
    let memctl = header_memctl(header);
    let hash = lens(header).tail_hash;
    // A lazy decode's original that was never used (LD1), its header
    // checked, is an original, as a registered one is, but in no registry.
    let pending = pending_original(p, header);
    let original = if pending {
        None
    } else {
        unregister::<U>(p, hash)
    };
    if !pending && original.is_none() && validate_in(header).is_err() {
        return;
    }
    // SAFETY: `tok` is `code`'s owned token, live (header_in), and the
    // block goes to the allocator its header names.
    let dl = unsafe { kill_code(code, Tracked(tok)) };
    // SAFETY: `dl` is the block's token, from `kill_code`.
    unsafe { memctl.dealloc_c(code as *mut c_void, dl) };
    // `original`, the pattern, is released here, after the block.
}

/// The body of `pcre2_code_free` ([`code_free_in`]).
///
/// # Safety
///
/// As the exports below.
unsafe fn code_free<U: Unit>(code: *mut Code<U>) {
    guard((), || {
        // SAFETY: the exports' contract (NULL or a code object from this
        // library that no other thread is using, not used again) is
        // c_code_owned's.
        let tok = unsafe { c_code_owned(code) };
        // SAFETY: `tok` is `code`'s owned token.
        unsafe { code_free_in(code, tok) }
    })
}

} // verus!

verus! {

/// `pcre2_code_copy` after the token: the copy is a new original that
/// shares the immutable `Regex`, and its block comes from the original's
/// allocator, as upstream. It records no JIT mode, as upstream's copy has
/// no JIT code, but keeps the record that `pcre2_jit_compile` set
/// `PCRE2_MATCH_INVALID_UTF`, as upstream's keeps the option. NULL for
/// NULL, a pointer that does not resolve, or an allocator failure.
fn code_copy_in<U: Unit>(code: *const Code<U>, Tracked(tok): Tracked<&CCode<U>>) -> (r: *mut Code<U>)
    requires
        tok.ptr() == code,
    ensures
        !tok.is_live() ==> r@.addr == 0,
        r@.addr != 0 ==> r@.addr as int % vstd::layout::align_of::<Code<U>>() as int == 0,
{
    match resolve_in(code, Tracked(tok)) {
        Ok(c) => match create_with(
            Arc::clone(c.regex()),
            c.memctl(),
            header_modes(c.header()) & (crate::jit::JIT_INVALID_UTF | crate::jit::ARG_NO_UTF),
        ) {
            Ok(p) => p,
            Err(_) => ptr::null_mut(),
        },
        Err(_) => ptr::null_mut(),
    }
}

/// The body of `pcre2_code_copy` and `pcre2_code_copy_with_tables`
/// ([`code_copy_in`]).
///
/// # Safety
///
/// As the exports below.
unsafe fn code_copy<U: Unit>(code: *const Code<U>) -> *mut Code<U> {
    guard(ptr::null_mut(), || {
        // SAFETY: the exports' contract (NULL or a live code object from
        // this library) is c_code's.
        let tok = unsafe { c_code(code) };
        code_copy_in(code, tok)
    })
}

} // verus!

width::exports! {
    /// `pcre2_code *pcre2_compile(PCRE2_SPTR pattern, PCRE2_SIZE length, uint32_t options,
    ///   int *errorcode, PCRE2_SIZE *erroroffset, pcre2_compile_context *ccontext)`
    ///
    /// Upstream's argument checks, in its order: NULL `errorcode` (NULL
    /// returned, `*erroroffset` zeroed if given), NULL `erroroffset`
    /// (`PCRE2_ERROR_NULL_ERROROFFSET`), NULL `pattern` with a non-zero
    /// length (`PCRE2_ERROR_NULL_PATTERN`; NULL with length 0 is the empty
    /// pattern), then the compile context (a pointer without its magic word,
    /// or one of another width, is `PCRE2_ERROR_BADMAGIC`; upstream would
    /// read it), undefined option bits, then the pattern itself. The length
    /// is in code units, and `PCRE2_ZERO_TERMINATED` stops at the first
    /// zero unit; a length no buffer can have (above `isize::MAX` bytes) is
    /// error 188. On success `*errorcode` is 100 ("no error") and
    /// `*erroroffset` 0. If the context's allocator fails for the code
    /// block the error is 121 (`PCRE2_ERROR_HEAP_FAILED`). A panic is
    /// reported as `PCRE2_ERROR_INTERNAL`.
    ///
    /// # Safety
    ///
    /// `pattern` points to `length` aligned code units, or to a string
    /// ending in a zero unit when `length` is `PCRE2_ZERO_TERMINATED`;
    /// `errorcode` and `erroroffset` are NULL or writable; `ccontext` is
    /// NULL or a live compile context from this library.
    fn compile [pcre2_compile_8, pcre2_compile_16, pcre2_compile_32] (
        pattern: *const U,
        length: Pcre2Size,
        options: u32,
        errorcode: *mut c_int,
        erroroffset: *mut Pcre2Size,
        ccontext: *mut CompileContext<U>,
    ) -> *mut Code<U>;

    /// `void pcre2_code_free(pcre2_code *code)`
    ///
    /// NULL is accepted, as upstream; a pointer without the code magic word
    /// of the width (foreign, freed, or of another width) is ignored rather
    /// than freed. The original releases its compiled pattern; a bytewise
    /// copy (whose header passes the check) goes back to the allocator its
    /// header names, as upstream frees one, and a corrupt copy is ignored.
    ///
    /// # Safety
    ///
    /// `code` is NULL or a code object from this library (or a bytewise
    /// copy of all `PCRE2_INFO_SIZE` bytes of one) that no other thread is
    /// using.
    fn code_free [pcre2_code_free_8, pcre2_code_free_16, pcre2_code_free_32]
        (code: *mut Code<U>);

    /// `pcre2_code *pcre2_code_copy(const pcre2_code *code)`
    ///
    /// NULL (and a pointer without the code magic word of the width, or a
    /// corrupt bytewise copy) gives NULL, as does an allocator failure.
    ///
    /// # Safety
    ///
    /// `code` is NULL or a live code object from this library.
    fn code_copy [pcre2_code_copy_8, pcre2_code_copy_16, pcre2_code_copy_32]
        (code: *const Code<U>) -> *mut Code<U>;

    /// `pcre2_code *pcre2_code_copy_with_tables(const pcre2_code *code)`
    ///
    /// The same as `pcre2_code_copy`: the character tables are an owned,
    /// immutable copy inside the `Regex`, so sharing them is
    /// indistinguishable from upstream's separate copy.
    ///
    /// # Safety
    ///
    /// `code` is NULL or a live code object from this library.
    fn code_copy [
        pcre2_code_copy_with_tables_8,
        pcre2_code_copy_with_tables_16,
        pcre2_code_copy_with_tables_32
    ] (code: *const Code<U>) -> *mut Code<U>;
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
pub(crate) mod tests {
    use super::*;
    use crate::context::{
        pcre2_compile_context_create_8, pcre2_compile_context_free_8,
        pcre2_set_compile_extra_options_8, pcre2_set_max_pattern_length_8,
    };
    use crate::object::tests::{Counts, counting};
    use cg_pcre2::CompileOptions;
    use core::ffi::c_void;
    use core::sync::atomic::Ordering;

    fn compile_rc(pattern: *const u8, length: usize, options: u32) -> (*mut Code, c_int, usize) {
        compile_cx(pattern, length, options, ptr::null_mut())
    }

    fn compile_cx(
        pattern: *const u8,
        length: usize,
        options: u32,
        ccontext: *mut CompileContext,
    ) -> (*mut Code, c_int, usize) {
        let (mut code, mut off) = (-7, 99usize);
        // SAFETY: `pattern` is valid for `length` (or NULL), the
        // out-parameters are valid, and `ccontext` is NULL or live.
        let re = unsafe {
            pcre2_compile_8(
                pattern,
                length,
                options,
                &raw mut code,
                &raw mut off,
                ccontext,
            )
        };
        (re, code, off)
    }

    // EO1: an error's offset is at most the pattern's length, for a given
    // length and for a zero-terminated pattern, including errors at the
    // very end of the pattern and in its last, truncated UTF-8 character.
    #[test]
    fn compile_error_offsets_stay_within_the_pattern() {
        let utf = cg_pcre2::options::UTF;
        let no_check = cg_pcre2::options::NO_UTF_CHECK;
        for (pattern, options) in [
            (&b"("[..], 0),
            (b"\\", 0),
            (b"[a", 0),
            (b"(?<n", 0),
            (b"a\\x{", 0),
            (b"a\\o{", 0),
            (b"a\\N{U+", cg_pcre2::options::UTF),
            (b"(?(VERSION=1", 0),
            (b"(*LIMIT_HEAP=", 0),
            (b"(?C\"x", 0),
            (b"a{2,1}", 0),
            (b"(?<=a+)b", 0),
            (b"ab\xc3", utf),
            (b"ab\xc3", utf | no_check),
            (b"(\xe2\x82", utf | no_check),
        ] {
            let mut terminated = pattern.to_vec();
            terminated.push(0);
            for length in [pattern.len(), PCRE2_UNSET] {
                let (re, code, off) = compile_rc(terminated.as_ptr(), length, options);
                if re.is_null() {
                    assert_ne!(code, NO_ERROR, "{pattern:?}");
                    assert!(off <= pattern.len(), "{pattern:?}: offset {off}");
                } else {
                    // An unchecked invalid pattern may compile (design 5.3).
                    assert_eq!(options & no_check, no_check, "{pattern:?}");
                    // SAFETY: a code object from pcre2_compile_8, freed once.
                    unsafe { pcre2_code_free_8(re) };
                }
            }
        }
    }

    // The compile context reaches the engine: its extra options and its
    // pattern length limit are checked there with upstream's codes.
    #[test]
    fn compile_reads_the_compile_context() {
        // SAFETY: the context is live until freed.
        unsafe {
            let cc = pcre2_compile_context_create_8(ptr::null_mut());
            let (re, code, _) = compile_cx(b"abcd".as_ptr(), 4, 0, cc);
            assert_eq!(code, NO_ERROR);
            pcre2_code_free_8(re);
            assert_eq!(pcre2_set_max_pattern_length_8(cc, 3), 0);
            let (re, code, off) = compile_cx(b"abcd".as_ptr(), 4, 0, cc);
            assert!(re.is_null());
            assert_eq!((code, off), (codes::ERROR_PATTERN_STRING_TOO_LONG, 0));
            let (_, code, _) = compile_cx(c"abcd".as_ptr().cast(), PCRE2_UNSET, 0, cc);
            assert_eq!(code, codes::ERROR_PATTERN_STRING_TOO_LONG);
            let (re, code, _) = compile_cx(b"abc".as_ptr(), 3, 0, cc);
            assert_eq!(code, NO_ERROR);
            pcre2_code_free_8(re);
            assert_eq!(pcre2_set_compile_extra_options_8(cc, 0x8000_0000), 0);
            let (_, code, _) = compile_cx(b"abc".as_ptr(), 3, 0, cc);
            assert_eq!(code, codes::ERROR_BAD_OPTIONS);
            let extra = cg_pcre2::options::EXTRA_ALT_BSUX;
            assert_eq!(pcre2_set_compile_extra_options_8(cc, extra), 0);
            let (_, code, _) = compile_cx(b"abc".as_ptr(), 3, cg_pcre2::options::LITERAL, cc);
            assert_eq!(code, codes::ERROR_BAD_LITERAL_OPTIONS);
            pcre2_compile_context_free_8(cc);
        }
    }

    // Negative: a foreign compile context is refused before the options
    // and the pattern are looked at.
    #[test]
    fn compile_refuses_a_foreign_context() {
        // A code object passed as the compile context.
        let other = Code::raw_for_tests(test_regex());
        let (re, code, off) = compile_cx(b"a".as_ptr(), 1, 0x1000_0000, other.cast());
        assert!(re.is_null());
        assert_eq!((code, off), (codes::ERROR_BADMAGIC, 0));
        // NULL pattern is still checked first.
        let (_, code, _) = compile_cx(ptr::null(), 1, 0, other.cast());
        assert_eq!(code, codes::ERROR_NULL_PATTERN);
        // SAFETY: `other` is live and not used again.
        unsafe { pcre2_code_free_8(other) };
    }

    // A copy's block comes from the original's allocator, and every block
    // goes back to it.
    #[test]
    fn copy_uses_the_original_allocator() {
        let counts = Counts::default();
        let original = Code::raw_with_memctl(test_regex(), counting(&counts));
        // SAFETY: the code objects are live until freed.
        unsafe {
            let a = pcre2_code_copy_8(original);
            let b = pcre2_code_copy_with_tables_8(a);
            assert!(!a.is_null() && !b.is_null());
            assert_eq!(counts.mallocs.get(), 3);
            pcre2_code_free_8(original);
            pcre2_code_free_8(a);
            counts.fail.set(true);
            assert!(pcre2_code_copy_8(b).is_null());
            counts.fail.set(false);
            pcre2_code_free_8(b);
        }
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (3, 3));
    }

    #[test]
    fn compile_succeeds() {
        for (pat, len, captures) in [
            (&b"(a)+"[..], 4, 1),
            (b"a+b\0", PCRE2_UNSET, 0),
            (b"", 0, 0),
        ] {
            let (re, code, off) = compile_rc(pat.as_ptr(), len, 0);
            assert!(!re.is_null());
            assert_eq!((code, off), (NO_ERROR, 0));
            // SAFETY: `re` is a live code object, freed once after the
            // match data made from it.
            unsafe {
                use crate::matching::{
                    pcre2_get_ovector_count_8, pcre2_match_data_create_from_pattern_8,
                    pcre2_match_data_free_8,
                };
                let md = pcre2_match_data_create_from_pattern_8(re, ptr::null_mut());
                assert_eq!(pcre2_get_ovector_count_8(md), captures + 1);
                pcre2_match_data_free_8(md);
                pcre2_code_free_8(re);
            }
        }
        // NULL with length 0 is the empty pattern.
        let (re, code, _) = compile_rc(ptr::null(), 0, 0);
        assert!(!re.is_null());
        assert_eq!(code, NO_ERROR);
        // SAFETY: `re` is a live code object, freed once.
        unsafe { pcre2_code_free_8(re) };
        // Script runs compile (#107).
        let (re, code, _) = compile_rc(b"a(*sr:b)".as_ptr(), 8, 0);
        assert!(!re.is_null());
        assert_eq!(code, NO_ERROR);
        // SAFETY: `re` is a live code object, freed once.
        unsafe { pcre2_code_free_8(re) };
    }

    // Negative: upstream's NULL rules and option checks, each before the
    // pattern is read.
    #[test]
    fn compile_rejects_bad_arguments() {
        let (re, code, off) = compile_rc(ptr::null(), 5, 0);
        assert!(re.is_null());
        assert_eq!((code, off), (codes::ERROR_NULL_PATTERN, 0));
        // NULL pattern is checked before the options, as upstream.
        let (_, code, _) = compile_rc(ptr::null(), 5, 0x1000_0000);
        assert_eq!(code, codes::ERROR_NULL_PATTERN);
        let (re, code, off) = compile_rc(b"a".as_ptr(), 1, 0x1000_0000);
        assert!(re.is_null());
        assert_eq!((code, off), (codes::ERROR_BAD_OPTIONS, 0));
        let (_, code, _) = compile_rc(b"a".as_ptr(), 1, cg_pcre2::options::LITERAL | 0x80);
        assert_eq!(code, codes::ERROR_BAD_LITERAL_OPTIONS);
        // A length no buffer can have is refused without reading.
        let (re, code, _) = compile_rc(b"a".as_ptr(), PCRE2_UNSET - 1, 0);
        assert!(re.is_null());
        assert_eq!(code, codes::ERROR_PATTERN_STRING_TOO_LONG);

        let mut code = -7;
        // SAFETY: NULL erroroffset is refused before the pattern is read.
        let re = unsafe {
            pcre2_compile_8(
                b"a".as_ptr(),
                1,
                0,
                &raw mut code,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        };
        assert!(re.is_null());
        assert_eq!(code, codes::ERROR_NULL_ERROROFFSET);

        let mut off = 99usize;
        // SAFETY: NULL errorcode: only erroroffset is written.
        let re = unsafe {
            pcre2_compile_8(
                b"a".as_ptr(),
                1,
                0,
                ptr::null_mut(),
                &raw mut off,
                ptr::null_mut(),
            )
        };
        assert!(re.is_null());
        assert_eq!(off, 0);
        // SAFETY: both NULL: nothing is written or read.
        let re = unsafe {
            pcre2_compile_8(
                ptr::null(),
                5,
                0,
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
            )
        };
        assert!(re.is_null());
    }

    fn test_regex() -> Regex {
        Regex::for_tests(b"(a)(b)", &CompileOptions::default(), 2)
    }

    #[test]
    fn copy_shares_the_pattern_and_free_is_independent() {
        let original = Code::raw_for_tests(test_regex());
        // SAFETY: `original` and the copies are live until freed below.
        unsafe {
            let a = pcre2_code_copy_8(original);
            let b = pcre2_code_copy_with_tables_8(original);
            assert!(!a.is_null() && !b.is_null());
            pcre2_code_free_8(original);
            let a_ref = resolve(a).unwrap();
            assert_eq!(a_ref.regex().capture_count(), 2);
            assert_eq!(a_ref.regex().pattern(), b"(a)(b)");
            // The registry holds one reference per original, and a_ref one.
            assert_eq!(Arc::strong_count(a_ref.regex()), 3);
            drop(a_ref);
            pcre2_code_free_8(a);
            pcre2_code_free_8(b);
        }
    }

    // Negative: NULL, foreign and freed-magic objects are not copied or
    // freed.
    #[test]
    fn copy_and_free_refuse_bad_pointers() {
        let mut dead = Code::with_magic(test_regex(), DEAD_MAGIC);
        let mut foreign = Code::with_magic(test_regex(), 42);
        // SAFETY: NULL or live stack objects with the wrong magic, which
        // are never deallocated.
        unsafe {
            assert!(pcre2_code_copy_8(ptr::null()).is_null());
            assert!(pcre2_code_copy_with_tables_8(ptr::null()).is_null());
            assert!(pcre2_code_copy_8(&raw const dead).is_null());
            assert!(pcre2_code_copy_8(&raw const foreign).is_null());
            pcre2_code_free_8(ptr::null_mut());
            pcre2_code_free_8(&raw mut dead);
            pcre2_code_free_8(&raw mut foreign);
        }
        assert_eq!((dead.magic, foreign.magic), (DEAD_MAGIC, 42));
    }

    #[test]
    fn code_objects_are_shareable() {
        fn shared<T: Send + Sync>() {}
        shared::<Code>();
    }

    /// Compiles `pattern` through the C entry point.
    fn compile_ok(pattern: &[u8]) -> *mut Code {
        let (re, code, _) = compile_rc(pattern.as_ptr(), pattern.len(), 0);
        assert_eq!(code, NO_ERROR, "{pattern:?}");
        re
    }

    /// An 8-byte aligned buffer holding a bytewise copy of the
    /// `PCRE2_INFO_SIZE` bytes at `code`, as varnish's `VRE_export` makes.
    fn bytewise_copy(code: *const Code) -> Vec<u64> {
        // SAFETY: `code` is a live code object or copy.
        let size = unsafe { resolve(code) }.unwrap().size();
        let mut buf = vec![0u64; size.div_ceil(8)];
        // SAFETY: `size` readable bytes at `code` (the whole block) and at
        // least as many writable in `buf`, which does not overlap it.
        unsafe { ptr::copy_nonoverlapping(code.cast::<u8>(), buf.as_mut_ptr().cast(), size) };
        buf
    }

    fn as_code(buf: &mut [u64]) -> *mut Code {
        buf.as_mut_ptr().cast()
    }

    /// `pcre2_match` of `code` on `subject`: the return code and pair 1.
    fn run(code: *const Code, subject: &[u8]) -> (c_int, [usize; 4]) {
        use crate::matching::{pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_free_8};
        // SAFETY: a NULL general context.
        let md = unsafe { pcre2_match_data_create_8(4, ptr::null_mut()) };
        assert!(!md.is_null());
        // SAFETY: `code` is a live code object or copy, the subject is valid
        // for its length, and `md` is live.
        let rc = unsafe {
            pcre2_match_8(
                code,
                subject.as_ptr(),
                subject.len(),
                0,
                0,
                md,
                ptr::null_mut(),
            )
        };
        // SAFETY: `md` is live until the free below.
        let ov = unsafe { object::get(md.cast_const()) }
            .unwrap()
            .ovector
            .as_slice();
        let pairs = [ov[0], ov[1], ov[2], ov[3]];
        // SAFETY: `md` is live and not used again.
        unsafe { pcre2_match_data_free_8(md) };
        (rc, pairs)
    }

    // `pcre2_compile` leaves a fast-tier pattern on the fast tier (it reads
    // no study fact), and so do a first `pcre2_match`, the basic keys and
    // `PCRE2_INFO_FIRSTBITMAP`, which points at the bitmap in the block's
    // tail: the fast compile's, which is its full compile's.
    #[test]
    fn compile_and_a_first_match_stay_on_the_fast_tier() {
        let pat = b"(?:ab|cd)e(?#fast tier through the C API)";
        let (code, rc, _) = compile_rc(pat.as_ptr(), pat.len(), 0);
        assert!(!code.is_null(), "compile: {rc}");
        // SAFETY: `code` is live until freed below.
        let regex = Arc::clone(unsafe { resolve(code) }.unwrap().regex());
        assert!(
            regex.fast_tier(),
            "fast tier: got = full compile, wanted = fast tier"
        );
        assert!(
            regex.before_tier_up(),
            "after pcre2_compile: got = tiered up, wanted = fast tier"
        );
        assert_eq!(run(code, b"xxcde").0, 1, "match");
        assert!(
            regex.before_tier_up(),
            "after a first pcre2_match: got = tiered up, wanted = fast tier"
        );
        // The basic keys (CAPTURECOUNT, NAMECOUNT) answer without tiering up.
        for key in [4u32, 17] {
            let mut n = u32::MAX;
            // SAFETY: a live code object and a uint32_t out-parameter.
            let rc = unsafe { crate::info::pcre2_pattern_info_8(code, key, (&raw mut n).cast()) };
            assert_eq!((rc, n), (0, 0), "key {key}");
            assert!(
                regex.before_tier_up(),
                "after key {key}: got = tiered up, wanted = fast tier"
            );
        }
        let mut p: *const u8 = ptr::null();
        // SAFETY: a live code object and a pointer out-parameter.
        let rc = unsafe { crate::info::pcre2_pattern_info_8(code, 7, (&raw mut p).cast()) };
        assert_eq!(rc, 0, "FIRSTBITMAP");
        assert!(
            !p.is_null(),
            "FIRSTBITMAP: got = NULL, wanted = the full compile's bitmap"
        );
        assert!(
            regex.before_tier_up(),
            "after FIRSTBITMAP: got = tiered up, wanted = fast tier"
        );
        // SAFETY: `code` is live; its size is the block's.
        let size = unsafe { resolve(code) }.unwrap().size();
        assert!(
            p.addr() > code.addr() && p.addr() + 32 <= code.addr() + size,
            "FIRSTBITMAP: got = outside the block, wanted = inside it"
        );
        let full = Regex::new_tiered_up(pat, &CompileOptions::default()).unwrap();
        // SAFETY: `p` points at 32 bytes inside the live block.
        let bits = unsafe { core::slice::from_raw_parts(p, 32) };
        assert_eq!(
            Some(bits),
            full.info().first_bitmap.as_ref().map(|b| &b[..]),
            "FIRSTBITMAP bytes"
        );
        // A bytewise copy answers FIRSTBITMAP after the original is freed,
        // with the same bytes, from inside the copy.
        let mut buf = bytewise_copy(code);
        // SAFETY: `code` is not used after.
        unsafe { pcre2_code_free_8(code) };
        let copy = as_code(&mut buf);
        let mut q: *const u8 = ptr::null();
        // SAFETY: a valid bytewise copy and a pointer out-parameter.
        let rc = unsafe { crate::info::pcre2_pattern_info_8(copy, 7, (&raw mut q).cast()) };
        assert_eq!(rc, 0, "copy's FIRSTBITMAP");
        assert!(
            !q.is_null(),
            "copy's FIRSTBITMAP: got = NULL, wanted = the bitmap"
        );
        assert!(
            q.addr() > copy.addr() && q.addr() + 32 <= copy.addr() + buf.len() * 8,
            "copy's FIRSTBITMAP: got = outside the copy, wanted = inside it"
        );
        // SAFETY: `q` points at 32 bytes inside the copy, which `buf` holds.
        let copied = unsafe { core::slice::from_raw_parts(q, 32) };
        assert_eq!(
            Some(copied),
            full.info().first_bitmap.as_ref().map(|b| &b[..]),
            "copy's FIRSTBITMAP bytes"
        );
    }

    // A bytewise copy whose tail came from a full compile (one with a
    // recursion guard, which the fast tier declines, or `pcre2_code_copy` of
    // a pattern that has tiered up) validates: the copy cache recompiles its
    // stream on the fast tier, whose block has the same start bitmap.
    #[test]
    fn bytewise_copies_of_full_compiles_validate() {
        unsafe extern "C-unwind" fn allow(_depth: u32, _data: *mut c_void) -> c_int {
            0
        }
        let pat = b"(?:ab|cd)e(?#bytewise copy of a full compile)";
        // SAFETY: a fresh compile context, live until freed below.
        let cc = unsafe { pcre2_compile_context_create_8(ptr::null_mut()) };
        assert!(!cc.is_null());
        // SAFETY: `cc` is live; the guard is a valid function.
        let set = unsafe {
            crate::context::pcre2_set_compile_recursion_guard_8(
                cc,
                Some(crate::context::RecursionGuardPtr(allow)),
                ptr::null_mut(),
            )
        };
        assert_eq!(set, 0, "set the guard");
        let (guarded, rc, _) = compile_cx(pat.as_ptr(), pat.len(), 0, cc);
        assert!(!guarded.is_null(), "guarded compile: {rc}");
        // SAFETY: `cc` is not used after.
        unsafe { pcre2_compile_context_free_8(cc) };
        // SAFETY: `guarded` is live.
        let fast = unsafe { resolve(guarded) }.unwrap().regex().fast_tier();
        assert!(!fast, "a guarded compile is a full one");
        let want = run(guarded, b"xxcde");
        let mut buf = bytewise_copy(guarded);
        assert_eq!(
            run(as_code(&mut buf), b"xxcde"),
            want,
            "copy of a guarded compile"
        );
        // SAFETY: `guarded` is not used after.
        unsafe { pcre2_code_free_8(guarded) };

        let (code, rc, _) = compile_rc(pat.as_ptr(), pat.len(), 0);
        assert!(!code.is_null(), "compile: {rc}");
        let mut p: *const u8 = ptr::null();
        // SAFETY: a live code object and a pointer out-parameter.
        let rc = unsafe { crate::info::pcre2_pattern_info_8(code, 7, (&raw mut p).cast()) };
        assert_eq!(rc, 0, "FIRSTBITMAP");
        // The study's keys tier the pattern up; MINLENGTH is one.
        let mut n = 0u32;
        // SAFETY: a live code object and a uint32_t out-parameter.
        let rc = unsafe { crate::info::pcre2_pattern_info_8(code, 16, (&raw mut n).cast()) };
        assert_eq!(rc, 0, "MINLENGTH");
        // SAFETY: `code` is live.
        let fast = unsafe { resolve(code) }.unwrap().regex().before_tier_up();
        assert!(!fast, "tiered up");
        // SAFETY: `code` is live.
        let copied = unsafe { pcre2_code_copy_8(code) };
        assert!(!copied.is_null());
        let mut buf = bytewise_copy(copied);
        assert_eq!(
            run(as_code(&mut buf), b"xxcde"),
            want,
            "copy of pcre2_code_copy after tier-up"
        );
        // SAFETY: neither is used after.
        unsafe {
            pcre2_code_free_8(copied);
            pcre2_code_free_8(code);
        }
    }

    /// `PCRE2_INFO_FIRSTBITMAP` of `code`: the pointer and its 32 bytes.
    fn first_bitmap(code: *const Code) -> (*const u8, [u8; 32]) {
        let mut p: *const u8 = ptr::null();
        // SAFETY: a live code object or copy and a pointer out-parameter.
        let rc = unsafe { crate::info::pcre2_pattern_info_8(code, 7, (&raw mut p).cast()) };
        assert_eq!(rc, 0, "FIRSTBITMAP");
        assert!(!p.is_null(), "FIRSTBITMAP: got = NULL, wanted = a bitmap");
        // SAFETY: a non-NULL answer points at 32 bytes inside the block.
        let bits = unsafe { core::slice::from_raw_parts(p, 32) };
        (p, bits.try_into().unwrap())
    }

    // Nothing writes a code block after `create`: threads that copy a
    // fast-tier pattern's block bytewise while others query its
    // FIRSTBITMAP race with no write (Miri checks the reads), and every copy
    // answers FIRSTBITMAP from inside itself with the full compile's bytes.
    #[test]
    fn bytewise_copies_race_first_bitmap_queries() {
        let pat = b"(?:ab|cd)e(?#copies racing FIRSTBITMAP)";
        let full = Regex::new_tiered_up(pat, &CompileOptions::default()).unwrap();
        let want = full.info().first_bitmap.unwrap();
        let (code, rc, _) = compile_rc(pat.as_ptr(), pat.len(), 0);
        assert!(!code.is_null(), "compile: {rc}");
        let at = code.expose_provenance();
        let rounds = if cfg!(miri) { 2 } else { 100 };
        std::thread::scope(|s| {
            for copier in [false, true, false, true] {
                s.spawn(move || {
                    let code = ptr::with_exposed_provenance::<Code>(at);
                    for _ in 0..rounds {
                        if !copier {
                            let (p, bits) = first_bitmap(code);
                            assert!(p.addr() > at, "FIRSTBITMAP: got = outside the block");
                            assert_eq!(bits, want, "FIRSTBITMAP bytes");
                            continue;
                        }
                        let mut buf = bytewise_copy(code);
                        let copy = as_code(&mut buf);
                        let (q, bits) = first_bitmap(copy);
                        assert!(
                            q.addr() > copy.addr() && q.addr() + 32 <= copy.addr() + buf.len() * 8,
                            "copy's FIRSTBITMAP: got = outside the copy, wanted = inside it"
                        );
                        assert_eq!(bits, want, "copy's FIRSTBITMAP bytes");
                    }
                });
            }
        });
        // SAFETY: live.
        let regex = Arc::clone(unsafe { resolve(code) }.unwrap().regex());
        assert!(
            regex.before_tier_up(),
            "after FIRSTBITMAP: got = tiered up, wanted = fast tier"
        );
        // SAFETY: `code` is not used after.
        unsafe { pcre2_code_free_8(code) };
    }

    // A code block in read-only memory answers FIRSTBITMAP and matches: a
    // fast-tier original whose allocator's page is made read-only after
    // `pcre2_compile` returns, and a bytewise copy on such a page. Either
    // query writing the block would fault.
    #[cfg(all(not(miri), any(target_os = "linux", target_os = "macos")))]
    #[test]
    fn a_read_only_block_answers_first_bitmap() {
        const PROT_READ: c_int = 1;
        const PROT_WRITE: c_int = 2;
        const MAP_PRIVATE: c_int = 2;
        #[cfg(target_os = "linux")]
        const MAP_ANONYMOUS: c_int = 0x20;
        #[cfg(target_os = "macos")]
        const MAP_ANONYMOUS: c_int = 0x1000;
        // A multiple of every page size these targets use.
        const LEN: usize = 1 << 16;
        unsafe extern "C" {
            fn mmap(
                addr: *mut c_void,
                len: usize,
                prot: c_int,
                flags: c_int,
                fd: c_int,
                off: i64,
            ) -> *mut c_void;
            fn mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
            fn munmap(addr: *mut c_void, len: usize) -> c_int;
        }
        /// A fresh read-write anonymous mapping of `LEN` bytes.
        fn page() -> *mut c_void {
            // SAFETY: an anonymous private mapping, which aliases nothing.
            let p = unsafe {
                mmap(
                    ptr::null_mut(),
                    LEN,
                    PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS,
                    -1,
                    0,
                )
            };
            assert!(!p.is_null() && p.addr() != usize::MAX, "mmap");
            p
        }
        /// Makes `p`, a mapping from [`page`], read-only or writable.
        fn protect(p: *mut c_void, prot: c_int) {
            // SAFETY: `p` is a live mapping of `LEN` bytes.
            assert_eq!(unsafe { mprotect(p, LEN, prot) }, 0, "mprotect");
        }

        let pat = b"(?:ab|cd)e(?#read-only block)";
        let full = Regex::new_tiered_up(pat, &CompileOptions::default()).unwrap();
        let want = full.info().first_bitmap.unwrap();
        let base = page();
        let memctl = Memctl::new(
            Some(MallocPtr(fixed_malloc)),
            Some(FreePtr(fixed_free)),
            base,
        );
        let code =
            Code::raw_with_memctl(Regex::new(pat, &CompileOptions::default()).unwrap(), memctl);
        assert_eq!(code.addr(), base.addr(), "the block is the page's");
        // SAFETY: `code` is live.
        let size = unsafe { resolve(code) }.unwrap().size();
        assert!(size <= LEN, "the block fits the page");
        // SAFETY: `code` is live.
        let regex = Arc::clone(unsafe { resolve(code) }.unwrap().regex());
        assert!(regex.before_tier_up(), "fast tier");
        protect(base, PROT_READ);
        let (p, bits) = first_bitmap(code);
        assert!(
            p.addr() > code.addr() && p.addr() + 32 <= code.addr() + size,
            "FIRSTBITMAP: got = outside the block, wanted = inside it"
        );
        assert_eq!(bits, want, "FIRSTBITMAP bytes");
        assert_eq!(run(code, b"xxcde").0, 1, "match on a read-only block");
        assert!(regex.before_tier_up(), "after FIRSTBITMAP: fast tier");

        // A bytewise copy onto a page made read-only before its first use.
        let other = page();
        // SAFETY: `size` readable bytes at `code` and `LEN >= size` writable
        // at `other`, a separate mapping.
        unsafe { ptr::copy_nonoverlapping(code.cast::<u8>(), other.cast::<u8>(), size) };
        protect(other, PROT_READ);
        let copy = other.cast::<Code>();
        let (q, bits) = first_bitmap(copy);
        assert!(
            q.addr() > copy.addr() && q.addr() + 32 <= copy.addr() + size,
            "copy's FIRSTBITMAP: got = outside the copy, wanted = inside it"
        );
        assert_eq!(bits, want, "copy's FIRSTBITMAP bytes");
        assert_eq!(run(copy, b"xxcde").0, 1, "match on a read-only copy");

        protect(base, PROT_READ | PROT_WRITE);
        // SAFETY: `code` is not used after; neither mapping is used after
        // its unmap.
        unsafe {
            pcre2_code_free_8(code);
            assert_eq!(munmap(base, LEN), 0, "munmap");
            assert_eq!(munmap(other, LEN), 0, "munmap");
        }
    }

    /// `PCRE2_INFO_NAMETABLE` of `code`.
    fn name_table(code: *const Code) -> *const u8 {
        let mut p: *const u8 = ptr::null();
        // SAFETY: a live code object or copy and a pointer out-parameter.
        let rc = unsafe { crate::info::pcre2_pattern_info_8(code, 19, (&raw mut p).cast()) };
        assert_eq!(rc, 0);
        p
    }

    // #224: a bytewise copy of PCRE2_INFO_SIZE bytes works after the
    // original is freed, as do a copy of the copy and pcre2_code_copy of
    // a copy; the name table pointer points into the copy itself.
    #[test]
    fn bytewise_copy_outlives_the_original() {
        let original = compile_ok(b"x(?<n>b+)c");
        let expected = run(original, b"axbbc");
        assert_eq!(expected, (2, [1, 5, 2, 4]));
        let mut first = bytewise_copy(original);
        // SAFETY: `original` is live and not used again.
        unsafe { pcre2_code_free_8(original) };
        let c1 = as_code(&mut first);
        assert_eq!(run(c1, b"axbbc"), expected);
        // SAFETY: c1 is a valid copy; the match data is freed once.
        unsafe {
            use crate::matching::{
                pcre2_get_ovector_count_8, pcre2_match_data_create_from_pattern_8,
                pcre2_match_data_free_8,
            };
            let md = pcre2_match_data_create_from_pattern_8(c1, ptr::null_mut());
            assert_eq!(pcre2_get_ovector_count_8(md), 2);
            pcre2_match_data_free_8(md);
        }
        assert_eq!(run(c1, b"xc").0, codes::ERROR_NOMATCH);
        let size = first.len() * 8;
        let nt = name_table(c1);
        assert!(nt.addr() > c1.addr() && nt.addr() < c1.addr() + size);
        let mut second = bytewise_copy(c1);
        drop(first);
        let c2 = as_code(&mut second);
        assert_eq!(run(c2, b"axbbc"), expected);
        // SAFETY: c2 is a valid copy; the new object is freed once.
        unsafe {
            let c3 = pcre2_code_copy_8(c2);
            assert!(!c3.is_null());
            assert_eq!(run(c3, b"axbbc"), expected);
            pcre2_code_free_8(c3);
        }
        assert_eq!(run(c2, b"axbbc"), expected);
    }

    // #224: the original's block is exactly PCRE2_INFO_SIZE bytes, from
    // its allocator, and a copy freed with pcre2_code_free goes back to
    // the allocator its header names, as upstream frees one.
    #[test]
    fn the_block_is_info_size_bytes() {
        let counts = Counts::default();
        let re = Regex::new(b"a+b", &CompileOptions::default()).unwrap();
        let original = Code::raw_with_memctl(re, counting(&counts));
        let copy = bytewise_copy(original);
        // SAFETY: both are live; the copy's bytes go to a libc block that
        // the counting allocator's free releases.
        unsafe {
            let size = resolve(original).unwrap().size();
            assert_eq!(
                size,
                size_of::<Code>() + resolve(original).unwrap().tail.len()
            );
            pcre2_code_free_8(original);
            assert_eq!((counts.mallocs.get(), counts.frees.get()), (1, 1));
            let block = crate::object::tests::counting_malloc(size, counts.data());
            ptr::copy_nonoverlapping(copy.as_ptr().cast::<u8>(), block.cast(), size);
            let c = block.cast::<Code>();
            assert_eq!(run(c, b"xaab").0, 1);
            pcre2_code_free_8(c);
        }
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (2, 2));
    }

    // Negative (#224): a corrupt copy is refused with BADDATA (BADMAGIC
    // without the magic word) by every reader, gives no pcre2_code_copy,
    // and pcre2_code_free does not hand it to its header's allocator. The
    // JIT modes and the used word are the fields a copy may change.
    #[test]
    fn corrupt_copies_are_refused() {
        use core::mem::offset_of;
        let counts = Counts::default();
        let re = Regex::new(b"(?<n>a)b|c", &CompileOptions::default()).unwrap();
        let original = Code::raw_with_memctl(re, counting(&counts));
        let good = bytewise_copy(original);
        // SAFETY: live.
        let size = unsafe { resolve(original) }.unwrap().size();
        let mut cases = vec![
            (offset_of!(Code, magic), 1u8),
            (offset_of!(Code, malloc), 8),
            (offset_of!(Code, free), 8),
            (offset_of!(Code, data), 1),
            (offset_of!(Code, version), 1),
            (offset_of!(Code, len), 1),
            (offset_of!(Code, len) + 5, 1),
            (offset_of!(Code, name_table_len), 1),
            (offset_of!(Code, bitmap_len), 32),
            (offset_of!(Code, stream_len), 1),
            (offset_of!(Code, tail_hash), 1),
            (offset_of!(Code, origin), 1),
            (offset_of!(Code, captures), 1),
            (offset_of!(Code, check), 1),
        ];
        // Every byte of the tail, one at a time.
        cases.extend((size_of::<Code>()..size).map(|i| (i, 0x80)));
        for (at, mask) in cases {
            let mut bad = good.clone();
            let bytes = bad.as_mut_ptr().cast::<u8>();
            // SAFETY: `at` < size, inside the buffer.
            unsafe { *bytes.add(at) ^= mask };
            let p = as_code(&mut bad);
            let want = if at < 8 {
                codes::ERROR_BADMAGIC
            } else {
                codes::ERROR_BADDATA
            };
            // SAFETY: a block of `size` readable bytes with a corrupt
            // header or tail; nothing reads past it or frees it.
            unsafe {
                let rc = resolve(p).map(|_| ()).unwrap_err();
                assert_eq!(rc, want, "byte {at} mask {mask:#x}");
                assert_eq!(run_rc(p), want);
                assert!(pcre2_code_copy_8(p).is_null());
                if at < size_of::<Code>() {
                    pcre2_code_free_8(p);
                }
            }
        }
        // A forged origin: a copy that names its own address, with its used
        // word 0, as a lazy decode's original does. The keyed check refuses
        // it before anything trusts the header, so no reader takes it for
        // a pending code and pcre2_code_free leaves it alone.
        let mut forged = good.clone();
        let p = as_code(&mut forged);
        // SAFETY: a block of `size` readable bytes with a forged origin;
        // nothing reads past it or frees it.
        unsafe {
            (*p).origin = p.addr();
            assert!(!pending_for_tests(p));
            assert_eq!(resolve(p).map(|_| ()).unwrap_err(), codes::ERROR_BADDATA);
            let md = crate::matching::pcre2_match_data_create_from_pattern_8(p, ptr::null_mut());
            assert!(md.is_null());
            pcre2_code_free_8(p);
        }
        assert_eq!(counts.frees.get(), 0);
        // The JIT modes and the used word are not checked.
        let mut jit = good.clone();
        let p = as_code(&mut jit);
        // SAFETY: a valid copy.
        unsafe {
            (*p).jit_modes.store(1, Ordering::Relaxed);
            (*p).used.store(1, Ordering::Relaxed);
            assert!(resolve(p).is_ok());
        }
        // SAFETY: live, freed once.
        unsafe { pcre2_code_free_8(original) };
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (1, 1));
    }

    /// `pcre2_match`'s return code for `code` with a 2-pair match data.
    fn run_rc(code: *const Code) -> c_int {
        use crate::matching::{pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_free_8};
        // SAFETY: the match data is live until freed; `code` is checked.
        unsafe {
            let md = pcre2_match_data_create_8(2, ptr::null_mut());
            let rc = pcre2_match_8(code, b"ab".as_ptr(), 2, 0, 0, md, ptr::null_mut());
            pcre2_match_data_free_8(md);
            rc
        }
    }

    /// An allocator that hands out one fixed block and frees nothing: the
    /// address a freed original had, reused.
    unsafe extern "C-unwind" fn fixed_malloc(_size: usize, data: *mut c_void) -> *mut c_void {
        data
    }
    unsafe extern "C-unwind" fn fixed_free(_block: *mut c_void, _data: *mut c_void) {}

    /// An allocator whose blocks are one byte past an aligned buffer, so
    /// never aligned for a code object's header, and which records each
    /// free.
    struct Misaligned {
        buf: Vec<u64>,
        mallocs: usize,
        freed: Vec<*mut c_void>,
    }
    unsafe extern "C-unwind" fn misaligned_malloc(_size: usize, data: *mut c_void) -> *mut c_void {
        // SAFETY: `data` is the test's `Misaligned`, alive for the call.
        let m = unsafe { &mut *data.cast::<Misaligned>() };
        m.mallocs += 1;
        m.buf.as_mut_ptr().cast::<u8>().wrapping_add(1).cast()
    }
    unsafe extern "C-unwind" fn misaligned_free(block: *mut c_void, data: *mut c_void) {
        // SAFETY: as for `misaligned_malloc`.
        let m = unsafe { &mut *data.cast::<Misaligned>() };
        m.freed.push(block);
    }

    // `create`'s unaligned-block branch: a block not aligned for the
    // header is `PCRE2_ERROR_NOMEMORY`, and goes back to the allocator's
    // free, once, as the pointer its malloc returned.
    #[test]
    fn an_unaligned_block_is_freed_once_and_refused() {
        let mut m = Misaligned {
            buf: vec![0u64; 4096],
            mallocs: 0,
            freed: Vec::new(),
        };
        let block = m
            .buf
            .as_mut_ptr()
            .cast::<u8>()
            .wrapping_add(1)
            .cast::<c_void>();
        let memctl = Memctl::new(
            Some(MallocPtr(misaligned_malloc)),
            Some(FreePtr(misaligned_free)),
            (&raw mut m).cast(),
        );
        let rc = create(Arc::new(test_regex()), memctl);
        assert_eq!(rc.err(), Some(codes::ERROR_NOMEMORY));
        assert_eq!(m.mallocs, 1);
        assert_eq!(m.freed, vec![block]);
    }

    // #224: a copy of a copy placed where the freed original was is not
    // taken for the original, and neither is a copy there of another
    // pattern's original released with free().
    #[test]
    fn a_copy_at_the_original_address_is_still_a_copy() {
        let mut slot = vec![0u64; 512];
        // Every access to the slot goes through this one pointer, which
        // the allocator also returns: a fresh `&mut slot` would invalidate
        // the pointers made from it earlier (Miri's aliasing models).
        let base = slot.as_mut_ptr();
        let memctl = Memctl::new(
            Some(MallocPtr(fixed_malloc)),
            Some(FreePtr(fixed_free)),
            base.cast(),
        );
        let p1 = Code::raw_with_memctl(
            Regex::new(b"one", &CompileOptions::default()).unwrap(),
            memctl,
        );
        assert_eq!(p1.addr(), base.addr());
        let mut c1 = bytewise_copy(p1);
        // SAFETY: p1 is live and not used again through this pointer.
        unsafe { pcre2_code_free_8(p1) };
        // The copy goes back to the original's address.
        let n = c1.len();
        assert!(n <= slot.len());
        // SAFETY: `n` words fit in the slot, which does not overlap `c1`.
        unsafe { ptr::copy_nonoverlapping(c1.as_ptr(), base, n) };
        let at: *mut Code = base.cast();
        assert_eq!(run(at, b"xone").0, 1);
        assert_eq!(run(at, b"two").0, codes::ERROR_NOMATCH);
        // A new original at the same address, then the old copy again.
        let p2 = Code::raw_with_memctl(
            Regex::new(b"two", &CompileOptions::default()).unwrap(),
            memctl,
        );
        assert_eq!(p2.addr(), at.addr());
        assert_eq!(run(p2, b"two").0, 1);
        assert_eq!(run(as_code(&mut c1), b"one").0, 1);
        // Released without pcre2_code_free, then overwritten by a copy of
        // p1: still p1's pattern.
        // SAFETY: as above.
        unsafe { ptr::copy_nonoverlapping(c1.as_ptr(), base, n) };
        assert_eq!(run(at, b"one").0, 1);
        assert_eq!(run(at, b"two").0, codes::ERROR_NOMATCH);
        // SAFETY: frees the registered entry (and nothing, via fixed_free).
        unsafe { pcre2_code_free_8(at) };
    }

    // #251: a match data that skips the registry lookup for the code
    // object of its last call still matches with whatever pattern is at
    // that address now: another code object, a new original freed and
    // compiled in the same block, a copy written over it, or a freed
    // block (refused).
    #[test]
    fn a_match_data_follows_the_code_object() {
        use crate::matching::{pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_free_8};
        // SAFETY: the match data is live until freed below.
        let md = unsafe { pcre2_match_data_create_8(4, ptr::null_mut()) };
        assert!(!md.is_null());
        let rc = |code: *const Code, subject: &[u8]| {
            // SAFETY: `code` is a live code object, a copy or a freed
            // block of this test's (which the header check refuses); `md`
            // is live.
            unsafe {
                pcre2_match_8(
                    code,
                    subject.as_ptr(),
                    subject.len(),
                    0,
                    0,
                    md,
                    ptr::null_mut(),
                )
            }
        };
        let key = || {
            // SAFETY: `md` is live and not in use.
            unsafe { object::get(md.cast_const()) }.unwrap().code_key()
        };
        let a = compile_ok(b"(a)");
        let b = compile_ok(b"b");
        for _ in 0..2 {
            assert_eq!(rc(a, b"xa"), 2);
            assert_eq!(rc(a, b"xa"), 2);
            assert!(key().is_some());
            assert_eq!(rc(b, b"xa"), codes::ERROR_NOMATCH);
            assert_eq!(rc(b, b"b"), 1);
        }
        let mut slot = vec![0u64; 512];
        let memctl = Memctl::new(
            Some(MallocPtr(fixed_malloc)),
            Some(FreePtr(fixed_free)),
            slot.as_mut_ptr().cast(),
        );
        let p1 = Code::raw_with_memctl(
            Regex::new(b"(one)", &CompileOptions::default()).unwrap(),
            memctl,
        );
        assert_eq!(rc(p1, b"one"), 2);
        assert_eq!(rc(p1, b"one"), 2);
        let mut c1 = bytewise_copy(p1);
        // SAFETY: p1 is live and not used again through this pointer.
        unsafe { pcre2_code_free_8(p1) };
        // Freed: refused, whatever the match data remembers.
        assert_eq!(rc(p1, b"one"), codes::ERROR_BADMAGIC);
        // A new original in the same block (the registry's epoch is
        // process-wide, so other tests may move it too).
        let p2 = Code::raw_with_memctl(
            Regex::new(b"two", &CompileOptions::default()).unwrap(),
            memctl,
        );
        assert_eq!(p2.addr(), p1.addr());
        assert_eq!(rc(p2, b"one"), codes::ERROR_NOMATCH);
        assert_eq!(rc(p2, b"two"), 1);
        assert!(key().is_some());
        // Released without pcre2_code_free and overwritten by a copy of p1:
        // p1's pattern, from the cache.
        let n = c1.len();
        slot[..n].copy_from_slice(&c1);
        let at = as_code(&mut slot);
        assert_eq!(rc(at, b"one"), 2);
        assert_eq!(key(), None);
        assert_eq!(rc(at, b"two"), codes::ERROR_NOMATCH);
        assert_eq!(rc(as_code(&mut c1), b"one"), 2);
        // SAFETY: frees the registered entry (and nothing, via fixed_free),
        // then the other objects and the match data, once each.
        unsafe {
            pcre2_code_free_8(at);
            pcre2_code_free_8(a);
            pcre2_code_free_8(b);
            pcre2_match_data_free_8(md);
        }
    }

    // #224: two compiles of the same pattern give identical blocks, as
    // upstream's do: varnish drops a duplicate ban by comparing the bytes
    // of the exported copies.
    #[test]
    fn same_pattern_same_bytes() {
        let a = compile_ok(b"FOO");
        let b = compile_ok(b"FOO");
        let c = compile_ok(b"FOP");
        assert_eq!(bytewise_copy(a), bytewise_copy(b));
        assert_ne!(bytewise_copy(a), bytewise_copy(c));
        // SAFETY: each is live and freed once.
        unsafe {
            pcre2_code_free_8(a);
            pcre2_code_free_8(b);
            pcre2_code_free_8(c);
        }
    }

    // The copy cache stays within its bounds and evicts the least
    // recently used pattern first.
    #[test]
    fn the_copy_cache_is_bounded() {
        let mut lru = cache::Lru::default();
        let re = |p: &[u8]| Arc::new(Regex::new(p, &CompileOptions::default()).unwrap());
        let keep = re(b"keep");
        // Under Miri, which compiles slowly, just past the bound.
        let inserts = if cfg!(miri) {
            cache::MAX_ENTRIES + 8
        } else {
            cache::MAX_ENTRIES * 2
        };
        for i in 0..inserts {
            let key = format!("pattern {i}");
            lru.insert(key.as_bytes(), 0, &re(key.as_bytes()));
            lru.insert(b"keep", 0, &keep);
            assert!(lru.usage().0 <= cache::MAX_ENTRIES);
        }
        assert!(lru.usage().1 <= cache::MAX_BYTES);
        let (n, bytes) = lru.usage();
        assert_eq!(n, cache::MAX_ENTRIES);
        // A pattern bigger than the byte bound is not kept.
        lru.insert(&vec![b'x'; cache::MAX_BYTES], 0, &keep);
        assert_eq!(lru.usage(), (n, bytes));
        let mut fresh = cache::Lru::default();
        fresh.insert(b"keep", 0, &keep);
        assert_eq!(fresh.usage().0, 1);
    }

    // The copy cache's eviction takes out the least recently used entry,
    // one per entry over the bound, in place: a lookup makes an entry the
    // most recently used, and the bytes held drop by exactly the evicted
    // entry's cost.
    #[test]
    fn the_copy_cache_evicts_the_least_recently_used_in_place() {
        let mut lru = cache::Lru::default();
        let shared = Arc::new(Regex::new(b"x", &CompileOptions::default()).unwrap());
        let size = shared.info_current().size;
        let key = |i: usize| format!("tail {i}").into_bytes();
        for i in 0..cache::MAX_ENTRIES {
            lru.insert(&key(i), i as u64, &shared);
        }
        let full: usize = (0..cache::MAX_ENTRIES).map(|i| key(i).len() + size).sum();
        assert_eq!(lru.usage(), (cache::MAX_ENTRIES, full));
        // Entry 0 is the oldest until this lookup makes it the newest.
        assert_eq!(lru.get(&key(0)).map(|(_, h)| h), Some(0));
        let extra = b"one more".to_vec();
        lru.insert(&extra, 7, &shared);
        let evicted = key(1).len() + size;
        assert_eq!(
            lru.usage(),
            (cache::MAX_ENTRIES, full - evicted + extra.len() + size)
        );
        assert!(
            lru.get(&key(1)).is_none(),
            "entry 1: got = kept, wanted = evicted"
        );
        assert_eq!(lru.get(&key(0)).map(|(_, h)| h), Some(0));
        assert_eq!(lru.get(&extra).map(|(_, h)| h), Some(7));
        for i in 2..cache::MAX_ENTRIES {
            assert_eq!(
                lru.get(&key(i)).map(|(_, h)| h),
                Some(i as u64),
                "entry {i}"
            );
        }
    }

    // The copy cache's eviction allocates nothing (design 5.3 rule 7: a key
    // is a pattern's tail, so its size is the input's): an insert that
    // evicts an entry allocates what one into a cache with room does (its
    // own key).
    #[test]
    fn the_copy_cache_evicts_without_allocating() {
        let mut lru = cache::Lru::default();
        let shared = Arc::new(Regex::new(b"x", &CompileOptions::default()).unwrap());
        let key = |i: usize| format!("tail {i:04}").into_bytes();
        for i in 0..cache::MAX_ENTRIES - 1 {
            lru.insert(&key(i), i as u64, &shared);
        }
        let last = cache::MAX_ENTRIES - 1;
        let ((), room) =
            crate::alloc_count::counted(|| lru.insert(&key(last), last as u64, &shared));
        assert_eq!(lru.usage().0, cache::MAX_ENTRIES);
        let over = cache::MAX_ENTRIES;
        let ((), evicting) =
            crate::alloc_count::counted(|| lru.insert(&key(over), over as u64, &shared));
        assert_eq!(lru.usage().0, cache::MAX_ENTRIES);
        assert!(
            lru.get(&key(0)).is_none(),
            "entry 0: got = kept, wanted = evicted"
        );
        assert_eq!(
            evicting, room,
            "allocations of an evicting insert: got = {evicting}, wanted = {room}, as with room"
        );
    }

    // Copies work from many threads at once.
    #[test]
    fn copies_match_from_many_threads() {
        let original = compile_ok(b"(\\d+)-(\\d+)");
        let copy = Arc::new(bytewise_copy(original));
        // SAFETY: live and not used again.
        unsafe { pcre2_code_free_8(original) };
        // Under Miri, whose runs repeat this test over several thread
        // schedules, fewer matches per thread.
        let rounds = if cfg!(miri) { 5 } else { 50 };
        let handles: Vec<_> = (0..4)
            .map(|_| {
                let copy = Arc::clone(&copy);
                std::thread::spawn(move || {
                    let p = copy.as_ptr().cast::<Code>();
                    (0..rounds).all(|_| run(p, b"x12-345").0 == 3)
                })
            })
            .collect();
        for h in handles {
            assert!(h.join().unwrap());
        }
    }

    // ---- the compile cache (verus/theorems/CK1.md) ----

    /// A pattern no other test compiles, so that the shared cache holds it
    /// only for this test.
    fn unique_pattern(tag: &str) -> Vec<u8> {
        use std::sync::atomic::AtomicU64;
        static N: AtomicU64 = AtomicU64::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        format!("(ck1-{tag}-{n}-{:x})(x+)?", std::process::id()).into_bytes()
    }

    fn cached(pat: &[u8], options: &CompileOptions) -> *mut Code<u8> {
        compile_cached::<u8>(pat, options, Memctl::DEFAULT).unwrap()
    }

    /// Compiles `pat` with a recursion guard, which the compile cache
    /// never records ([`compiled::cacheable`]), for a test that counts its
    /// pattern's references. Without one, the cache's filter of keys seen,
    /// which every test's compiles fill, can admit a pattern on its first
    /// compile (a key whose bit another key set), and the cache's entry is
    /// a reference the test does not expect, one that outlives the free.
    fn compile_guarded(pat: &[u8]) -> *mut Code<u8> {
        cached(
            pat,
            &CompileOptions {
                recursion_guard: Some(cg_pcre2::options::RecursionGuard::new(|_| false)),
                ..CompileOptions::default()
            },
        )
    }

    /// The compiled pattern a code object resolves to.
    fn pattern_of(c: *mut Code<u8>) -> Arc<Regex<u8>> {
        // SAFETY: `c` is a live code object from `cached`.
        Arc::clone(unsafe { resolve(c) }.unwrap().regex())
    }

    fn free(c: *mut Code<u8>) {
        // SAFETY: `c` is a live code object from `cached`, not used after.
        unsafe { pcre2_code_free_8(c) };
    }

    // The same pattern and options: the second compile shares the first's
    // pattern. Other options, or other character tables, compile anew.
    #[test]
    fn compile_cache_hits_only_identical_inputs() {
        let pat = unique_pattern("hit");
        let d = CompileOptions::default();
        // The first compile of a key is only noted (`Lru::admit`).
        free(cached(&pat, &d));
        let (a, b) = (cached(&pat, &d), cached(&pat, &d));
        assert!(Arc::ptr_eq(&pattern_of(a), &pattern_of(b)));
        let caseless = CompileOptions {
            options: cg_pcre2::options::CASELESS,
            ..CompileOptions::default()
        };
        let c = cached(&pat, &caseless);
        assert!(!Arc::ptr_eq(&pattern_of(a), &pattern_of(c)));
        let mut t = cg_pcre2::tables::DEFAULT_TABLES;
        t[0] ^= 1;
        let tabled = CompileOptions {
            tables: Some(Arc::new(t)),
            ..CompileOptions::default()
        };
        let e = cached(&pat, &tabled);
        assert!(!Arc::ptr_eq(&pattern_of(a), &pattern_of(e)));
        let longer = {
            let mut p = pat.clone();
            p.push(b'y');
            p
        };
        let f = cached(&longer, &d);
        assert!(!Arc::ptr_eq(&pattern_of(a), &pattern_of(f)));
        for x in [a, b, c, e, f] {
            free(x);
        }
    }

    // A compile with a recursion guard calls the guard and never uses the
    // cache, either way.
    #[test]
    fn compile_cache_skips_a_recursion_guard() {
        use std::sync::atomic::AtomicU32;
        let pat = unique_pattern("guard");
        let calls = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&calls);
        let guarded = CompileOptions {
            recursion_guard: Some(cg_pcre2::options::RecursionGuard::new(move |_| {
                seen.fetch_add(1, Ordering::Relaxed);
                false
            })),
            ..CompileOptions::default()
        };
        let d = CompileOptions::default();
        let plain = cached(&pat, &d);
        let (g1, g2) = (cached(&pat, &guarded), cached(&pat, &guarded));
        assert!(calls.load(Ordering::Relaxed) >= 2);
        assert!(!Arc::ptr_eq(&pattern_of(plain), &pattern_of(g1)));
        assert!(!Arc::ptr_eq(&pattern_of(g1), &pattern_of(g2)));
        for x in [plain, g1, g2] {
            free(x);
        }
    }

    // A failed compile is not cached: the same pattern fails the same way
    // again, and a fixed pattern compiles.
    #[test]
    fn compile_cache_keeps_no_errors() {
        let mut pat = unique_pattern("err");
        pat.push(b'(');
        let d = CompileOptions::default();
        let first = compile_cached::<u8>(&pat, &d, Memctl::DEFAULT).unwrap_err();
        let again = compile_cached::<u8>(&pat, &d, Memctl::DEFAULT).unwrap_err();
        assert_eq!((first.code, first.offset), (again.code, again.offset));
        let k = compiled::key::<u8>(&pat, &d).unwrap();
        assert_eq!(compiled::get::<u8>(k, &pat, &d).map(|_| ()), None);
    }

    // Freeing one hit leaves the others working: each code object holds its
    // own reference to the shared pattern.
    #[test]
    fn compile_cache_hit_outlives_another_hits_free() {
        let pat = unique_pattern("free");
        let d = CompileOptions::default();
        free(cached(&pat, &d));
        let (a, b) = (cached(&pat, &d), cached(&pat, &d));
        free(a);
        let re = pattern_of(b);
        assert_eq!(re.capture_count(), 2);
        assert_eq!(re.pattern(), &pat[..]);
        let c = cached(&pat, &d);
        assert!(Arc::ptr_eq(&re, &pattern_of(c)));
        free(b);
        free(c);
    }

    // Inputs that hash alike are still told apart: units, options and tables
    // are compared in full.
    #[test]
    fn compile_cache_compares_inputs_in_full() {
        let d = CompileOptions::default();
        let caseless = CompileOptions {
            options: cg_pcre2::options::CASELESS,
            ..CompileOptions::default()
        };
        let entry = |p: &[u8], o: &CompileOptions| {
            let re = Arc::new(Regex::<u8>::new(p, o).unwrap());
            let parts = Arc::new(build_tail(&re).unwrap());
            (re, parts)
        };
        // Every entry under one key, so only the full comparison tells them
        // apart.
        let mut lru = compiled::Lru::<u8>::with_bounds(8, usize::MAX);
        let (a, pa) = entry(b"ab", &d);
        let (b, pb) = entry(b"ab", &caseless);
        let (c, pc) = entry(b"abc", &d);
        lru.insert_at(0, &d, &a, &pa);
        lru.insert_at(0, &caseless, &b, &pb);
        lru.insert_at(0, &d, &c, &pc);
        assert!(Arc::ptr_eq(&lru.lookup_at(0, b"ab", &d).0.unwrap().0, &a));
        assert!(Arc::ptr_eq(
            &lru.lookup_at(0, b"ab", &caseless).0.unwrap().0,
            &b
        ));
        assert!(Arc::ptr_eq(&lru.lookup_at(0, b"abc", &d).0.unwrap().0, &c));
        assert!(lru.lookup_at(0, b"a", &d).0.is_none());
    }

    // With its room reserved, an insert into a full cache evicts without
    // allocating, so a failed allocation cannot abort it (#1658).
    #[test]
    fn a_reserved_insert_evicts_without_allocating() {
        let d = CompileOptions::default();
        let entry = |p: &[u8]| {
            let re = Arc::new(Regex::<u8>::new(p, &d).unwrap());
            let parts = Arc::new(build_tail(&re).unwrap());
            (re, parts)
        };
        let mut lru = compiled::Lru::<u8>::with_bounds(2, usize::MAX);
        for (k, p) in [
            (1u64, &b"one"[..]),
            (2, b"two"),
            (3, b"three"),
            (4, b"four"),
        ] {
            let (re, parts) = entry(p);
            let (evicted, n) = lru.insert_reserved(k, &d, &re, &parts);
            assert_eq!(n, 0, "insert of key {k}");
            assert_eq!(evicted.len(), usize::from(k > 2), "insert of key {k}");
        }
        assert_eq!(lru.len(), 2);
    }

    // A missed compile is recorded from its key's second compile, and,
    // while the cache is full, one admissible compile in FULL_ADMIT_EVERY.
    #[test]
    fn compile_cache_admits_from_the_second_compile() {
        let d = CompileOptions::default();
        let re = Arc::new(Regex::<u8>::new(b"a", &d).unwrap());
        let parts = Arc::new(build_tail(&re).unwrap());
        let mut lru = compiled::Lru::<u8>::with_bounds(2, usize::MAX);
        let keys = [11u64, 12, 13, 14];
        for (i, &k) in keys[..2].iter().enumerate() {
            assert!(!lru.admit(k), "first compile of key {i}");
            assert!(lru.admit(k), "second compile of key {i}");
            lru.insert_at(k, &d, &re, &parts);
        }
        assert_eq!(lru.len(), 2);
        // Full: the first sighting is still only noted, and of the next
        // compiles of seen keys, one in FULL_ADMIT_EVERY is admitted.
        assert!(!lru.admit(keys[2]));
        let admitted = (0..2 * compiled::FULL_ADMIT_EVERY)
            .filter(|_| lru.admit(keys[2]))
            .count();
        assert_eq!(admitted, 2);
        // Keys that share a filter bit: the second is admitted from its
        // first compile. A filter with a quarter of its bits set clears, and
        // a key seen before then starts over.
        let mut lru = compiled::Lru::<u8>::with_bounds(8, usize::MAX);
        assert!(!lru.admit(keys[3]));
        assert!(lru.admit(keys[3] + compiled::SEEN_BITS as u64));
        for k in 1..compiled::SEEN_BITS as u64 / 4 {
            assert!(!lru.admit(keys[3] + k));
        }
        assert!(!lru.admit(1 << 40));
        assert!(!lru.admit(keys[3]));
    }

    // The cache never holds more than its bounds: entries, and bytes of
    // tails, the least recently used out first.
    #[test]
    fn compile_cache_stays_within_its_bounds() {
        let d = CompileOptions::default();
        let entry = |p: &[u8]| {
            let re = Arc::new(Regex::<u8>::new(p, &d).unwrap());
            let parts = Arc::new(build_tail(&re).unwrap());
            (re, parts)
        };
        let mut lru = compiled::Lru::<u8>::with_bounds(4, usize::MAX);
        let pats: Vec<Vec<u8>> = (0..6).map(|i| format!("p{i}").into_bytes()).collect();
        for p in &pats[..4] {
            let (re, parts) = entry(p);
            assert!(lru.insert(p, &d, &re, &parts).is_empty());
        }
        // Using p0 keeps it; p1 is now the least recently used.
        assert!(lru.lookup(&pats[0], &d).is_some());
        let (re, parts) = entry(&pats[4]);
        assert_eq!(lru.insert(&pats[4], &d, &re, &parts).len(), 1);
        assert_eq!(lru.len(), 4);
        assert!(lru.lookup(&pats[1], &d).is_none());
        assert!(lru.lookup(&pats[0], &d).is_some());
        // A byte bound of one entry: each insert evicts the one before.
        let (re, parts) = entry(&pats[5]);
        let cost = parts.0.len() + re.info().size;
        let mut small = compiled::Lru::<u8>::with_bounds(16, cost);
        assert!(small.insert(&pats[5], &d, &re, &parts).is_empty());
        let (re0, parts0) = entry(&pats[0]);
        if parts0.0.len() + re0.info().size <= cost {
            assert_eq!(small.insert(&pats[0], &d, &re0, &parts0).len(), 1);
            assert_eq!(small.len(), 1);
        }
        // An entry bigger than the byte bound is never cached.
        let mut tiny = compiled::Lru::<u8>::with_bounds(16, 1);
        assert!(tiny.insert(&pats[5], &d, &re, &parts).is_empty());
        assert_eq!(tiny.len(), 0);
    }

    // An entry costs its tail and its compiled program, as the copy cache
    // counts them: the bytes held are their sum, an eviction gives its own
    // back, and a pattern whose tail fits the byte bound but whose program
    // does not is never cached.
    #[test]
    fn compile_cache_charges_tail_and_program() {
        let d = CompileOptions::default();
        let entry = |p: &[u8]| {
            let re = Arc::new(Regex::<u8>::new(p, &d).unwrap());
            let parts = Arc::new(build_tail(&re).unwrap());
            let cost = parts.0.len() + re.info().size;
            (re, parts, cost)
        };
        // A short pattern with a big program: the tail is the source, the
        // program its expansion.
        let (big, big_parts, big_cost) = entry(b"(?:a{0,200}b){0,20}");
        assert!(big.info().size > 4 * big_parts.0.len());
        let (small, small_parts, small_cost) = entry(b"xy");
        let mut lru = compiled::Lru::<u8>::with_bounds(8, usize::MAX);
        assert!(
            lru.insert(b"(?:a{0,200}b){0,20}", &d, &big, &big_parts)
                .is_empty()
        );
        assert!(lru.insert(b"xy", &d, &small, &small_parts).is_empty());
        assert_eq!(lru.usage(), (2, big_cost + small_cost));
        // Room for the small entry and the big one's tail, not its program:
        // inserting the small one again evicts the big one, the oldest, and
        // only its cost is given back.
        let mut tight = compiled::Lru::<u8>::with_bounds(8, small_cost + big_parts.0.len());
        assert!(
            tight
                .insert(b"(?:a{0,200}b){0,20}", &d, &big, &big_parts)
                .is_empty()
        );
        assert_eq!(tight.usage(), (0, 0));
        assert!(tight.insert(b"xy", &d, &small, &small_parts).is_empty());
        assert_eq!(tight.usage(), (1, small_cost));
        let mut fits = compiled::Lru::<u8>::with_bounds(8, big_cost);
        assert!(
            fits.insert(b"(?:a{0,200}b){0,20}", &d, &big, &big_parts)
                .is_empty()
        );
        let evicted = fits.insert(b"xy", &d, &small, &small_parts);
        assert_eq!(evicted.len(), 1);
        assert!(Arc::ptr_eq(&evicted[0], &big));
        assert_eq!(fits.usage(), (1, small_cost));
    }

    /// `pcre2_dfa_match` of `code` on `subject`, its return code.
    fn dfa_rc(code: *const Code<u8>, subject: &[u8]) -> c_int {
        use crate::dfa::pcre2_dfa_match_8;
        use crate::matching::{pcre2_match_data_create_8, pcre2_match_data_free_8};
        let mut ws = [0 as c_int; 64];
        // SAFETY: `code` is a live code object; the match data is live
        // until freed; `ws` has `ws.len()` ints.
        unsafe {
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            assert!(!md.is_null());
            let rc = pcre2_dfa_match_8(
                code,
                subject.as_ptr(),
                subject.len(),
                0,
                0,
                md,
                ptr::null_mut(),
                ws.as_mut_ptr(),
                ws.len(),
            );
            pcre2_match_data_free_8(md);
            rc
        }
    }

    // A pattern whose DFA build failed (an allocation failure, kept in its
    // DFA cell) is not handed to a later compile: the entry is evicted, the
    // compile builds afresh, and its DFA match succeeds, as PCRE2's would.
    #[test]
    fn compile_cache_drops_a_failed_dfa_build() {
        let pat = unique_pattern("dfa");
        // The pattern is `(ck1-dfa-N-PID)(x+)?`; its first group's text
        // matches.
        let subject = &pat[1..pat.len() - 6];
        let d = CompileOptions::default();
        free(cached(&pat, &d));
        let (a, b) = (cached(&pat, &d), cached(&pat, &d));
        assert!(Arc::ptr_eq(&pattern_of(a), &pattern_of(b)));
        assert!(pattern_of(a).fail_dfa_for_tests());
        assert_eq!(dfa_rc(b, subject), codes::ERROR_NOMEMORY);
        let c = cached(&pat, &d);
        assert!(!Arc::ptr_eq(&pattern_of(a), &pattern_of(c)));
        assert!(!pattern_of(c).dfa_failed());
        assert!(dfa_rc(c, subject) > 0);
        let e = cached(&pat, &d);
        assert!(Arc::ptr_eq(&pattern_of(c), &pattern_of(e)));
        // The code objects that already shared the failed pattern keep it,
        // as copies of one code object do.
        assert_eq!(dfa_rc(a, subject), codes::ERROR_NOMEMORY);
        let failed = Arc::downgrade(&pattern_of(a));
        for x in [a, b, c, e] {
            free(x);
        }
        // `b`'s hit recorded the failed pattern in this thread's front; the
        // eviction moved the generation, and `e`'s compile emptied the front.
        assert_eq!(
            failed.strong_count(),
            0,
            "the front let the failed pattern go"
        );
    }

    // Two compiles of the same inputs that both missed (two threads
    // between `probe` and `insert`) leave one entry: the second insert
    // hands back the first's pattern, which both callers then share.
    #[test]
    fn compile_cache_shares_a_racing_insert() {
        let d = CompileOptions::default();
        let pat = b"race(d)+";
        let compile = || {
            let re = Arc::new(Regex::<u8>::new(pat, &d).unwrap());
            let parts = Arc::new(build_tail(&re).unwrap());
            (re, parts)
        };
        let mut lru = compiled::Lru::<u8>::with_bounds(8, usize::MAX);
        let (first, first_parts) = compile();
        let (second, second_parts) = compile();
        assert!(!Arc::ptr_eq(&first, &second));
        let (evicted, held) = lru.insert_sharing(pat, &d, &first, &first_parts);
        assert!(evicted.is_empty() && held.is_none());
        let (evicted, held) = lru.insert_sharing(pat, &d, &second, &second_parts);
        assert!(evicted.is_empty());
        let (shared, shared_parts) = held.unwrap();
        assert!(Arc::ptr_eq(&shared, &first));
        assert!(Arc::ptr_eq(&shared_parts, &first_parts));
        let cost = first_parts.0.len() + first.info().size;
        assert_eq!(lru.usage(), (1, cost));
        assert!(Arc::ptr_eq(&lru.lookup(pat, &d).unwrap().0, &first));
        // Through `pcre2_compile`: racing compiles end up on one pattern.
        let unique = unique_pattern("race");
        free(cached(&unique, &d));
        let handles: Vec<_> = (0..8)
            .map(|_| {
                let p = unique.clone();
                std::thread::spawn(move || {
                    let c = cached(&p, &CompileOptions::default());
                    let re = pattern_of(c);
                    free(c);
                    re
                })
            })
            .collect();
        let pats: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        let c = cached(&unique, &d);
        let kept = pattern_of(c);
        free(c);
        // Every compile that recorded or met an entry shares the kept one;
        // at most the compiles that missed before any insert hold their own.
        assert!(pats.iter().any(|p| Arc::ptr_eq(p, &kept)));
    }

    // A thread's front (#1334) answers the inputs of its entries, as the
    // cache does, and only at the generation they were found at: another
    // generation empties it.
    #[test]
    fn compile_front_answers_identical_inputs_of_its_generation() {
        let d = CompileOptions::default();
        let pat = b"front(a)+";
        let re = Arc::new(Regex::<u8>::new(pat, &d).unwrap());
        let parts = Arc::new(build_tail(&re).unwrap());
        let key = compiled::key::<u8>(pat, &d).unwrap();
        let mut f = compiled::Front::<u8>::new();
        let look = |f: &mut compiled::Front<u8>, units: &[u8], o: &CompileOptions, era| {
            compiled::front_create_in(f, key, units, o, Memctl::DEFAULT, era).map(|r| r.unwrap())
        };
        assert!(look(&mut f, pat, &d, 0).is_none(), "empty front");
        f.put(key, pat, &d, &re, &parts, 0);
        let c = look(&mut f, pat, &d, 0).unwrap();
        assert!(Arc::ptr_eq(&pattern_of(c), &re));
        free(c);
        let caseless = CompileOptions {
            options: cg_pcre2::options::CASELESS,
            ..CompileOptions::default()
        };
        assert!(look(&mut f, pat, &caseless, 0).is_none(), "other options");
        assert!(look(&mut f, b"front(b)+", &d, 0).is_none(), "other units");
        assert!(look(&mut f, pat, &d, 1).is_none(), "another generation");
        assert!(look(&mut f, pat, &d, 1).is_none(), "emptied");
        assert_eq!(Arc::strong_count(&re), 1, "references");
    }

    // A full front records a new entry in place of its oldest.
    #[test]
    fn compile_front_replaces_its_oldest() {
        let d = CompileOptions::default();
        let pat = b"front(c)+";
        let re = Arc::new(Regex::<u8>::new(pat, &d).unwrap());
        let parts = Arc::new(build_tail(&re).unwrap());
        let mut f = compiled::Front::<u8>::new();
        let n = compiled::FRONT_SLOTS as u64;
        for key in 0..=n {
            f.put(key, pat, &d, &re, &parts, 7);
        }
        assert_eq!(Arc::strong_count(&re), 1 + compiled::FRONT_SLOTS);
        let hit = |f: &mut compiled::Front<u8>, key| {
            let r =
                compiled::front_create_in(f, key, pat, &d, Memctl::DEFAULT, 7).map(|r| r.unwrap());
            r.map(free).is_some()
        };
        assert!(!hit(&mut f, 0), "oldest replaced");
        assert!(hit(&mut f, 1) && hit(&mut f, n), "others kept");
    }

    // One front hit in FRONT_REFRESH answers nothing, so the cache's hit
    // keeps the entry its newest; recording that hit again adds nothing.
    #[test]
    fn compile_front_sends_some_hits_on_to_the_cache() {
        let d = CompileOptions::default();
        let pat = b"front(e)+";
        let re = Arc::new(Regex::<u8>::new(pat, &d).unwrap());
        let parts = Arc::new(build_tail(&re).unwrap());
        let key = compiled::key::<u8>(pat, &d).unwrap();
        let mut f = compiled::Front::<u8>::new();
        f.put(key, pat, &d, &re, &parts, 3);
        let hit = |f: &mut compiled::Front<u8>| {
            let r =
                compiled::front_create_in(f, key, pat, &d, Memctl::DEFAULT, 3).map(|r| r.unwrap());
            r.map(free).is_some()
        };
        for _ in 1..compiled::FRONT_REFRESH {
            assert!(hit(&mut f));
        }
        assert!(!hit(&mut f), "sent on to the cache");
        f.put(key, pat, &d, &re, &parts, 3);
        assert_eq!(Arc::strong_count(&re), 2, "recorded once");
        assert!(hit(&mut f));
    }

    // A repeat compile that this thread's front answers takes no lock: it
    // returns while another thread holds the cache's lock, with the
    // cached pattern. In the 16-bit cache, which no other test fills.
    #[test]
    fn compile_front_answers_without_the_cache_lock() {
        use std::sync::mpsc::channel;
        use std::time::Duration;
        let cached16 = |p: &[u16]| {
            let c = compile_cached::<u16>(p, &CompileOptions::default(), Memctl::DEFAULT).unwrap();
            // SAFETY: `c` is a live code object.
            let re = Arc::clone(unsafe { resolve(c) }.unwrap().regex());
            (c, re)
        };
        let free16 = |c: *mut Code<u16>| {
            // SAFETY: `c` is a live code object, not used after.
            unsafe { code_free(c) };
        };
        let pat: Vec<u16> = unique_pattern("lockless")
            .iter()
            .map(|&b| u16::from(b))
            .collect();
        // Compiles until two share a pattern: the second came from the
        // cache, which recorded it in this thread's front.
        let (mut prev, mut prev_re) = cached16(&pat);
        loop {
            let (c, re) = cached16(&pat);
            let shared = Arc::ptr_eq(&prev_re, &re);
            free16(prev);
            (prev, prev_re) = (c, re);
            if shared {
                break;
            }
        }
        let (ready_tx, ready_rx) = channel();
        let (done_tx, done_rx) = channel::<()>();
        let holder = std::thread::spawn(move || {
            let guard = compiled::lock::<u16>();
            ready_tx.send(()).unwrap();
            // Held until the compile returns, or for at most ten seconds.
            let held_through = done_rx.recv_timeout(Duration::from_secs(10)).is_ok();
            drop(guard);
            held_through
        });
        ready_rx.recv().unwrap();
        let (c, re) = cached16(&pat);
        let _ = done_tx.send(());
        assert!(
            holder.join().unwrap(),
            "the compile waited for the cache's lock"
        );
        assert!(Arc::ptr_eq(&re, &prev_re), "the front's pattern");
        free16(c);
        free16(prev);
    }

    // A pattern in this thread's front is freed once the cache evicts it:
    // the eviction moves the generation, and the next compile empties the
    // front. Through `compile_cached`, filling the cache with other
    // patterns. In the 32-bit cache, so that the 8-bit cache, whose sharing
    // other tests count on, never fills.
    #[test]
    fn compile_front_lets_an_evicted_pattern_go() {
        fn units(p: &[u8]) -> Vec<u32> {
            p.iter().map(|&b| u32::from(b)).collect()
        }
        fn cached32(p: &[u32]) -> (*mut Code<u32>, Arc<Regex<u32>>) {
            let c = compile_cached::<u32>(p, &CompileOptions::default(), Memctl::DEFAULT).unwrap();
            // SAFETY: `c` is a live code object.
            let re = Arc::clone(unsafe { resolve(c) }.unwrap().regex());
            (c, re)
        }
        fn free32(c: *mut Code<u32>) {
            // SAFETY: `c` is a live code object, not used after.
            unsafe { code_free(c) };
        }
        let pat = units(&unique_pattern("front"));
        // Compiles until two share a pattern: the second came from the
        // cache, which recorded it in this thread's front.
        let (mut prev, mut prev_re) = cached32(&pat);
        let kept = loop {
            let (c, re) = cached32(&pat);
            let shared = Arc::ptr_eq(&prev_re, &re);
            free32(prev);
            (prev, prev_re) = (c, re);
            if shared {
                break Arc::downgrade(&prev_re);
            }
        };
        free32(prev);
        drop(prev_re);
        // Each pair of compiles of a new pattern may admit it, evicting the
        // least recently used entry: in time, this one. Another thread
        // compiles them, so this thread's front changes only when one of
        // this thread's compiles finds the generation moved and empties it;
        // a compile seen once is never a cache hit, so it records nothing.
        let mut n = 0;
        while kept.strong_count() > 0 {
            assert!(n < 1000, "the front kept an evicted pattern alive");
            std::thread::spawn(|| {
                for _ in 0..64 {
                    let other = units(&unique_pattern("fill"));
                    free32(cached32(&other).0);
                    free32(cached32(&other).0);
                }
            })
            .join()
            .unwrap();
            free32(cached32(&units(&unique_pattern("look"))).0);
            n += 1;
        }
    }

    /// HAProxy's `regex_exec2` on `code`: a match data made from the
    /// pattern, one match and the free. The return code, and
    /// the address of the pattern the match used. The match data comes
    /// from libc (a general context), not the code's allocator, which may
    /// be [`in_slot`]'s.
    fn exec2(code: *const Code, subject: &[u8]) -> (c_int, usize) {
        use crate::context::{pcre2_general_context_create_8, pcre2_general_context_free_8};
        use crate::matching::{pcre2_match_data_create_from_pattern_8, pcre2_match_data_free_8};
        // SAFETY: `code` is a live code object of this test's; the context
        // and the match data are live until freed.
        unsafe {
            let gc = pcre2_general_context_create_8(None, None, ptr::null_mut());
            let md = pcre2_match_data_create_from_pattern_8(code, gc);
            pcre2_general_context_free_8(gc);
            assert!(!md.is_null());
            let rc = crate::matching::pcre2_match_8(
                code,
                subject.as_ptr(),
                subject.len(),
                0,
                0,
                md,
                ptr::null_mut(),
            );
            let used = object::get(md.cast_const())
                .unwrap()
                .code
                .as_ref()
                .map_or(0, |r| Arc::as_ptr(r).addr());
            pcre2_match_data_free_8(md);
            (rc, used)
        }
    }

    /// The registry's pattern for the original at `p`.
    fn registered(p: *const Code) -> Arc<Regex> {
        // SAFETY: `p` is a live original of this test's.
        let hash = unsafe { (*p).tail_hash };
        registry::get_now::<u8>(p.addr(), hash).unwrap()
    }

    /// An original compiled into `slot` (fixed_malloc), so that the next
    /// one compiled there after a free has the same address.
    fn in_slot(slot: &mut [u64], pattern: &[u8]) -> *mut Code {
        // One pointer: a shared reborrow of `slot` after it would take
        // the block's write permission from it (Tree Borrows).
        let base = slot.as_mut_ptr();
        let memctl = Memctl::new(
            Some(MallocPtr(fixed_malloc)),
            Some(FreePtr(fixed_free)),
            base.cast(),
        );
        let p = Code::raw_with_memctl(
            Regex::new(pattern, &CompileOptions::default()).unwrap(),
            memctl,
        );
        assert_eq!(p.addr(), base.addr());
        p
    }

    // A match data made and freed per call borrows the pattern from the
    // thread's cache and gives it back: after the first call, the cache
    // holds the one extra reference and no call changes the count.
    #[test]
    fn a_thread_lends_its_patterns() {
        let code = compile_guarded(b"^/api/v1/orders/[0-9]+$");
        let re = registered(code);
        assert_eq!(
            exec2(code, b"/api/v1/orders/42"),
            (1, Arc::as_ptr(&re).addr())
        );
        // The registry, the thread's cache and `re`.
        assert_eq!(Arc::strong_count(&re), 3);
        for _ in 0..10 {
            assert_eq!(exec2(code, b"/static/logo.png").0, codes::ERROR_NOMATCH);
            assert_eq!(exec2(code, b"/api/v1/orders/7").0, 1);
            assert_eq!(Arc::strong_count(&re), 3);
        }
        // The pattern stays lent while a match data holds it.
        use crate::matching::{pcre2_match_data_create_from_pattern_8, pcre2_match_data_free_8};
        // SAFETY: live objects, each freed once.
        unsafe {
            let md = pcre2_match_data_create_from_pattern_8(code, ptr::null_mut());
            let s = b"/api/v1/orders/1";
            let rc = crate::matching::pcre2_match_8(
                code,
                s.as_ptr(),
                s.len(),
                0,
                0,
                md,
                ptr::null_mut(),
            );
            assert_eq!(rc, 1);
            assert_eq!(Arc::strong_count(&re), 3);
            // A second match data on the same thread meanwhile clones from
            // the registry, and the clone fills the slot.
            assert_eq!(exec2(code, b"/api/v1/orders/9").0, 1);
            assert_eq!(Arc::strong_count(&re), 4);
            pcre2_match_data_free_8(md);
            // The slot is full: md's reference is dropped.
            assert_eq!(Arc::strong_count(&re), 3);
            pcre2_code_free_8(code);
        }
        // The release bumped the epoch: the thread's next lookup drops
        // its slot.
        let other = compile_ok(b"x");
        assert_eq!(exec2(other, b"x").0, 1);
        assert_eq!(Arc::strong_count(&re), 1);
        // SAFETY: live, freed once.
        unsafe { pcre2_code_free_8(other) };
    }

    // A code object freed and another compiled at the same address gets
    // the new pattern from the thread's cache, whether its pattern (and
    // so its tail hash) differs or is the same.
    #[test]
    fn a_thread_cache_follows_the_code_object() {
        let mut slot = vec![0u64; 512];
        let p1 = in_slot(&mut slot, b"(one)");
        assert_eq!(exec2(p1, b"one").0, 2);
        assert_eq!(exec2(p1, b"one").0, 2);
        // SAFETY: p1 is live and not used again.
        unsafe { pcre2_code_free_8(p1) };
        let p2 = in_slot(&mut slot, b"(two)");
        assert_eq!(exec2(p2, b"one").0, codes::ERROR_NOMATCH);
        assert_eq!(exec2(p2, b"two").0, 2);
        let old = registered(p2);
        // SAFETY: p2 is live and not used again.
        unsafe { pcre2_code_free_8(p2) };
        // The same pattern again: the same tail, a new compiled pattern,
        // which the match uses (the thread's slot is of an older epoch).
        let p3 = in_slot(&mut slot, b"(two)");
        let new = registered(p3);
        assert_ne!(Arc::as_ptr(&new), Arc::as_ptr(&old));
        assert_eq!(exec2(p3, b"two"), (2, Arc::as_ptr(&new).addr()));
        assert_eq!(exec2(p3, b"two"), (2, Arc::as_ptr(&new).addr()));
        // SAFETY: frees the registered entry (and nothing, via fixed_free).
        unsafe { pcre2_code_free_8(p3) };
    }

    // The same across threads: a thread whose cache holds a code object
    // that another thread frees and compiles again at the same address
    // gets the new pattern; the cache's references go when the thread
    // exits.
    #[test]
    fn a_thread_cache_follows_frees_on_other_threads() {
        use std::sync::mpsc::channel;
        struct Handed(*mut Code);
        // SAFETY: the code objects are Sync; the pointer is handed over.
        unsafe impl Send for Handed {}
        let mut slot = vec![0u64; 512];
        let p1 = in_slot(&mut slot, b"(one)");
        let first = registered(p1);
        let (to_worker, from_main) = channel::<Handed>();
        let (to_main, from_worker) = channel::<(c_int, c_int, usize)>();
        let worker = std::thread::spawn(move || {
            while let Ok(Handed(p)) = from_main.recv() {
                let (a, _) = exec2(p, b"one");
                let (b, used) = exec2(p, b"two");
                to_main.send((a, b, used)).unwrap();
            }
        });
        to_worker.send(Handed(p1)).unwrap();
        assert_eq!(
            from_worker.recv().unwrap(),
            (2, codes::ERROR_NOMATCH, Arc::as_ptr(&first).addr())
        );
        // The registry, the worker's cache and `first`.
        assert_eq!(Arc::strong_count(&first), 3);
        // SAFETY: p1 is live; the worker is waiting for the next pointer.
        unsafe { pcre2_code_free_8(p1) };
        let p2 = in_slot(&mut slot, b"(two)");
        let second = registered(p2);
        to_worker.send(Handed(p2)).unwrap();
        assert_eq!(
            from_worker.recv().unwrap(),
            (codes::ERROR_NOMATCH, 2, Arc::as_ptr(&second).addr())
        );
        // SAFETY: p2 is live; the worker is waiting.
        unsafe { pcre2_code_free_8(p2) };
        let p3 = in_slot(&mut slot, b"(two)");
        let third = registered(p3);
        to_worker.send(Handed(p3)).unwrap();
        assert_eq!(
            from_worker.recv().unwrap(),
            (codes::ERROR_NOMATCH, 2, Arc::as_ptr(&third).addr())
        );
        assert_eq!(Arc::strong_count(&first), 1);
        assert_eq!(Arc::strong_count(&second), 1);
        assert_eq!(Arc::strong_count(&third), 3);
        drop(to_worker);
        worker.join().unwrap();
        assert_eq!(Arc::strong_count(&third), 2);
        // SAFETY: frees the registered entry (and nothing, via fixed_free).
        unsafe { pcre2_code_free_8(p3) };
    }

    // A slot takes back only the pattern it lent: a match data whose key
    // does not name the pattern it holds (which cg-pcre2 never makes) gives
    // the thread's cache nothing.
    #[test]
    fn a_slot_takes_back_only_its_own_pattern() {
        use crate::matching::{
            pcre2_match_8, pcre2_match_data_create_from_pattern_8, pcre2_match_data_free_8,
        };
        let a = compile_ok(b"a");
        let b = compile_ok(b"b");
        let (re_a, re_b) = (registered(a), registered(b));
        // SAFETY: live objects, each freed once; the match data is not in
        // use while borrowed.
        unsafe {
            let md = pcre2_match_data_create_from_pattern_8(a, ptr::null_mut());
            assert_eq!(
                pcre2_match_8(a, b"a".as_ptr(), 1, 0, 0, md, ptr::null_mut()),
                1
            );
            let m = object::get_mut(md).unwrap();
            assert_eq!(m.code.as_ref().map(Arc::as_ptr), Some(Arc::as_ptr(&re_a)));
            m.code = Some(Arc::clone(&re_b));
            pcre2_match_data_free_8(md);
        }
        assert_eq!(exec2(a, b"a"), (1, Arc::as_ptr(&re_a).addr()));
        assert_eq!(exec2(a, b"b").0, codes::ERROR_NOMATCH);
        // SAFETY: live, freed once.
        unsafe {
            pcre2_code_free_8(a);
            pcre2_code_free_8(b);
        }
    }

    /// How long `a_thread_keeps_many_patterns` and
    /// `a_match_data_used_in_turn_exchanges_its_patterns` run rounds
    /// until one sees the epoch unmoved. A test that compiles in a loop
    /// (`a_recompile_at_the_same_address_is_seen_in_every_order`: about 500
    /// compiles and frees in 0.1 to 0.3 s) can move it during every round
    /// while it runs, so the rounds are bounded by time, not by count.
    const QUIET_WAIT: std::time::Duration = std::time::Duration::from_secs(60);

    // A thread matching 64 code objects in turn (HAProxy's or Varnish's
    // list of URL patterns) keeps every one, since 64 patterns do not fill
    // the `local::SPAN` sets any key may be in (`local`'s tests crowd keys
    // into one set): after a round, its slot holds the pattern. A round during which another
    // test moved the epoch is run again. The compile cache never holds the
    // patterns ([`compile_guarded`]), so its entry is not a fourth reference.
    #[test]
    fn a_thread_keeps_many_patterns() {
        let codes: Vec<_> = (0..64)
            .map(|i| compile_guarded(format!("^/api/v1/w{i}/[0-9]+$").as_bytes()))
            .collect();
        let patterns: Vec<_> = codes.iter().map(|&c| registered(c)).collect();
        let mut quiet = false;
        let deadline = std::time::Instant::now() + QUIET_WAIT;
        while std::time::Instant::now() < deadline {
            let before = registry::epoch::<u8>().0;
            for &c in &codes {
                assert_eq!(exec2(c, b"/static/x.png").0, codes::ERROR_NOMATCH);
            }
            if registry::epoch::<u8>().0 == before {
                quiet = true;
                for (c, re) in codes.iter().zip(&patterns) {
                    // The registry, the thread's cache and `patterns`.
                    assert_eq!(Arc::strong_count(re), 3, "{:#x}", c.addr());
                }
                break;
            }
        }
        assert!(quiet);
        // SAFETY: each is live and freed once.
        unsafe {
            for c in codes {
                pcre2_code_free_8(c);
            }
        }
    }

    // pcre2_match_data_create_from_pattern keeps the pattern it borrowed
    // aside (`lent`), not as the last call's: the block reads as one that
    // has matched nothing until a call takes it, or gives it back for
    // another code object; a call refused before it resolves leaves it.
    #[test]
    fn a_new_match_data_keeps_its_pattern_aside() {
        use crate::matching::{
            pcre2_match_8, pcre2_match_data_create_from_pattern_8, pcre2_match_data_free_8,
        };
        let a = compile_ok(b"(a)");
        let b = compile_ok(b"b");
        let (re_a, re_b) = (registered(a), registered(b));
        let parts = |md: *const crate::matching::MatchData| {
            // SAFETY: `md` is live and not in use.
            let m = unsafe { object::get(md) }.unwrap();
            (
                m.code.as_ref().map(Arc::as_ptr),
                m.lent.as_ref().map(Arc::as_ptr),
            )
        };
        // SAFETY: live objects, each freed once.
        unsafe {
            let md = pcre2_match_data_create_from_pattern_8(a, ptr::null_mut());
            assert_eq!(parts(md.cast_const()), (None, Some(Arc::as_ptr(&re_a))));
            let rc = pcre2_match_8(a, b"a".as_ptr(), 1, 5, 0, md, ptr::null_mut());
            assert_eq!(rc, codes::ERROR_BADOFFSET);
            assert_eq!(parts(md.cast_const()), (None, Some(Arc::as_ptr(&re_a))));
            assert_eq!(
                pcre2_match_8(a, b"a".as_ptr(), 1, 0, 0, md, ptr::null_mut()),
                2
            );
            assert_eq!(parts(md.cast_const()), (Some(Arc::as_ptr(&re_a)), None));
            pcre2_match_data_free_8(md);

            let md = pcre2_match_data_create_from_pattern_8(a, ptr::null_mut());
            assert_eq!(
                pcre2_match_8(b, b"b".as_ptr(), 1, 0, 0, md, ptr::null_mut()),
                1
            );
            assert_eq!(parts(md.cast_const()), (Some(Arc::as_ptr(&re_b)), None));
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(a);
            pcre2_code_free_8(b);
        }
    }

    // One match data used with two code objects in turn (PHP's shape),
    // both with filled slots: each call gives the held pattern back to its
    // slot in the visit that lends the other (`local::exchange`), so
    // neither pattern's count moves. A round during which another test
    // moved the epoch (which empties the thread's slots) is run again.
    #[test]
    fn a_match_data_used_in_turn_exchanges_its_patterns() {
        use crate::matching::{pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_free_8};
        // Past the compile cache, which would share one pattern between
        // equal ones, or hold a reference of its own, and move these counts.
        let a = compile_guarded(b"(exchange-a)");
        let b = compile_guarded(b"exchange-b");
        let (re_a, re_b) = (registered(a), registered(b));
        let counts = || (Arc::strong_count(&re_a), Arc::strong_count(&re_b));
        let held = |md: *const crate::matching::MatchData| {
            // SAFETY: `md` is live and not in use.
            unsafe { object::get(md) }
                .unwrap()
                .code
                .as_ref()
                .map(Arc::as_ptr)
        };
        let mut quiet = false;
        let deadline = std::time::Instant::now() + QUIET_WAIT;
        while std::time::Instant::now() < deadline {
            let before = registry::epoch::<u8>().0;
            // Fill both slots: the registry, the thread's cache and `re_*`.
            assert_eq!(exec2(a, b"exchange-a").0, 2);
            assert_eq!(exec2(b, b"exchange-b").0, 1);
            let mut seen = vec![counts()];
            // SAFETY: live objects; `md` is freed once.
            unsafe {
                let md = pcre2_match_data_create_8(4, ptr::null_mut());
                for _ in 0..10 {
                    let rc =
                        pcre2_match_8(a, b"exchange-a".as_ptr(), 10, 0, 0, md, ptr::null_mut());
                    assert_eq!(rc, 2);
                    assert_eq!(held(md.cast_const()), Some(Arc::as_ptr(&re_a)));
                    seen.push(counts());
                    let rc =
                        pcre2_match_8(b, b"exchange-b".as_ptr(), 10, 0, 0, md, ptr::null_mut());
                    assert_eq!(rc, 1);
                    assert_eq!(held(md.cast_const()), Some(Arc::as_ptr(&re_b)));
                    seen.push(counts());
                }
                pcre2_match_data_free_8(md);
            }
            seen.push(counts());
            if registry::epoch::<u8>().0 == before {
                quiet = true;
                assert!(seen.iter().all(|&c| c == (3, 3)), "{seen:?}");
                break;
            }
        }
        assert!(quiet);
        // SAFETY: each is live and freed once.
        unsafe {
            pcre2_code_free_8(a);
            pcre2_code_free_8(b);
        }
    }

    /// When a test that needs a round with no change of the registry's
    /// epoch gives up: other tests' compiles and frees move it, and each
    /// move empties a match data's cache at its next held miss. A round is
    /// run again until one sees no move, for up to a minute.
    fn quiet_deadline() -> std::time::Instant {
        std::time::Instant::now() + std::time::Duration::from_secs(60)
    }

    /// The patterns a match data's cache ([`MdCache`]) holds.
    fn md_cached(md: *const crate::matching::MatchData) -> usize {
        // SAFETY: `md` is live and not in use.
        let md = unsafe { object::get(md) }.unwrap();
        md.alt
            .as_ref()
            .map_or(0, |c| c.e.iter().filter(|x| x.regex.is_some()).count())
    }

    /// The patterns a match data's cache holds after it was used with
    /// `pats` in turn, each more than once: every pattern but the last,
    /// which the match data holds, up to [`MD_WAYS`] in a set. The sets
    /// follow the process's hash key ([`md_set`]), so the count is
    /// worked out from the patterns' own tail hashes.
    fn md_expected(pats: &[*mut Code]) -> usize {
        let mut sets = [0usize; MD_SETS];
        for &p in &pats[..pats.len() - 1] {
            // SAFETY: `p` is a live original of the test's.
            sets[md_set(unsafe { (*p).tail_hash }, MD_SETS, MD_LEN) / MD_WAYS] += 1;
        }
        sets.iter().map(|&n| n.min(MD_WAYS)).sum()
    }

    // One match data used with 60 code objects in turn (PHP's router):
    // from the second pattern on its cache ([`MdCache`]) parks the pattern
    // it held and gives each one back on the next round with no visit to
    // the thread's cache; every call answers as a match data of its own
    // would, and freeing the match data gives every parked pattern back
    // (each pattern's count is where the round started). A round during
    // which another test moved the epoch is run again.
    #[test]
    fn a_match_data_parks_the_patterns_it_cycles_through() {
        use crate::matching::{pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_free_8};
        let pats: Vec<*mut Code> = (0..60)
            .map(|i| compile_guarded(format!("md-park-{i}-(x)").as_bytes()))
            .collect();
        let subjects: Vec<Vec<u8>> = (0..60)
            .map(|i| format!("md-park-{i}-x").into_bytes())
            .collect();
        let res: Vec<Arc<Regex>> = pats.iter().map(|&p| registered(p)).collect();
        let counts = || res.iter().map(Arc::strong_count).collect::<Vec<_>>();
        let mut quiet = false;
        let deadline = quiet_deadline();
        while std::time::Instant::now() < deadline {
            let before = registry::epoch::<u8>().0;
            for (p, s) in pats.iter().zip(&subjects) {
                assert_eq!(exec2(*p, s).0, 2);
            }
            let start = counts();
            let mut cached = 0;
            // SAFETY: live objects; `md` is freed once.
            unsafe {
                let md = pcre2_match_data_create_8(4, ptr::null_mut());
                for _ in 0..3 {
                    for (p, s) in pats.iter().zip(&subjects) {
                        let rc = pcre2_match_8(*p, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                        assert_eq!(rc, 2);
                        let ov = core::slice::from_raw_parts(
                            crate::matching::pcre2_get_ovector_pointer_8(md),
                            4,
                        );
                        assert_eq!(ov, [0, s.len(), s.len() - 1, s.len()]);
                    }
                }
                cached = cached.max(md_cached(md.cast_const()));
                pcre2_match_data_free_8(md);
            }
            if registry::epoch::<u8>().0 == before {
                quiet = true;
                assert_eq!(cached, md_expected(&pats), "cached");
                assert_eq!(counts(), start);
                break;
            }
            std::thread::yield_now();
        }
        assert!(quiet);
        for p in pats {
            // SAFETY: each is live and freed once.
            unsafe { pcre2_code_free_8(p) };
        }
    }

    // Freed code objects' patterns do not outlive the match data's next
    // change of pattern: the free moves the registry's epoch, so the next
    // held miss gives the cache's patterns back ([`md_flush`]) and this
    // thread's cache drops the ones of older epochs at the same lookup
    // (CR11.md, "The match data's cache").
    #[test]
    fn a_match_data_cache_lets_freed_patterns_go() {
        use crate::matching::{pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_free_8};
        let pats: Vec<*mut Code> = (0..8)
            .map(|i| compile_guarded(format!("md-free-{i}-(x)").as_bytes()))
            .collect();
        let subjects: Vec<Vec<u8>> = (0..8)
            .map(|i| format!("md-free-{i}-x").into_bytes())
            .collect();
        let gone: Vec<std::sync::Weak<Regex>> = pats
            .iter()
            .map(|&p| Arc::downgrade(&registered(p)))
            .collect();
        let other = compile_ok(b"md-free-other-(x)");
        // SAFETY: live objects; each is freed once.
        unsafe {
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            // Another test's compile moves the epoch and empties the cache
            // at the next held miss, so the patterns are parked in rounds
            // until one sees no change; past the free, every check holds
            // whatever the epoch does.
            let mut parked = 0;
            let deadline = quiet_deadline();
            while std::time::Instant::now() < deadline {
                let before = registry::epoch::<u8>().0;
                for (p, s) in pats.iter().zip(&subjects) {
                    assert_eq!(
                        pcre2_match_8(*p, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut()),
                        2
                    );
                }
                if registry::epoch::<u8>().0 == before {
                    parked = md_cached(md.cast_const());
                    break;
                }
                std::thread::yield_now();
            }
            assert!(parked > 0, "parked: got = {parked}, wanted = some");
            for p in pats {
                pcre2_code_free_8(p);
            }
            let s = b"md-free-other-x";
            assert_eq!(
                pcre2_match_8(other, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut()),
                2
            );
            let cached = md_cached(md.cast_const());
            assert_eq!(
                cached, 0,
                "cached after the free: got = {cached}, wanted = 0"
            );
            let alive = gone.iter().filter(|w| w.upgrade().is_some()).count();
            assert_eq!(alive, 0, "freed patterns alive: got = {alive}, wanted = 0");
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(other);
        }
    }

    // `pcre2_dfa_match` does not take the match data's pattern, so it never
    // swaps with the cache; after a free it still gives the cache's
    // patterns back ([`md_expire`]), as a taking call's held miss does.
    #[test]
    fn a_dfa_match_lets_freed_patterns_go() {
        use crate::dfa::pcre2_dfa_match_8;
        use crate::matching::{pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_free_8};
        let pats: Vec<*mut Code> = (0..8)
            .map(|i| compile_ok(format!("md-dfa-{i}-(x)").as_bytes()))
            .collect();
        let subjects: Vec<Vec<u8>> = (0..8)
            .map(|i| format!("md-dfa-{i}-x").into_bytes())
            .collect();
        let other = compile_ok(b"md-dfa-other-(x)");
        let mut ws = [0 as c_int; 100];
        // SAFETY: live objects; each is freed once.
        unsafe {
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            let mut parked = 0;
            let deadline = quiet_deadline();
            while std::time::Instant::now() < deadline {
                let before = registry::epoch::<u8>().0;
                for (p, s) in pats.iter().zip(&subjects) {
                    assert_eq!(
                        pcre2_match_8(*p, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut()),
                        2
                    );
                }
                if registry::epoch::<u8>().0 == before {
                    parked = md_cached(md.cast_const());
                    break;
                }
                std::thread::yield_now();
            }
            assert!(parked > 0, "parked: got = {parked}, wanted = some");
            for p in pats {
                pcre2_code_free_8(p);
            }
            let s = b"md-dfa-other-x";
            let rc = pcre2_dfa_match_8(
                other,
                s.as_ptr(),
                s.len(),
                0,
                0,
                md,
                ptr::null_mut(),
                ws.as_mut_ptr(),
                ws.len(),
            );
            assert_eq!(rc, 1);
            let cached = md_cached(md.cast_const());
            assert_eq!(
                cached, 0,
                "cached after the free: got = {cached}, wanted = 0"
            );
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(other);
        }
    }

    // A compile between rounds moves the epoch, so the next held miss
    // gives the cache's patterns back ([`md_flush`]) and the cache is
    // filled again at the new epoch; every call answers as before.
    #[test]
    fn a_match_data_cache_answers_only_at_its_epoch() {
        use crate::matching::{pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_free_8};
        let a = compile_ok(b"(md-epoch-a)");
        let b = compile_ok(b"md-epoch-(b)");
        // SAFETY: live objects; `md` and `c` are freed once.
        unsafe {
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            for round in 0..4 {
                for _ in 0..3 {
                    assert_eq!(
                        pcre2_match_8(a, b"md-epoch-a".as_ptr(), 10, 0, 0, md, ptr::null_mut()),
                        2
                    );
                    assert_eq!(
                        pcre2_match_8(b, b"md-epoch-b".as_ptr(), 10, 0, 0, md, ptr::null_mut()),
                        2
                    );
                }
                if round % 2 == 0 {
                    // Any compile moves the epoch.
                    let c = compile_ok(format!("md-epoch-c{round}").as_bytes());
                    pcre2_code_free_8(c);
                }
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(a);
            pcre2_code_free_8(b);
        }
    }

    /// Marks every entry `alt` fills as keeping a copy of its pattern's
    /// gate's reject test, as `md_note_quick` would.
    fn md_mark_copies(alt: &mut Option<Box<MdCache<u8>>>) {
        let c = alt.as_mut().unwrap();
        for i in 0..c.fill {
            c.e[i].qstate = Q_COPY;
            c.e[i].qmin = 3;
            c.e[i].qwant = [7, u64::MAX];
            c.e[i].qmask = [0, u64::MAX];
        }
    }

    // An entry hands out its copy of the gate's reject test only for the
    // pattern it handed out, at the epoch it was filled at; a flush forgets
    // every copy, and an entry filled again after one starts with none, so
    // a recycled entry never hands one pattern's copy to another (#1337).
    #[test]
    fn a_match_data_cache_hands_a_copy_only_to_its_pattern() {
        let epoch = 5;
        let a = md_pattern("md-quick-a", 0x2000, 9, epoch);
        let b = md_pattern("md-quick-b", 0x3000, 40, epoch);
        let mut alt = md_holding(&[&a, &b]);
        md_mark_copies(&mut alt);
        let (mut held, mut key) = (None, None);
        let got = md_swap(&mut alt, a.1.addr, a.1.hash, epoch, &mut held, &mut key).unwrap();
        assert_eq!(md_state(&alt), Q_COPY, "the swap copies the entry's state");
        assert!(md_quick(&alt, &got, epoch).is_some(), "a's copy for a");
        assert!(md_quick(&alt, &b.0, epoch).is_none(), "a's copy for b");
        assert!(
            md_quick(&alt, &got, epoch + 1).is_none(),
            "a's copy at a later epoch"
        );
        // The epoch moves: the next swap flushes, and the patterns refill
        // entries from the first.
        let next = epoch + 1;
        let c = md_pattern("md-quick-c", 0x4000, 77, next);
        md_flush(alt.as_mut().unwrap());
        alt.as_mut().unwrap().at = next;
        assert!(
            alt.as_ref()
                .unwrap()
                .e
                .iter()
                .all(|e| e.qstate == Q_UNKNOWN),
            "a flush forgets every copy"
        );
        md_mark_copies(&mut alt);
        alt.as_mut().unwrap().e[0].qstate = Q_COPY;
        let (mut held, mut key) = (Some(c.0.clone()), Some(c.1));
        md_stash(alt.as_mut().unwrap(), &mut held, key, next);
        assert!(held.is_none(), "c parked");
        let cache = alt.as_ref().unwrap();
        assert_eq!(cache.fill, 1);
        assert_eq!(
            cache.e[0].qstate, Q_UNKNOWN,
            "a refilled entry starts with no copy"
        );
        let got = md_swap(&mut alt, c.1.addr, c.1.hash, next, &mut held, &mut key).unwrap();
        assert!(Arc::ptr_eq(&got, &c.0));
        assert_eq!(md_state(&alt), Q_UNKNOWN);
        assert!(
            md_quick(&alt, &got, next).is_none(),
            "c gets no copy it was not given"
        );
        drop_alt(&mut alt);
        drop(got);
    }

    /// A pattern for the match data cache's tests, and its key for the
    /// code object at `addr` with tail hash `hash` at `epoch`.
    fn md_pattern(name: &str, addr: usize, hash: u64, epoch: u64) -> (Arc<Regex<u8>>, RegistryKey) {
        let regex = Arc::new(Regex::new(name.as_bytes(), &CompileOptions::default()).unwrap());
        let key = RegistryKey {
            addr,
            hash,
            epoch,
            regex: regex_addr(&regex),
        };
        (regex, key)
    }

    // `md_room` doubles its room, so entries made one at a time move a
    // logarithmic number of times, not once every two entries (#2550).
    #[test]
    fn a_match_data_cache_doubles_its_room() {
        let mut e: Vec<MdEntry<u8>> = Vec::new();
        let mut moves = 0;
        let mut cap = e.capacity();
        for n in 1..=MD_LEN_MAX {
            assert!(md_room(&mut e, n));
            assert_eq!(e.len(), n);
            if e.capacity() != cap {
                moves += 1;
                cap = e.capacity();
            }
        }
        assert!(
            moves <= 12,
            "{moves} reallocations for {MD_LEN_MAX} entries"
        );
        assert_eq!(e.capacity(), MD_LEN_MAX);
    }

    // A match data used with a few dozen patterns (Apache's 67, one match
    // data per worker thread) makes entries as they come: room for about
    // 130, 8 KiB, beside the 1 KiB index, where every entry was made at
    // once before (32 KiB, #2542). Each pattern is found in its entry.
    #[test]
    fn a_match_data_cache_makes_its_entries_as_patterns_come() {
        let n: usize = 67;
        let epoch = 3;
        let (regex, _) = md_pattern("md-room", 0x1000, 0, epoch);
        let key = |i: usize| RegistryKey {
            addr: 0x20_0000 + 16 * i,
            hash: (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32,
            epoch,
            regex: regex_addr(&regex),
        };
        let mut c = MdCache::new(epoch).unwrap();
        assert_eq!((c.e.len(), c.idx.len()), (0, MD_LEN));
        for i in 0..n {
            let mut held = Some(Arc::clone(&regex));
            md_stash(&mut c, &mut held, Some(key(i)), epoch);
        }
        assert_eq!(c.sets, MD_SETS, "sets");
        assert_eq!(c.fill, c.e.len());
        assert!(c.e.capacity() <= 160, "room for {} entries", c.e.capacity());
        assert_eq!(c.fill, n, "every pattern has an entry");
        for i in 0..n {
            let k = key(i);
            assert_eq!(md_find(&c, k.addr, k.hash), i, "entry {i}");
        }
    }

    // A cache parked with 2,000 keys in turn (libselinux 3.12's file
    // contexts on one match data, #2265) grows its index past its first
    // 128 sets ([`md_grow`]) and finds nearly all of them, where a fixed
    // index kept at most 512; growing keeps each entry's number and key.
    #[test]
    fn a_match_data_cache_grows_for_thousands_of_patterns() {
        let n: usize = 2000;
        let epoch = 3;
        let (regex, _) = md_pattern("md-grow", 0x1000, 0, epoch);
        let key = |i: usize| RegistryKey {
            addr: 0x10_0000 + 16 * i,
            // High bits of a multiply, as uneven over the sets as a keyed
            // hash.
            hash: (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32,
            epoch,
            regex: regex_addr(&regex),
        };
        let mut c = MdCache::new(epoch).unwrap();
        for i in 0..n {
            let mut held = Some(Arc::clone(&regex));
            md_stash(&mut c, &mut held, Some(key(i)), epoch);
        }
        assert_eq!(c.sets, MD_SETS_MAX, "sets");
        assert_eq!(c.idx.len(), MD_LEN_MAX);
        assert_eq!(c.e.len(), c.fill, "entries made as patterns came");
        let found = (0..n)
            .filter(|&i| {
                let k = key(i);
                let w = md_find(&c, k.addr, k.hash);
                w < c.fill && c.e[w].addr == k.addr
            })
            .count();
        assert!(
            found > n * 98 / 100,
            "found: got = {found}, wanted = nearly {n}"
        );
        // Every entry in use is in its set's ways.
        for w in 0..c.fill {
            assert_eq!(md_find(&c, c.e[w].addr, c.e[w].hash), w, "entry {w}");
        }
    }

    /// A cache filled at the first key's epoch, holding each pattern under
    /// its key, in the next entry, with a free way of its key's set.
    fn md_holding(patterns: &[&(Arc<Regex<u8>>, RegistryKey)]) -> Option<Box<MdCache<u8>>> {
        let mut c = MdCache::new(patterns[0].1.epoch).unwrap();
        for (regex, key) in patterns.iter().copied() {
            let n = c.fill;
            let way = (md_set(key.hash, MD_SETS, MD_LEN)
                ..md_set(key.hash, MD_SETS, MD_LEN) + MD_WAYS)
                .find(|&i| c.idx[i] == 0)
                .unwrap();
            c.idx[way] = u16::try_from(n + 1).unwrap();
            assert!(md_room(&mut c.e, n + 1));
            c.e[n] = MdEntry {
                addr: key.addr,
                hash: key.hash,
                regex: Some(regex.clone()),
                next: u32::MAX,
                qmin: 0,
                qstate: Q_UNKNOWN,
                qwant: [0; 2],
                qmask: [0; 2],
            };
            c.fill = n + 1;
        }
        Some(c)
    }

    /// Every entry that holds a pattern holds it under the key `pats` gives
    /// it, and the index finds it there.
    fn md_consistent(
        alt: &Option<Box<MdCache<u8>>>,
        pats: &[&(Arc<Regex<u8>>, RegistryKey)],
    ) -> bool {
        alt.as_ref().is_none_or(|c| {
            c.e[..c.fill].iter().enumerate().all(|(w, x)| {
                x.regex.as_ref().is_none_or(|r| {
                    pats.iter()
                        .find(|(p, _)| Arc::ptr_eq(p, r))
                        .is_some_and(|(_, k)| k.addr == x.addr && k.hash == x.hash)
                        && md_find(c, x.addr, x.hash) == w
                })
            })
        })
    }

    // `md_swap` answers only the address, tail hash and epoch an entry was
    // found as, and only while the entry holds its pattern; a miss leaves
    // the match data's key alone.
    #[test]
    fn a_match_data_cache_answers_only_its_key() {
        let (addr, hash, epoch) = (0x1000, 5, 7);
        let a = md_pattern("md-key-a", addr, hash, epoch);
        for (x, h, e) in [
            (addr + 16, hash, epoch),
            (addr, hash + MD_SETS as u64, epoch),
            (addr, hash, epoch + 1),
        ] {
            let mut alt = md_holding(&[&a]);
            let (mut held, mut key) = (None, None);
            assert!(
                md_swap(&mut alt, x, h, e, &mut held, &mut key).is_none(),
                "{x:#x} {h} {e}: got = an answer, wanted = none"
            );
            assert!(
                key.is_none(),
                "{x:#x} {h} {e}: key: got = {key:?}, wanted = None"
            );
        }
        let mut alt = md_holding(&[&a]);
        let (mut held, mut key) = (None, None);
        let got = md_swap(&mut alt, addr, hash, epoch, &mut held, &mut key).unwrap();
        assert!(
            Arc::ptr_eq(&got, &a.0),
            "answer: got = another pattern, wanted = a"
        );
        assert_eq!(key, Some(a.1), "key: got = {key:?}, wanted = a's");
        // Taken out, the entry answers no more.
        let (mut held, mut key) = (None, None);
        assert!(
            md_swap(&mut alt, addr, hash, epoch, &mut held, &mut key).is_none(),
            "taken: got = an answer, wanted = none"
        );
        assert!(key.is_none(), "taken: key: got = {key:?}, wanted = None");
    }

    // The held pattern goes back to the entry it came from only when that
    // entry's key names it; another pattern is placed under its own key.
    #[test]
    fn a_match_data_cache_puts_back_only_the_pattern_an_entry_names() {
        let epoch = 3;
        let q = md_pattern("md-back-q", 0x2000, 9, epoch);
        let p = md_pattern("md-back-p", 0x3000, 40, epoch);
        let r = md_pattern("md-back-r", 0x4000, 77, epoch);
        let mut alt = md_holding(&[&q, &r]);
        // `q` was taken: its entry is the cache's `out`, now empty.
        let (mut held, mut key) = (None, None);
        md_swap(&mut alt, q.1.addr, q.1.hash, epoch, &mut held, &mut key).unwrap();
        // The match data holds `p` instead (found elsewhere), and asks for `r`.
        let (mut held, mut key) = (Some(p.0.clone()), Some(p.1));
        let got = md_swap(&mut alt, r.1.addr, r.1.hash, epoch, &mut held, &mut key).unwrap();
        assert!(
            Arc::ptr_eq(&got, &r.0),
            "answer: got = another pattern, wanted = r"
        );
        assert!(held.is_none(), "held: got = a pattern, wanted = None");
        assert!(
            md_consistent(&alt, &[&q, &p, &r]),
            "entries: got = a pattern under another's key, wanted = each under its own"
        );
        // `p` was placed under its key, and answers.
        let (mut held, mut key) = (None, None);
        let got = md_swap(&mut alt, p.1.addr, p.1.hash, epoch, &mut held, &mut key).unwrap();
        assert!(
            Arc::ptr_eq(&got, &p.0),
            "p: got = another pattern, wanted = p"
        );
    }

    // A miss parks the held pattern only when its key names it at this
    // epoch: one found at an earlier epoch, or under another pattern's key,
    // stays with the match data for this thread's cache.
    #[test]
    fn a_match_data_cache_parks_only_a_held_pattern_of_this_epoch() {
        let epoch = 11;
        let a = md_pattern("md-park-a", 0x5000, 21, epoch);
        let (b, b_key) = md_pattern("md-park-b", 0x6000, 22, epoch);
        let other = md_pattern("md-park-o", 0x7000, 22, epoch);
        for (name, key) in [
            (
                "an earlier epoch",
                RegistryKey {
                    epoch: epoch - 1,
                    ..b_key
                },
            ),
            ("another pattern's key", other.1),
            ("no key", b_key),
        ] {
            let mut alt = md_holding(&[&a]);
            let mut held = Some(b.clone());
            let mut key = if name == "no key" { None } else { Some(key) };
            assert!(
                md_swap(&mut alt, 0x8000, 23, epoch, &mut held, &mut key).is_none(),
                "{name}: got = an answer, wanted = none"
            );
            assert!(held.is_some(), "{name}: held: got = parked, wanted = kept");
            assert!(
                md_consistent(&alt, &[&a]),
                "{name}: entries: got = a pattern under another's key, wanted = each under its own"
            );
        }
        // At this epoch, under its own key, it is parked and answers.
        let mut alt = md_holding(&[&a]);
        let (mut held, mut key) = (Some(b.clone()), Some(b_key));
        assert!(
            md_swap(&mut alt, 0x8000, 23, epoch, &mut held, &mut key).is_none(),
            "own key: got = an answer, wanted = none"
        );
        assert!(held.is_none(), "own key: held: got = kept, wanted = parked");
        let (mut held, mut key) = (None, None);
        let got = md_swap(&mut alt, b_key.addr, b_key.hash, epoch, &mut held, &mut key).unwrap();
        assert!(
            Arc::ptr_eq(&got, &b),
            "parked: got = another pattern, wanted = b"
        );
    }

    // A match data that goes through its patterns in one order finds each
    // in the entry after the last one's (`next`), without the index:
    // entries are filled in the order the patterns were first parked, and
    // each entry learns the one taken after it.
    #[test]
    fn a_match_data_cache_learns_the_next_entry() {
        let epoch = 17;
        let pats: Vec<(Arc<Regex<u8>>, RegistryKey)> = (0..3)
            .map(|k| {
                md_pattern(
                    &format!("md-next-{k}"),
                    0x9000 + 0x100 * k,
                    50 + k as u64,
                    epoch,
                )
            })
            .collect();
        let mut alt = md_holding(&pats.iter().collect::<Vec<_>>());
        let (mut held, mut key) = (None, None);
        for round in 0..2 {
            for (k, (regex, key_k)) in pats.iter().enumerate() {
                let got = md_swap(&mut alt, key_k.addr, key_k.hash, epoch, &mut held, &mut key);
                assert!(
                    got.as_ref().is_some_and(|g| Arc::ptr_eq(g, regex)),
                    "round {round}, {k}: got = no answer, wanted = its pattern"
                );
                held = got;
            }
        }
        let c = alt.as_ref().unwrap();
        assert_eq!(
            (c.e[0].next, c.e[1].next, c.e[2].next),
            (1, 2, 0),
            "next: got = {:?}, wanted = each entry naming the one after it",
            (c.e[0].next, c.e[1].next, c.e[2].next)
        );
        // The index is not needed for a predicted entry: with it cleared,
        // the cycle still answers.
        let c = alt.as_mut().unwrap();
        c.idx = vec![0; c.idx.len()];
        for (k, (regex, key_k)) in pats.iter().enumerate() {
            let got = md_swap(&mut alt, key_k.addr, key_k.hash, epoch, &mut held, &mut key);
            assert!(
                got.as_ref().is_some_and(|g| Arc::ptr_eq(g, regex)),
                "no index, {k}: got = no answer, wanted = its pattern"
            );
            held = got;
        }
    }

    // The inlined steady state of a cycle puts the held pattern back in
    // its entry and records the answer's key; a held pattern that is not
    // the one taken from `out` is left to `md_take_rest`.
    #[test]
    fn the_inlined_swap_puts_the_held_pattern_back() {
        let epoch = 23;
        let pats: Vec<(Arc<Regex<u8>>, RegistryKey)> = (0..3)
            .map(|k| {
                md_pattern(
                    &format!("md-back-{k}"),
                    0xa000 + 0x100 * k,
                    70 + k as u64,
                    epoch,
                )
            })
            .collect();
        let mut alt = md_holding(&pats.iter().collect::<Vec<_>>());
        let (mut held, mut key) = (None, None);
        for _ in 0..2 {
            for (_, key_k) in pats.iter() {
                held = md_swap(&mut alt, key_k.addr, key_k.hash, epoch, &mut held, &mut key);
            }
        }
        for (k, (regex, key_k)) in pats.iter().enumerate() {
            held = md_swap(&mut alt, key_k.addr, key_k.hash, epoch, &mut held, &mut key);
            assert!(
                held.as_ref().is_some_and(|g| Arc::ptr_eq(g, regex)),
                "{k}: got = no answer, wanted = its pattern"
            );
            assert_eq!(
                key,
                Some(*key_k),
                "{k}: key: got = {key:?}, wanted = {key_k:?}"
            );
            let c = alt.as_ref().unwrap();
            assert_eq!((c.out, c.out_regex), (k, regex_addr(regex)), "{k}: out");
            for (j, (other, _)) in pats.iter().enumerate() {
                let kept = c.e[j].regex.as_ref().is_some_and(|g| Arc::ptr_eq(g, other));
                assert_eq!(
                    kept,
                    j != k,
                    "{k}: entry {j} holds its pattern: got = {kept}, wanted = {}",
                    j != k
                );
            }
        }
        // A held pattern that is not `out`'s does not go into `out`'s entry.
        let (stranger, stranger_key) = md_pattern("md-back-stranger", 0xa800, 99, epoch);
        let mut held = Some(stranger.clone());
        let mut key = Some(stranger_key);
        let out = alt.as_ref().unwrap().out;
        let next = &pats[(out + 1) % pats.len()].1;
        let got = md_swap(&mut alt, next.addr, next.hash, epoch, &mut held, &mut key);
        assert!(
            got.is_some(),
            "stranger: got = no answer, wanted = the next pattern"
        );
        let c = alt.as_ref().unwrap();
        let took = c.e[out]
            .regex
            .as_ref()
            .is_some_and(|g| Arc::ptr_eq(g, &stranger));
        assert!(!took, "stranger: got = in entry {out}, wanted = not there");
    }

    // Four patterns whose tail hashes share a set are all kept, and each
    // answers: PHP's router's 60 patterns over 128 sets put three in one set
    // about twice per process, which two ways sent to the thread's cache.
    #[test]
    fn a_match_data_cache_set_keeps_four_patterns() {
        let epoch = 19;
        let four: Vec<(Arc<Regex<u8>>, RegistryKey)> = (0..4)
            .map(|k| {
                md_pattern(
                    &format!("md-four-{k}"),
                    0x7100 + 0x100 * k,
                    40 + (k * MD_SETS) as u64,
                    epoch,
                )
            })
            .collect();
        let mut alt = md_holding(&four.iter().collect::<Vec<_>>());
        for (k, (regex, key_k)) in four.iter().enumerate() {
            let (mut held, mut key) = (None, None);
            let got = md_swap(&mut alt, key_k.addr, key_k.hash, epoch, &mut held, &mut key);
            assert!(
                got.is_some_and(|g| Arc::ptr_eq(&g, regex)),
                "{k}: got = no answer, wanted = its pattern"
            );
        }
    }

    // A compile at a free address leaves the registry's epoch where it
    // was (#1282). Other tests' frees can move it meanwhile, so a try
    // that saw it move is tried again.
    #[test]
    fn a_compile_at_a_free_address_leaves_the_epoch() {
        let mut kept = Vec::new();
        let mut still = false;
        for i in 0..100 {
            let before = registry::epoch::<u8>().0;
            kept.push(compile_ok(format!("epoch-still-{i}-(x)").as_bytes()));
            if registry::epoch::<u8>().0 == before {
                still = true;
                break;
            }
            std::thread::yield_now();
        }
        assert!(
            still,
            "every compile moved the epoch, wanted one that did not"
        );
        for p in kept {
            // SAFETY: each is live and freed once.
            unsafe { pcre2_code_free_8(p) };
        }
    }

    // Patterns parked across many sets, through the match path, are all
    // given back once the epoch moves: the flush visits every entry in
    // use (#1282).
    #[test]
    fn a_match_data_cache_flush_gives_back_every_set() {
        let epoch = 21;
        let pats: Vec<(Arc<Regex<u8>>, RegistryKey)> = (0..40)
            .map(|k| {
                md_pattern(
                    &format!("md-flush-{k}"),
                    0x9000 + 0x100 * k,
                    50 + 3 * k as u64,
                    epoch,
                )
            })
            .collect();
        let mut alt = None;
        for w in pats.windows(2) {
            let (mut held, mut key) = (Some(w[0].0.clone()), Some(w[0].1));
            assert!(
                md_swap(
                    &mut alt,
                    w[1].1.addr,
                    w[1].1.hash,
                    epoch,
                    &mut held,
                    &mut key
                )
                .is_none()
            );
            assert!(held.is_none(), "held: got = kept, wanted = parked");
        }
        for (k, (regex, _)) in pats[..pats.len() - 1].iter().enumerate() {
            assert_eq!(
                Arc::strong_count(regex),
                2,
                "{k}: count: got = not parked, wanted = parked"
            );
        }
        let (mut held, mut key) = (None, None);
        assert!(md_swap(&mut alt, 0x8000, 7, epoch + 1, &mut held, &mut key).is_none());
        for (k, (regex, _)) in pats.iter().enumerate() {
            assert_eq!(
                Arc::strong_count(regex),
                1,
                "{k}: count: got = held by the cache, wanted = given back"
            );
        }
        assert!(alt.as_ref().is_some_and(|c| c.fill == 0));
    }

    // A held pattern whose set is full of patterns of this epoch stays with
    // the match data: the cache never evicts. A cache filled at an earlier
    // epoch gives every pattern back first, and the held one is parked.
    #[test]
    fn a_match_data_cache_never_evicts_a_pattern_of_this_epoch() {
        let epoch = 13;
        let (b, b_key) = md_pattern("md-full-b", 0x6000, 30, epoch);
        // A pattern for each of the set's ways.
        let fill: Vec<(Arc<Regex<u8>>, RegistryKey)> = (0..MD_WAYS)
            .map(|k| {
                md_pattern(
                    &format!("md-full-{k}"),
                    0x6100 + 0x100 * k,
                    30 + ((k + 1) * MD_SETS) as u64,
                    epoch,
                )
            })
            .collect();
        let all: Vec<&(Arc<Regex<u8>>, RegistryKey)> = fill.iter().collect();
        let mut alt = md_holding(&all);
        let (mut held, mut key) = (Some(b.clone()), Some(b_key));
        assert!(
            md_swap(&mut alt, 0x8000, 31, epoch, &mut held, &mut key).is_none(),
            "full: got = an answer, wanted = none"
        );
        assert!(held.is_some(), "full: held: got = parked, wanted = kept");
        for (k, (regex, key_k)) in fill.iter().enumerate() {
            let (mut held, mut key) = (None, None);
            let got = md_swap(&mut alt, key_k.addr, key_k.hash, epoch, &mut held, &mut key);
            assert!(
                got.is_some_and(|g| Arc::ptr_eq(&g, regex)),
                "{k}: got = evicted, wanted = kept"
            );
        }
        let mut alt = md_holding(&all);
        let (mut held, mut key) = (Some(b.clone()), Some(b_key));
        assert!(
            md_swap(&mut alt, 0x8000, 31, epoch + 1, &mut held, &mut key).is_none(),
            "later epoch: got = an answer, wanted = none"
        );
        assert!(
            held.is_some(),
            "later epoch: held: got = parked, wanted = kept (its key is older)"
        );
        for (k, (regex, key_k)) in fill.iter().enumerate() {
            assert_eq!(
                Arc::strong_count(regex),
                1,
                "{k}: count: got = held by the cache, wanted = given back"
            );
            let (mut held, mut key) = (None, None);
            let got = md_swap(
                &mut alt,
                key_k.addr,
                key_k.hash,
                epoch + 1,
                &mut held,
                &mut key,
            );
            assert!(got.is_none(), "{k}: got = an answer, wanted = none");
        }
        let b_later = RegistryKey {
            epoch: epoch + 1,
            ..b_key
        };
        let (mut held, mut key) = (Some(b.clone()), Some(b_later));
        assert!(md_swap(&mut alt, 0x8000, 31, epoch + 1, &mut held, &mut key).is_none());
        assert!(
            held.is_none(),
            "this epoch: held: got = kept, wanted = parked"
        );
        // The cache is filled at the later epoch now, and answers.
        let (mut held, mut key) = (None, None);
        let got = md_swap(&mut alt, 0x6000, 30, epoch + 1, &mut held, &mut key);
        assert!(
            got.is_some_and(|g| Arc::ptr_eq(&g, &b)),
            "this epoch: got = no answer, wanted = b"
        );
    }

    // The cache is made for the first held pattern found at this epoch, and
    // not for one found at an earlier epoch (compile churn).
    #[test]
    fn a_match_data_makes_its_cache_for_a_pattern_of_this_epoch() {
        let epoch = 17;
        let (b, b_key) = md_pattern("md-make-b", 0x6000, 50, epoch);
        let mut alt = None;
        let (mut held, mut key) = (
            Some(b.clone()),
            Some(RegistryKey {
                epoch: epoch - 1,
                ..b_key
            }),
        );
        assert!(
            md_swap(&mut alt, 0x8000, 51, epoch, &mut held, &mut key).is_none(),
            "earlier: got = an answer, wanted = none"
        );
        assert!(alt.is_none(), "earlier: cache: got = made, wanted = none");
        assert!(held.is_some(), "earlier: held: got = parked, wanted = kept");
        let (mut held, mut key) = (Some(b.clone()), Some(b_key));
        assert!(
            md_swap(&mut alt, 0x8000, 51, epoch, &mut held, &mut key).is_none(),
            "this epoch: got = an answer, wanted = none"
        );
        assert!(
            alt.is_some(),
            "this epoch: cache: got = none, wanted = made"
        );
        assert!(
            held.is_none(),
            "this epoch: held: got = kept, wanted = parked"
        );
    }
    /// Every order of `a` steps on one thread and `b` on another, each as
    /// the list of which thread runs each step (`true` for the first).
    fn interleavings(a: usize, b: usize) -> Vec<Vec<bool>> {
        if a == 0 || b == 0 {
            return vec![vec![a > 0; a + b]];
        }
        let mut out = Vec::new();
        for (first, rest) in [
            (true, interleavings(a - 1, b)),
            (false, interleavings(a, b - 1)),
        ] {
            for mut order in rest {
                order.insert(0, first);
                out.push(order);
            }
        }
        out
    }

    // RG1 (verus/theorems/CR11.md, "Why a slot is sound"): one thread's
    // match calls (a match data made from the pattern, two matches, its
    // free, then a match data made per call) in every order against
    // another thread's calls and its frees and recompiles of the code
    // object at the same address, once with another pattern and once with
    // the same one (the same tail hash). Each call uses the pattern of the
    // code object live at that moment, never a freed one, and once both
    // threads have looked again nothing keeps a freed pattern alive.
    #[test]
    fn a_recompile_at_the_same_address_is_seen_in_every_order() {
        // miri: no-seeds. It enumerates its interleavings itself, and
        // each seed costs about 95 s under Miri (ci/miri.sh).
        use crate::matching::{pcre2_match_8, pcre2_match_data_free_8};
        use std::sync::Weak;
        use std::sync::mpsc::channel;
        struct Handed(*mut Code);
        // SAFETY: the code objects are Sync; the pointer is handed over.
        unsafe impl Send for Handed {}
        /// The first thread's steps: make a match data from the pattern,
        /// match with it twice, free it, then `exec2`.
        const A: [u8; 5] = *b"cmmfe";
        /// The second thread's: `exec2`, recompile, `exec2`, recompile,
        /// `exec2`.
        const B: [u8; 5] = *b"erere";
        let texts: [&[u8]; 3] = [b"(one)", b"(two)", b"(two)"];
        let addr_of = |r: Option<&Arc<Regex>>| r.map_or(0, |r| Arc::as_ptr(r).addr());
        let orders = interleavings(A.len(), B.len());
        assert_eq!(orders.len(), 252);
        // Under Miri, which runs each order thousands of times slower,
        // every 25th order (11 of the 252, from the first).
        let stride = if cfg!(miri) { 25 } else { 1 };
        for order in orders.into_iter().step_by(stride) {
            let mut slot = vec![0u64; 512];
            let mut generation = 0;
            let mut p = in_slot(&mut slot, texts[0]);
            let mut gone: Vec<Weak<Regex>> = Vec::new();
            let (to_a, from_main) = channel::<(u8, Handed)>();
            let (to_main, from_a) = channel::<(c_int, usize)>();
            let a = std::thread::spawn(move || {
                let mut md = ptr::null_mut();
                while let Ok((step, Handed(code))) = from_main.recv() {
                    // SAFETY: `code` is live while the other thread waits
                    // for this reply; `md` is this thread's, freed once.
                    let got = unsafe {
                        match step {
                            b'c' => {
                                use crate::context::{
                                    pcre2_general_context_create_8, pcre2_general_context_free_8,
                                };
                                use crate::matching::pcre2_match_data_create_from_pattern_8;
                                let gc =
                                    pcre2_general_context_create_8(None, None, ptr::null_mut());
                                md = pcre2_match_data_create_from_pattern_8(code, gc);
                                pcre2_general_context_free_8(gc);
                                assert!(!md.is_null());
                                (
                                    0,
                                    addr_of(object::get(md.cast_const()).unwrap().lent.as_ref()),
                                )
                            }
                            b'm' => {
                                let s = b"two";
                                let rc = pcre2_match_8(
                                    code,
                                    s.as_ptr(),
                                    s.len(),
                                    0,
                                    0,
                                    md,
                                    ptr::null_mut(),
                                );
                                (
                                    rc,
                                    addr_of(object::get(md.cast_const()).unwrap().code.as_ref()),
                                )
                            }
                            b'f' => {
                                pcre2_match_data_free_8(md);
                                (0, 0)
                            }
                            _ => exec2(code, b"two"),
                        }
                    };
                    to_main.send(got).unwrap();
                }
            });
            let (mut ia, mut ib) = (0, 0);
            for on_a in &order {
                let want_rc = if generation == 0 {
                    codes::ERROR_NOMATCH
                } else {
                    2
                };
                let live = registered(p);
                let want = Arc::as_ptr(&live).addr();
                drop(live);
                if *on_a {
                    let step = A[ia];
                    ia += 1;
                    to_a.send((step, Handed(p))).unwrap();
                    let got = from_a.recv().unwrap();
                    let wanted = match step {
                        b'c' => (0, want),
                        b'f' => (0, 0),
                        _ => (want_rc, want),
                    };
                    assert_eq!(got, wanted, "step {step} on the first thread in {order:?}");
                    continue;
                }
                let step = B[ib];
                ib += 1;
                if step == b'e' {
                    assert_eq!(
                        exec2(p, b"two"),
                        (want_rc, want),
                        "exec2 on the second thread in {order:?}"
                    );
                    continue;
                }
                gone.push(Arc::downgrade(&registered(p)));
                // SAFETY: `p` is live, and the first thread is waiting.
                unsafe { pcre2_code_free_8(p) };
                generation += 1;
                p = in_slot(&mut slot, texts[generation]);
            }
            drop(to_a);
            a.join().unwrap();
            // This thread's next look drops its slots of older epochs.
            assert_eq!(exec2(p, b"two").0, 2);
            assert!(
                gone.iter().all(|w| w.strong_count() == 0),
                "a freed pattern kept in {order:?}"
            );
            // SAFETY: frees the registered entry (and nothing, via fixed_free).
            unsafe { pcre2_code_free_8(p) };
        }
    }

    /// How many of `tables`' 19 locks (16 shards, `cache`, `invalid`,
    /// `compiled`) another thread finds free, poisoned or not.
    pub(crate) fn free_locks<U: Unit>(tables: &'static Tables<U>) -> usize {
        use std::sync::TryLockError::WouldBlock;
        std::thread::scope(|s| {
            s.spawn(|| {
                registry::free_shards(&tables.registry)
                    + usize::from(!matches!(tables.cache.try_lock(), Err(WouldBlock)))
                    + usize::from(!matches!(tables.invalid.try_lock(), Err(WouldBlock)))
                    + usize::from(!matches!(tables.compiled.try_lock(), Err(WouldBlock)))
            })
            .join()
            .unwrap()
        })
    }

    // The fork handlers' locks (#1614, crate::fork): `hold` takes every
    // shard's write lock and the three cache locks, a poisoned one too, and
    // dropping what it took (the parent and child handlers) frees them and
    // keeps the caches. On tables of the test's own, so no other test's
    // locks or caches are touched.
    #[test]
    fn the_fork_handlers_hold_every_lock_until_dropped() {
        // In a static, so that Miri's leak check does not count it.
        static TABLES: std::sync::LazyLock<Tables<u8>> = std::sync::LazyLock::new(Tables::default);
        let tables: &'static Tables<u8> = &TABLES;
        let re = Arc::new(Regex::new(b"a+b", &CompileOptions::default()).unwrap());
        tables.cache.lock().unwrap().insert(b"tail", 1, &re);
        // Poison the `invalid` lock.
        let poisoner = std::thread::spawn(|| {
            let _g = tables.invalid.lock().unwrap();
            panic!("poisons the lock");
        });
        assert!(poisoner.join().is_err());
        assert!(tables.invalid.is_poisoned());
        assert_eq!(free_locks(tables), 19);

        for _ in 0..2 {
            let held = tables.hold();
            assert!(held.is_some(), "the guards' room was allocated");
            assert_eq!(free_locks(tables), 0);
            drop(held);
            assert_eq!(free_locks(tables), 19);
            assert_eq!(tables.cache.lock().unwrap().usage().0, 1);
        }
    }

    // #1614 end to end: a threaded process forks while another thread
    // holds a side-table lock, and the child, which compiles and frees,
    // does not hang on the lock it inherited. The prepare handler makes
    // the fork wait for the lock and the child handler releases it in the
    // child. Without the handlers (or without the child's), the child
    // waits forever and its alarm kills it, so the test cannot hang. The
    // handlers come only from the library's first use
    // (`width::tables_init`); no test calls `fork::register`.
    #[cfg(all(target_os = "linux", not(miri)))]
    #[test]
    fn a_child_forked_while_another_thread_holds_a_lock_does_not_hang() {
        unsafe extern "C" {
            fn fork() -> c_int;
            fn waitpid(pid: c_int, status: *mut c_int, options: c_int) -> c_int;
            fn alarm(seconds: u32) -> u32;
            fn _exit(status: c_int) -> !;
        }
        let (code, rc, _) = compile_rc(b"x".as_ptr(), 1, 0);
        assert!(!code.is_null(), "rc {rc}");
        // SAFETY: a code object from pcre2_compile_8, freed once.
        unsafe { pcre2_code_free_8(code) };
        let tables = <u8 as Unit>::code_tables();
        let (locked, go) = std::sync::mpsc::channel();
        let holder = std::thread::spawn(move || {
            let _g = mutex_lock(&tables.compiled);
            locked.send(()).unwrap();
            std::thread::sleep(std::time::Duration::from_millis(200));
        });
        go.recv().unwrap();
        // SAFETY: the child runs only this branch's calls and leaves by
        // `_exit`, never returning into the test harness.
        let pid = unsafe { fork() };
        if pid == 0 {
            // SAFETY: `alarm` and `_exit` take no pointers; the pattern is
            // valid for its length, and the code is freed once.
            unsafe {
                alarm(5);
                let p = b"fork-child-(a|b)+";
                let (code, _, _) = compile_rc(p.as_ptr(), p.len(), 0);
                if code.is_null() {
                    _exit(1);
                }
                pcre2_code_free_8(code);
                _exit(0);
            }
        }
        assert!(pid > 0, "fork failed");
        let mut status: c_int = -1;
        // SAFETY: `status` is a valid out-parameter.
        let r = unsafe { waitpid(pid, &raw mut status, 0) };
        holder.join().unwrap();
        assert_eq!(r, pid);
        // 0 is a clean exit; 14 is SIGALRM (the child hung).
        assert_eq!(status, 0, "the child's wait status");
    }
}

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/code.rs"]
mod kani_proofs;
