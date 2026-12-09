//! Object headers, the general context allocator and the caller-buffer
//! writer (design 5.3 rules 4 and 8, design 6 rule 11).
//!
//! Every object handed to C (`pcre2_match_data` and the contexts) is a
//! `#[repr(C)]` struct whose first field is a `u64` magic word and which
//! carries the [`Memctl`] its block was allocated with. The magic word
//! names the object's kind and its code-unit width (`width::magic`), so
//! an object of one width is refused by every other width's functions.
//! `pcre2_code` has a magic word too, but its block is variable-length
//! and may be a bytewise copy, so `code.rs` borrows and frees it itself.
//! [`into_raw`] allocates the block with that allocator (the user's
//! `malloc` from a general context, or libc `malloc`, as upstream), and
//! [`free`] drops the object and returns the block to the matching `free`.
//! Only these outer blocks use the user's allocator; everything an object
//! owns (the compiled `Regex`, the ovector, match state) is on Rust's
//! global allocator (design 5.3 rule 8).
//!
//! Entry points borrow objects only through [`get`] and [`get_mut`], which
//! check NULL and the magic word, and free them only through [`free`],
//! which overwrites the magic first. A foreign pointer or a freed object
//! (whose magic is gone) is then refused with `PCRE2_ERROR_BADMAGIC`
//! instead of being used, which catches type confusion and some
//! use-after-free cheaply.
//!
//! Every write into a caller-supplied buffer goes through [`OutBuf`], which
//! never writes past the capacity the caller declared.

use core::ffi::{c_int, c_void};
use core::ptr;

use crate::width::{self, Unit};
use cg_pcre2::budget;
#[cfg(verus_keep_ghost)]
use cg_pcre2::budget::spec_capacity;
use cg_pcre2::codes;
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, PointsToRaw, ptr_mut_write, ptr_ref};

verus! {

/// Written over the magic word just before an object is freed.
// The bytes "pcre3xx\0"; Verus does not evaluate from_be_bytes, so the
// value is not stated (verus/theorems/CE4.md, S-ce7).
#[verifier::external_body]
pub(crate) const DEAD_MAGIC: u64 = u64::from_be_bytes(*b"pcre3xx\0");

} // verus!

/// `void *(*private_malloc)(size_t, void *)`. `C-unwind`, as every
/// pointer to the caller's code: an unwind out of it (`pthread_exit`) is
/// then defined, and stops at the entry point's guard (design 5.3 rule 1).
pub(crate) type MallocFn = unsafe extern "C-unwind" fn(usize, *mut c_void) -> *mut c_void;
/// `void (*private_free)(void *, void *)`
pub(crate) type FreeFn = unsafe extern "C-unwind" fn(*mut c_void, *mut c_void);

width::fn_ptr! {
    /// A [`MallocFn`] as a value verified code can store and move
    /// (`ExMallocPtr`): only [`Memctl`]'s trusted methods call it.
    pub struct MallocPtr(MallocFn);
}

width::fn_ptr! {
    /// A [`FreeFn`] as a value verified code can store and move
    /// (`ExFreePtr`).
    pub struct FreePtr(FreeFn);
}

verus! {

// C function pointers, which Verus does not model: verified code moves
// them as opaque values (S-rf1, RF1.md). Ordinary builds never construct these.
// Verus asks a proxy to be as visible as its type, which is `pub` as the
// exports name it (context.rs re-exports it); the proxy is not.
#[allow(dead_code, unreachable_pub)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMallocPtr(MallocPtr);

#[allow(dead_code, unreachable_pub)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFreePtr(FreePtr);

} // verus!

unsafe extern "C" {
    /// libc `malloc`, upstream's default allocator.
    #[link_name = "malloc"]
    fn libc_malloc(size: usize) -> *mut c_void;
    /// libc `free`.
    #[link_name = "free"]
    fn libc_free(block: *mut c_void);
}

verus! {

/// The alignment libc `malloc`'s contract gives every block: challoc's
/// quantum in its `quantum8` build (its `quantum16` build, and glibc on
/// 64-bit targets, give 16). cg-pcre2 relies on none of it: `into_raw` checks
/// the alignment it needs.
pub(crate) open spec fn libc_align() -> int {
    8
}

/// A block libc `malloc` handed out: its address, its size and the
/// permission to its `size` bytes. Linear: one per block, from
/// [`c_malloc`] (or the C-caller premise [`c_claim`]), used up by
/// [`c_free`], so a block is freed at most once and its bytes are not
/// reached after.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct LibcBlock {
    ghost ptr: *mut c_void,
    ghost size: nat,
    tracked mem: PointsToRaw,
}

impl LibcBlock {
    /// The block's address.
    pub(crate) closed spec fn ptr(self) -> *mut c_void {
        self.ptr
    }

    /// The block's size, as requested.
    pub(crate) closed spec fn size(self) -> nat {
        self.size
    }

    /// The permission to the block's bytes.
    pub(crate) closed spec fn mem(self) -> PointsToRaw {
        self.mem
    }

    /// The token of the block at `p`: the permission is to exactly its
    /// `size` bytes, of `p`'s provenance, and `p` is aligned
    /// ([`libc_align`]).
    pub(crate) open spec fn is_block(self, p: *mut c_void) -> bool {
        &&& self.ptr() == p
        &&& p@.addr != 0
        &&& self.mem().is_range(p@.addr as int, self.size() as int)
        &&& self.mem().provenance() == p@.provenance
        &&& p@.addr as int % libc_align() == 0
    }
}

/// libc `malloc(size)`, with challoc's contract (S-cc13): NULL,
/// or a block that fits the request and is aligned (challoc's
/// `heap::fits`), whose token is linear, so it is apart from every other
/// block's (challoc's `Live::gives`, `Live::theorem_apart`). Nothing more:
/// not that NULL means exhaustion, not that the bytes are zero.
// Under challoc, discharged by reading, not by a linked proof; still
// trusted (verus/seams/capi-object-libc_malloc.md).
#[verifier::external_body]
#[inline(always)]
fn c_malloc(size: usize) -> (r: (*mut c_void, Tracked<Option<LibcBlock>>))
    ensures
        r.0@.addr == 0 <==> r.1@ is None,
        r.1@ matches Some(b) ==> b.is_block(r.0) && b.size() == size,
{
    // SAFETY: malloc accepts any size and returns NULL or a fresh block.
    (unsafe { libc_malloc(size) }, Tracked::assume_new())
}

/// libc `free(p)`, with challoc's contract (S-cc13): NULL is a
/// no-op, and any other pointer must come with its block's token, which
/// the free uses up.
// Under challoc, discharged by reading, not by a linked proof; still
// trusted (verus/seams/capi-object-libc_malloc.md).
///
/// # Safety
///
/// `blk` is genuine: minted only by `c_malloc` or the premise `c_claim`,
/// and meeting the `requires`, which Verus checks at every verified call.
#[verifier::external_body]
#[inline(always)]
unsafe fn c_free(p: *mut c_void, Tracked(blk): Tracked<Option<LibcBlock>>)
    requires
        p@.addr == 0 <==> blk is None,
        blk matches Some(b) ==> b.is_block(p),
{
    // SAFETY: the token says `p` is a live block from malloc, and using it
    // up means it is not used again.
    unsafe { libc_free(p) }
}

/// Trusted (S-cc14, challoc's `axiom_c_claim` in cg-pcre2's terms):
/// `default_free` is called, through a C function pointer, only with NULL
/// or a live block from libc's `malloc`, not yet freed: from
/// `default_malloc`, or from a user `malloc` the C caller paired with
/// libc's `free` (`Memctl::new` picks each default on its own). It is
/// an object's block, whose `MemBlock` [`Memctl::free_block`] used up, or
/// one of the untokened blocks `Memctl::dealloc` frees (S-cc8).
axiom fn c_claim(p: *mut c_void) -> (tracked r: Option<LibcBlock>)
    ensures
        p@.addr == 0 <==> r is None,
        r matches Some(b) ==> b.is_block(p),
;

/// Upstream's `default_malloc`: libc `malloc`, ignoring the data pointer.
/// The block's token goes to C with the block, through the function
/// pointer; [`Memctl::malloc_block`] states it again on the far side.
///
/// # Safety
///
/// None beyond libc `malloc`'s (any size is accepted).
unsafe extern "C-unwind" fn default_malloc(size: usize, _data: *mut c_void) -> *mut c_void {
    let (block, Tracked(_blk)) = c_malloc(size);
    block
}

/// Upstream's `default_free`: libc `free`, ignoring the data pointer.
///
/// # Safety
///
/// `block` is NULL or a live block from libc's `malloc` (from
/// [`default_malloc`], or a user `malloc` the C caller paired with libc's
/// `free`), and is not used again ([`c_claim`]).
unsafe extern "C-unwind" fn default_free(block: *mut c_void, _data: *mut c_void) {
    let tracked blk = c_claim(block);
    // SAFETY: `blk` is the block's token, from the premise `c_claim`.
    unsafe { c_free(block, Tracked(blk)) };
}

} // verus!

verus! {

/// Upstream's `pcre2_memctl`: the allocator an object's block came from
/// and goes back to, with the user's data pointer. Verified code moves
/// the functions as opaque values and reaches them only through the
/// external_body methods below.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct Memctl {
    malloc: MallocPtr,
    free: FreePtr,
    data: *mut c_void,
}

/// [`default_malloc`] as a [`MallocPtr`].
///
/// Trusted (S-rf1): a constant of an opaque type.
#[verifier::external_body]
const DEFAULT_MALLOC: MallocPtr = MallocPtr(default_malloc);

/// [`default_free`] as a [`FreePtr`].
///
/// Trusted (S-rf1): a constant of an opaque type.
#[verifier::external_body]
const DEFAULT_FREE: FreePtr = FreePtr(default_free);

impl Memctl {
    /// The allocation function.
    pub(crate) closed spec fn spec_malloc(self) -> MallocPtr {
        self.malloc
    }

    /// The free function.
    pub(crate) closed spec fn spec_free(self) -> FreePtr {
        self.free
    }

    /// The user's data pointer.
    pub(crate) closed spec fn spec_data(self) -> *mut c_void {
        self.data
    }

    /// [`default_malloc`].
    pub(crate) closed spec fn libc_malloc() -> MallocPtr {
        DEFAULT_MALLOC
    }

    /// [`default_free`].
    pub(crate) closed spec fn libc_free() -> FreePtr {
        DEFAULT_FREE
    }

    /// `pcre2_general_context_create`'s rule: a NULL function is replaced
    /// by the libc default, each independently.
    pub(crate) fn new(malloc: Option<MallocPtr>, free: Option<FreePtr>, data: *mut c_void) -> (r: Self)
        ensures
            r.spec_malloc() == (match malloc {
                Some(f) => f,
                None => Memctl::libc_malloc(),
            }),
            r.spec_free() == (match free {
                Some(f) => f,
                None => Memctl::libc_free(),
            }),
            r.spec_data() == data,
    {
        Memctl {
            malloc: match malloc {
                Some(f) => f,
                None => DEFAULT_MALLOC,
            },
            free: match free {
                Some(f) => f,
                None => DEFAULT_FREE,
            },
            data,
        }
    }

    /// The functions and the data pointer, for a header that records them
    /// as plain fields (`code.rs`).
    pub(crate) fn parts(&self) -> (r: (MallocPtr, FreePtr, *mut c_void))
        ensures
            r == (self.spec_malloc(), self.spec_free(), self.spec_data()),
    {
        (self.malloc, self.free, self.data)
    }
}

} // verus!

// SAFETY: `data` is the user's opaque pointer. cg-pcre2 never dereferences
// it; it is only passed back to the user's own functions, which upstream
// likewise calls from whichever thread allocates or frees an object (code
// objects are shared across threads by nginx and PHP).
unsafe impl Send for Memctl {}
// SAFETY: as for Send; `Memctl` is never mutated through a shared
// reference.
unsafe impl Sync for Memctl {}

impl Memctl {
    /// libc `malloc` and `free`: what upstream uses without a general
    /// context.
    pub(crate) const DEFAULT: Memctl = Memctl {
        malloc: DEFAULT_MALLOC,
        free: DEFAULT_FREE,
        data: ptr::null_mut(),
    };

    /// The user's data pointer.
    #[cfg(test)]
    pub(crate) fn data(&self) -> *mut c_void {
        self.data
    }
}

verus! {

impl Memctl {
    /// A raw block of `size` bytes from this allocator, for an object's
    /// block or the tables (tables.rs), both through
    /// [`Memctl::malloc_block`], or a block C owns that is not an
    /// [`Object`]: the compiled code (code.rs), the serialized stream
    /// (serialize.rs), the converted pattern (convert.rs) and the substring
    /// copies and lists (substring.rs). NULL if it fails. The user's `malloc` runs
    /// with thread cancellation disabled (design 5.3 rule 9); libc's is
    /// no cancellation point.
    ///
    /// Trusted (S-cc8): a call through the general context's
    /// `malloc` (the user's inside `cancel::call_back`, libc's
    /// directly), under [`Memctl::malloc_block`]'s contract with the tokens
    /// left out. Its callers other than `malloc_block` (code.rs, serialize.rs,
    /// convert.rs, substring.rs) are outside Verus and hold no token for
    /// the blocks they get; they free them through `dealloc`.
    #[verifier::external_body]
    pub(crate) fn alloc(&self, size: usize) -> *mut c_void {
        let call = || {
            // SAFETY: the user's malloc (or libc malloc) takes a size and
            // the user's data pointer, as upstream calls it.
            unsafe { (self.malloc.0)(size, self.data) }
        };
        if ptr::fn_addr_eq(self.malloc.0, default_malloc as MallocFn) {
            call()
        } else {
            crate::cancel::call_back(call)
        }
    }

    /// Returns a block from [`Memctl::alloc`] to this allocator, with
    /// cancellation disabled around the user's `free` as in `alloc`.
    ///
    /// Trusted (S-cc8): a call through the general context's
    /// `free` (the user's inside `cancel::call_back`, libc's
    /// directly), under [`Memctl::free_block`]'s contract with the tokens
    /// left out (the caller contract below stands for them).
    ///
    /// # Safety
    ///
    /// `block` came from `alloc` on an equal `Memctl` and is not used
    /// again.
    #[verifier::external_body]
    pub(crate) unsafe fn dealloc(&self, block: *mut c_void) {
        let call = || {
            // SAFETY: caller contract above.
            unsafe { (self.free.0)(block, self.data) }
        };
        if ptr::fn_addr_eq(self.free.0, default_free as FreeFn) {
            call();
        } else {
            crate::cancel::call_back(call);
        }
    }

    /// A block of `size` bytes for an object, with its tokens: NULL, or a
    /// block of `size` bytes (the permission to them, of the block's
    /// provenance) and the right to free it to this allocator, which is
    /// linear, so the block is apart from every other block's and freed
    /// at most once.
    ///
    /// Trusted (S-cc9): a call through the general context's
    /// `malloc`. For libc's (`default_malloc`) this is [`c_malloc`]'s
    /// contract, with the alignment left out, since a user's allocator
    /// need not align (cg-pcre2 checks); for a user's, the C caller's premise
    /// that it behaves as `malloc` does (upstream's documentation of
    /// `pcre2_general_context_create`).
    #[verifier::external_body]
    #[inline(always)]
    pub(crate) fn malloc_block(&self, size: usize) -> (r: (*mut c_void, Tracked<PointsToRaw>, Tracked<MemBlock>))
        ensures
            r.0@.addr != 0 ==> r.1@.is_range(r.0@.addr as int, size as int),
            r.0@.addr != 0 ==> r.1@.provenance() == r.0@.provenance,
            r.0@.addr == 0 ==> r.1@.dom() == Set::<int>::empty(),
            r.2@.ptr() == r.0,
            r.2@.size() == size,
            r.2@.memctl() == *self,
    {
        (self.alloc(size), Tracked::assume_new(), Tracked::assume_new())
    }

    /// Returns a block from [`Memctl::malloc_block`] to this allocator,
    /// using up its right to be freed and the permission to all its bytes.
    ///
    /// Trusted (S-cc9): a call through the general context's
    /// `free`, on a block from its `malloc` (libc's: [`c_free`]'s
    /// contract, through [`c_claim`]).
    ///
    /// # Safety
    ///
    /// The tokens are genuine: minted only by the seams ci/lint-unsafe.sh
    /// allows, and meeting the `requires`, which Verus checks at every
    /// verified call.
    #[verifier::external_body]
    #[inline(always)]
    pub(crate) unsafe fn free_block(&self, block: *mut c_void, Tracked(raw): Tracked<PointsToRaw>, Tracked(blk): Tracked<MemBlock>)
        requires
            blk.ptr() == block,
            blk.memctl() == *self,
            block@.addr != 0,
            raw.is_range(block@.addr as int, blk.size() as int),
            raw.provenance() == block@.provenance,
    {
        // SAFETY: the block came from this allocator's malloc and its
        // tokens are used up here, so it is not used again.
        unsafe { self.dealloc(block) }
    }
}

/// The right to free a block to the allocator it came from
/// ([`Memctl::malloc_block`]), as vstd's `Dealloc` is for the global
/// allocator: its address, its size and the allocator. Linear, and the
/// only way to free a block ([`Memctl::free_block`]).
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct MemBlock {
    ghost ptr: *mut c_void,
    ghost size: nat,
    ghost memctl: Memctl,
}

impl MemBlock {
    /// The block's address.
    pub(crate) closed spec fn ptr(self) -> *mut c_void {
        self.ptr
    }

    /// The block's size, as requested.
    pub(crate) closed spec fn size(self) -> nat {
        self.size
    }

    /// The allocator it goes back to.
    pub(crate) closed spec fn memctl(self) -> Memctl {
        self.memctl
    }
}

/// The allocator an object records, for its block to go back to
/// ([`Object::memctl`]). `Object`'s contract (S-cc10) states that its
/// block came from this allocator.
pub(crate) open spec fn object_memctl<T: Object>(obj: T) -> Memctl {
    obj.spec_memctl()
}

/// A C-visible object with a magic word.
///
/// # Safety
///
/// The implementor is `#[repr(C)]` and its first field is a `u64` holding
/// [`Object::MAGIC`] for every live value.
pub(crate) unsafe trait Object: Sized {
    /// The magic word of a live object of this type (and width).
    const MAGIC: u64;

    /// The allocator the object records.
    spec fn spec_memctl(&self) -> Memctl;

    /// The allocator the object's block comes from and returns to: the
    /// one it records ([`object_memctl`]).
    fn memctl(&self) -> (r: Memctl)
        ensures
            r == self.spec_memctl(),
    ;
}

/// The C caller's object pointer argument at one call, `ptr`: the C
/// contract says it is NULL or points to at least 8 readable bytes the
/// caller got from this library, which hold `magic` during the call.
///
/// The trust sits at the C boundary, as for [`CBuf`]: the `extern "C"`
/// body mints the token from its own argument ([`c_object`]), and the
/// object protocol below reads through it. The token names no field of
/// the object: the permission to the object, which every field read
/// needs, comes only from [`CObj::live`], which needs the magic word
/// read and found to be `T`'s.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct CObj<T> {
    ghost ptr: *mut T,
    ghost magic: u64,
    ghost value: T,
}

impl<T: Object> CObj<T> {
    /// The pointer C passed.
    pub(crate) closed spec fn ptr(self) -> *mut T {
        self.ptr
    }

    /// The first 8 bytes at the pointer during the call, as a `u64`.
    pub(crate) closed spec fn magic(self) -> u64 {
        self.magic
    }

    /// The object at the pointer, when it is live ([`CObj::is_live`]).
    pub(crate) closed spec fn value(self) -> T {
        self.value
    }

    /// The object is live: not NULL, with `T`'s magic word.
    pub(crate) open spec fn is_live(self) -> bool {
        self.ptr()@.addr != 0 && self.magic() == T::MAGIC
    }

    /// Trusted (S-cc10, `Object`'s contract): a block holding
    /// `T`'s magic word is a live `T` this library allocated, so its
    /// permission, initialised, is the C caller's to lend for as long as
    /// the token is borrowed.
    pub(crate) axiom fn live<'a>(tracked &'a self) -> (tracked r: &'a PointsTo<T>)
        requires
            self.is_live(),
        ensures
            r.ptr() == self.ptr(),
            r.is_init(),
            r.value() == self.value(),
    ;

    /// [`CObj::live`], owned: the caller hands the object over (`free`'s
    /// caller contract: it does not use the pointer again), with the
    /// right to free its block, which `into_raw` sent to C with it: the
    /// block at the object's address, of its size, from the allocator the
    /// object records.
    pub(crate) axiom fn into_live(tracked self) -> (tracked r: (PointsTo<T>, MemBlock))
        requires
            self.is_live(),
        ensures
            r.0.ptr() == self.ptr(),
            r.0.is_init(),
            r.0.value() == self.value(),
            r.1.ptr() == vstd::raw_ptr::ptr_mut_from_data::<c_void>(
                vstd::raw_ptr::PtrData::<c_void> { addr: self.ptr()@.addr, provenance: self.ptr()@.provenance, metadata: () },
            ),
            r.1.size() == vstd::layout::size_of::<T>(),
            r.1.memctl() == object_memctl(self.value()),
    ;
}

/// The token of a C caller's argument, which [`c_mint`] makes: `minted`
/// is what the token records of the arguments it is made from. Each kind
/// has one mint that calls `c_mint` (`c_buffer`, `c_object`, ...), whose
/// `# Safety` is the C caller's contract the token stands for.
///
/// Trusted (S-cc3): each kind's `minted` body is part of that premise.
/// `c_mint` ensures it on trust, and each mint's `ensures` follows from
/// it, so an edit to a kind's `minted` is an edit to the C caller's
/// contract for that kind, as an edit to an `external_body` mint's
/// `ensures` was before `c_mint`.
pub(crate) trait CToken {
    /// The mint's arguments: the C caller's pointers, and lengths.
    type Args;

    /// The token records `args`.
    spec fn minted(self, args: Self::Args) -> bool;
}

/// Trusted (the seams of the token kinds: S-cc3, S-cc8, S-ce5, S-ce9,
/// S-cr1, S-cr6, S-cr11, S-cr12, S-cr14): the token of kind `K` for a C
/// caller's arguments `args`. This is the one place a C caller's argument
/// token is made on trust; each kind's mint calls it with its own
/// arguments and states, as its `# Safety`, the C caller's contract the
/// token stands for. That contract is the premise, as it was when each
/// mint made its own token.
///
/// # Safety
///
/// `args` meet the contract of `K`'s mint (its `# Safety`).
#[verifier::external_body]
#[inline(always)]
#[allow(unused_variables)]
pub(crate) unsafe fn c_mint<K: CToken>(args: K::Args) -> (r: Tracked<K>)
    ensures
        r@.minted(args),
{
    Tracked::assume_new()
}

impl<T: Object> CToken for &CObj<T> {
    type Args = *const T;

    open spec fn minted(self, ptr: *const T) -> bool {
        self.ptr() == ptr as *mut T
    }
}

impl<T: Object> CToken for &mut CObj<T> {
    type Args = *mut T;

    open spec fn minted(self, ptr: *mut T) -> bool {
        self.ptr() == ptr
    }
}

impl<T: Object> CToken for CObj<T> {
    type Args = *mut T;

    open spec fn minted(self, ptr: *mut T) -> bool {
        self.ptr() == ptr
    }
}

/// The C caller's contract for an object pointer argument (S-cc3), as
/// its token from [`c_mint`], borrowed for `'a` (the object is not
/// mutated or freed meanwhile). Only an `extern "C"` body calls it, with
/// its own argument, or a shim the body calls with that argument
/// unchanged: [`get`], [`get_opt`], [`get_mut`] and [`free`], for the
/// entry points that do not mint their own yet; `context::match_options`,
/// for the match context of `pcre2_match`, `pcre2_jit_match` and
/// `pcre2_dfa_match`; `matching::begin_taking`,
/// for their match data, and `matching::match_entry_checked`, for
/// `pcre2_jit_match`'s; and `context::compile_options` and
/// `pcre2_compile`'s shell, each for its compile context. A second mint
/// for the same argument in one call (the compile context's, by
/// `pcre2_compile`'s shell and then `compile_options`) is another shared
/// borrow of an object the contract says is unchanged.
///
/// # Safety
///
/// `ptr` is NULL or points to at least 8 readable bytes the caller got
/// from this library; nothing mutates or frees the object while the token
/// is borrowed.
#[inline(always)]
pub(crate) unsafe fn c_object<'a, T: Object>(ptr: *const T) -> (r: Tracked<&'a CObj<T>>)
    ensures
        r@.ptr() == ptr as *mut T,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint(ptr) }
}

/// [`c_object`], borrowed mutably (S-cc3). Its mint sites are
/// `c_object`'s. A second mint for the same argument in one call takes
/// the token after the first one's borrow has ended: `pcre2_jit_match`'s own, used only
/// to store `PCRE2_ERROR_JIT_BADOPTION`, ends before `begin_taking` or
/// `match_entry_checked` mints the match data's again.
///
/// # Safety
///
/// As [`c_object`], and nothing else refers to the object while the token
/// is borrowed.
#[inline(always)]
pub(crate) unsafe fn c_object_mut<'a, T: Object>(ptr: *mut T) -> (r: Tracked<&'a mut CObj<T>>)
    ensures
        r@.ptr() == ptr,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint(ptr) }
}

/// [`c_object`], owned (S-cc3): the caller hands the object over.
///
/// # Safety
///
/// As [`c_object_mut`], and the caller does not use `ptr` again.
#[inline(always)]
pub(crate) unsafe fn c_object_owned<T: Object>(ptr: *mut T) -> (r: Tracked<CObj<T>>)
    ensures
        r@.ptr() == ptr,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint(ptr) }
}

/// Moves `obj` into a block from its own allocator ([`Object::memctl`])
/// and hands ownership to C. NULL (with `obj` dropped) if the allocator
/// returns NULL or a block not aligned for `T`.
pub(crate) fn into_raw<T: Object>(obj: T) -> (p: *mut T)
    ensures
        p@.addr != 0 ==> p@.addr as int % vstd::layout::align_of::<T>() as int == 0,
{
    broadcast use vstd::raw_ptr::axiom_ptr_mut_from_data;

    let memctl = obj.memctl();
    let (block, Tracked(raw), Tracked(blk)) = memctl.malloc_block(size_of::<T>());
    if block.is_null() {
        return ptr::null_mut();
    }
    let p = block.cast::<T>();
    if !p.is_aligned() {
        // A user allocator that does not align for a u64 cannot hold
        // the object; give the block back and report no memory.
        // SAFETY: `raw` and `blk` are the tokens `malloc_block` gave for
        // `block`.
        unsafe { memctl.free_block(block, Tracked(raw), Tracked(blk)) };
        return ptr::null_mut();
    }
    let tracked mut perm = raw.into_typed::<T>(p@.addr);
    // `p` is non-NULL, aligned for T (checked above) and points to
    // size_of::<T>() bytes the allocator just handed out. The object's
    // permission and the block's right to be freed go to C with `p`, and
    // come back through `CObj::into_live`.
    ptr_mut_write(p, Tracked(&mut perm), obj);
    p
}

/// [`into_raw`] for an object `make` builds once its block is allocated
/// from `memctl`, so that the object is written straight into the block,
/// not built on the stack and copied (a match data made per call,
/// systemd's journalctl: #1280). NULL (with `make` dropped) as
/// [`into_raw`].
#[inline(always)]
pub(crate) fn into_raw_with<T: Object, F: FnOnce() -> T>(memctl: Memctl, make: F) -> (p: *mut T)
    requires
        make.requires(()),
        // The block goes back to the allocator the object records
        // (`free_in`), as `into_raw`'s, which takes it from the object.
        forall|t: T| make.ensures((), t) ==> t.spec_memctl() == memctl,
    ensures
        p@.addr != 0 ==> p@.addr as int % vstd::layout::align_of::<T>() as int == 0,
{
    broadcast use vstd::raw_ptr::axiom_ptr_mut_from_data;

    let (block, Tracked(raw), Tracked(blk)) = memctl.malloc_block(size_of::<T>());
    if block.is_null() {
        return ptr::null_mut();
    }
    let p = block.cast::<T>();
    if !p.is_aligned() {
        // As in into_raw.
        // SAFETY: `raw` and `blk` are the tokens `malloc_block` gave for
        // `block`.
        unsafe { memctl.free_block(block, Tracked(raw), Tracked(blk)) };
        return ptr::null_mut();
    }
    let tracked mut perm = raw.into_typed::<T>(p@.addr);
    // As in into_raw: `p` is non-NULL, aligned for T and points to
    // size_of::<T>() bytes the allocator just handed out.
    ptr_mut_write(p, Tracked(&mut perm), make());
    p
}

/// Reads the magic word at `p`.
///
/// Trusted (S-cc11): an unaligned read of the 8 bytes the C
/// contract gives at a non-NULL object pointer ([`CObj`]), which gives the
/// token's `magic`.
///
/// # Safety
///
/// The tokens are genuine: minted only by the seams ci/lint-unsafe.sh
/// allows, and meeting the `requires`, which Verus checks at every
/// verified call.
#[verifier::external_body]
#[inline(always)]
unsafe fn magic_at<T: Object>(p: *const T, Tracked(obj): Tracked<&CObj<T>>) -> (m: u64)
    requires
        obj.ptr() == p as *mut T,
        p@.addr != 0,
    ensures
        m == obj.magic(),
{
    // SAFETY: the caller contract gives 8 readable bytes; read_unaligned
    // does not rely on the alignment of a pointer that may be foreign.
    unsafe { p.cast::<u64>().read_unaligned() }
}

/// Borrows the object at `p`: `PCRE2_ERROR_NULL` for NULL,
/// `PCRE2_ERROR_BADMAGIC` when the magic word is not `T`'s, and otherwise
/// the live object.
pub(crate) fn get_in<T: Object>(p: *const T, Tracked(obj): Tracked<&CObj<T>>) -> (r: Result<&T, c_int>)
    requires
        obj.ptr() == p as *mut T,
    ensures
        p@.addr == 0 ==> r == Err::<&T, c_int>(codes::ERROR_NULL),
        p@.addr != 0 && obj.magic() != T::MAGIC ==> r == Err::<&T, c_int>(codes::ERROR_BADMAGIC),
        r is Ok <==> obj.is_live(),
        r matches Ok(v) ==> *v == obj.value(),
{
    if p.is_null() {
        return Err(codes::ERROR_NULL);
    }
    // SAFETY: `obj` is the token of `p` (the requires), and `p` is not NULL.
    if unsafe { magic_at(p, Tracked(obj)) } != T::MAGIC {
        return Err(codes::ERROR_BADMAGIC);
    }
    // The magic word matched, so (by Object's contract) this is a live T
    // this library allocated.
    Ok(ptr_ref(p, Tracked(obj.live())))
}

/// Like [`get_in`], but NULL is `Ok(None)`: the rule for optional context
/// arguments, where NULL means the defaults.
pub(crate) fn get_opt_in<T: Object>(p: *const T, Tracked(obj): Tracked<&CObj<T>>) -> (r: Result<Option<&T>, c_int>)
    requires
        obj.ptr() == p as *mut T,
    ensures
        p@.addr == 0 ==> r == Ok::<Option<&T>, c_int>(None),
        p@.addr != 0 && obj.magic() != T::MAGIC ==> r == Err::<Option<&T>, c_int>(codes::ERROR_BADMAGIC),
        r matches Ok(Some(_)) <==> obj.is_live(),
        r matches Ok(Some(v)) ==> *v == obj.value(),
{
    if p.is_null() {
        return Ok(None);
    }
    match get_in(p, Tracked(obj)) {
        Ok(o) => Ok(Some(o)),
        Err(e) => Err(e),
    }
}

/// Mutable form of [`get_in`].
pub(crate) fn get_mut_in<T: Object>(p: *mut T, Tracked(obj): Tracked<&mut CObj<T>>) -> (r: Result<&mut T, c_int>)
    requires
        old(obj).ptr() == p,
    ensures
        p@.addr == 0 ==> r is Err && r->Err_0 == codes::ERROR_NULL,
        p@.addr != 0 && old(obj).magic() != T::MAGIC ==> r is Err && r->Err_0 == codes::ERROR_BADMAGIC,
        r is Ok <==> old(obj).is_live(),
        final(obj).ptr() == old(obj).ptr(),
        final(obj).magic() == old(obj).magic(),
        r matches Ok(v) ==> *v == old(obj).value() && *final(v) == final(obj).value(),
        r is Err ==> final(obj).value() == old(obj).value(),
{
    if p.is_null() {
        return Err(codes::ERROR_NULL);
    }
    // SAFETY: `obj` is the token of `p` (the requires), and `p` is not NULL.
    if unsafe { magic_at(p, Tracked(&*obj)) } != T::MAGIC {
        return Err(codes::ERROR_BADMAGIC);
    }
    // SAFETY: `obj` is the token of `p` (the requires), and the magic word
    // matched, so this is a live T this library allocated.
    Ok(unsafe { live_mut(p, Tracked(obj)) })
}

/// [`CObj::live`], mutably, as the object itself: nothing else refers to
/// the object while the token is borrowed (`get_mut`'s caller contract).
/// It lends `&mut T` rather than the permission, so verified code cannot
/// leave the object uninitialised through the borrow (with vstd's
/// `ptr_mut_read`, or `kill` and `drop_dead`); only the owned permission
/// from [`CObj::into_live`] can be.
/// The token's value follows the object: what is written through the
/// borrow is the token's value once the borrow ends.
///
/// Trusted (S-cc10, `Object`'s contract).
///
/// # Safety
///
/// `obj` is the token of `p`, minted from the C caller's argument under
/// [`c_object_mut`]'s contract.
#[verifier::external_body]
unsafe fn live_mut<T: Object>(p: *mut T, Tracked(obj): Tracked<&mut CObj<T>>) -> (r: &mut T)
    requires
        old(obj).ptr() == p,
        old(obj).is_live(),
    ensures
        final(obj).ptr() == old(obj).ptr(),
        final(obj).magic() == old(obj).magic(),
        *r == old(obj).value(),
        *final(r) == final(obj).value(),
{
    // SAFETY: `p` is a live T that nothing else refers to while the token
    // is borrowed (the caller contract and Object's).
    unsafe { &mut *p }
}

/// The object at `p` after its magic word was overwritten ([`kill`]):
/// what [`drop_dead`] needs, so it cannot run before the overwrite; the
/// block is freed ([`Memctl::free_block`]) only from the uninitialised
/// permission `drop_dead` leaves.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct Dead<T> {
    ghost ptr: *mut T,
}

impl<T> Dead<T> {
    /// The object.
    pub(crate) closed spec fn ptr(self) -> *mut T {
        self.ptr
    }
}

/// Overwrites the magic word of the live object at `p` with
/// [`DEAD_MAGIC`].
///
/// Trusted (S-cc11): `Object`'s layout puts the `u64` magic word
/// first, so the object's permission covers it; the write is that field's.
///
/// # Safety
///
/// The tokens are genuine: minted only by the seams ci/lint-unsafe.sh
/// allows, and meeting the `requires`, which Verus checks at every
/// verified call.
#[verifier::external_body]
#[inline(always)]
unsafe fn kill<T: Object>(p: *mut T, Tracked(perm): Tracked<&mut PointsTo<T>>) -> (dead: Tracked<Dead<T>>)
    requires
        old(perm).ptr() == p,
        old(perm).is_init(),
    ensures
        final(perm).ptr() == p,
        final(perm).is_init(),
        dead@.ptr() == p,
{
    // SAFETY: `p` is a live T (its permission), so its first 8 bytes are
    // the magic word (Object's contract) and are writable.
    unsafe { p.cast::<u64>().write(DEAD_MAGIC) };
    Tracked::assume_new()
}

/// Drops the object at `p` in place, once its magic word is gone.
///
/// Trusted (S-cc11): `ptr::drop_in_place` on an initialised `T`
/// whose permission is used up into an uninitialised one.
///
/// # Safety
///
/// The tokens are genuine: minted only by the seams ci/lint-unsafe.sh
/// allows, and meeting the `requires`, which Verus checks at every
/// verified call.
#[verifier::external_body]
#[inline(always)]
unsafe fn drop_dead<T: Object>(p: *mut T, Tracked(perm): Tracked<&mut PointsTo<T>>, Tracked(dead): Tracked<&Dead<T>>)
    requires
        old(perm).ptr() == p,
        old(perm).is_init(),
        dead.ptr() == p,
    ensures
        final(perm).ptr() == p,
        final(perm).is_uninit(),
{
    // SAFETY: `p` is a live, initialized T that into_raw wrote and nothing
    // else refers to; it is dropped exactly once, here.
    unsafe { ptr::drop_in_place(p) };
}

/// Frees an object from [`into_raw`]: overwrites the magic word, drops
/// the object and returns its block to the allocator it came from. NULL
/// and pointers without `T`'s magic word are ignored (upstream's free
/// functions accept NULL; a foreign or already-freed pointer is not ours
/// to free).
pub(crate) fn free_in<T: Object>(p: *mut T, Tracked(obj): Tracked<CObj<T>>)
    requires
        obj.ptr() == p,
{
    broadcast use vstd::raw_ptr::axiom_ptr_mut_from_data;

    if p.is_null() {
        return;
    }
    let Ok(o) = get_in(p, Tracked(&obj)) else {
        return;
    };
    let memctl = o.memctl();
    let tracked (mut perm, blk) = obj.into_live();
    // SAFETY: `perm` is the live object's permission, from its token.
    let Tracked(dead) = unsafe { kill(p, Tracked(&mut perm)) };
    // SAFETY: `perm` is still the live object's, and `dead` is from `kill`.
    unsafe { drop_dead(p, Tracked(&mut perm), Tracked(&dead)) };
    // The object is dropped: its bytes are a raw block again, all of them
    // (`into_raw` asked for size_of::<T>()), which goes back to the
    // allocator it came from.
    let tracked raw = perm.into_raw();
    // SAFETY: `raw` and `blk` are the block's tokens, from `into_live`
    // and the dropped object's permission.
    unsafe { memctl.free_block(p.cast::<c_void>(), Tracked(raw), Tracked(blk)) };
}

/// Borrows the object at `p` ([`get_in`], minting its token).
///
/// # Safety
///
/// `p` is NULL or points to readable memory the caller got from this
/// library; while the borrow lives nothing mutates or frees the object.
#[cfg(test)]
pub(crate) unsafe fn get<'a, T: Object>(p: *const T) -> Result<&'a T, c_int> {
    // SAFETY: the caller contract above is c_object's.
    get_in(p, unsafe { c_object(p) })
}

/// Like [`get`], but NULL is `Ok(None)` ([`get_opt_in`]).
///
/// # Safety
///
/// As [`get`].
#[cfg(test)]
pub(crate) unsafe fn get_opt<'a, T: Object>(p: *const T) -> Result<Option<&'a T>, c_int> {
    // SAFETY: the caller contract above is c_object's.
    get_opt_in(p, unsafe { c_object(p) })
}

/// Mutable form of [`get`] ([`get_mut_in`]).
///
/// # Safety
///
/// As [`get`], and nothing else refers to the object while the borrow
/// lives.
#[cfg(test)]
pub(crate) unsafe fn get_mut<'a, T: Object>(p: *mut T) -> Result<&'a mut T, c_int> {
    // SAFETY: the caller contract above is c_object_mut's.
    get_mut_in(p, unsafe { c_object_mut(p) })
}

/// Frees an object from [`into_raw`] ([`free_in`]).
///
/// # Safety
///
/// As [`get_mut`]; the caller does not use `p` again.
#[cfg(test)]
pub(crate) unsafe fn free<T: Object>(p: *mut T) {
    // SAFETY: the caller contract above is c_object_owned's.
    free_in(p, unsafe { c_object_owned(p) })
}

/// `a + b`, saturating at `usize::MAX`, as `usize::saturating_add`.
pub(crate) open spec fn sat_add(a: int, b: int) -> int {
    if a + b > usize::MAX {
        usize::MAX as int
    } else {
        a + b
    }
}

/// `s` with `units` written from `at` on, as far as `s` reaches: what
/// [`OutBuf::extend`] leaves in its buffer.
pub(crate) open spec fn written<T>(s: Seq<T>, at: int, units: Seq<T>) -> Seq<T> {
    Seq::new(s.len(), |i: int| if at <= i < at + units.len() { units[i - at] } else { s[i] })
}

/// The C caller's buffer argument at one call: the C contract says `len`
/// writable, aligned `T`s at `ptr` that nothing else accesses during the
/// call (or that `ptr` is NULL or `len` 0, when nothing is written).
///
/// The trust sits at the C boundary, as in challoc's `vspec::cbuf`: one
/// linear token per buffer argument, minted by the `extern "C"` body from
/// its own arguments ([`c_buffer`]) and handed to the code that writes
/// through it, which uses it up turning it into a slice
/// ([`OutBuf::from_c`]). Only [`c_buffer`] makes one, through
/// [`c_mint`], and only `extern "C"` bodies call `c_buffer`;
/// verus-count holds the sources to verus/MINTS, which lists `CBuf` among
/// the token kinds and `c_buffer` as its one mint, and fails on any other
/// function that calls `c_mint` or returns a kind it does not list, so no
/// other code can pick a length or make two slices of one buffer.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct CBuf<T> {
    ghost ptr: *mut T,
    ghost len: usize,
}

impl<T> CBuf<T> {
    /// The buffer argument C passed.
    pub(crate) closed spec fn ptr(self) -> *mut T {
        self.ptr
    }

    /// The length argument C passed, in units.
    pub(crate) closed spec fn len(self) -> usize {
        self.len
    }

    /// The token is for the buffer `ptr` of `len` units.
    pub(crate) open spec fn is(self, ptr: *mut T, len: usize) -> bool {
        self.ptr() == ptr && self.len() == len
    }
}

impl<T> CToken for CBuf<T> {
    type Args = (*mut T, usize);

    open spec fn minted(self, args: (*mut T, usize)) -> bool {
        self.is(args.0, args.1)
    }
}

/// The C caller's contract for a buffer argument (S-cc3), as the token of
/// that argument from [`c_mint`]. Only an `extern "C"` body calls it,
/// once per buffer argument, with its own arguments (and
/// [`OutBuf::from_raw`], in tests); the unsafety is that contract.
///
/// # Safety
///
/// Unless `ptr` is NULL or `len` is 0, `ptr` points to `len` writable,
/// aligned units that nothing else accesses while the token, or the slice
/// made from it, lives.
#[inline(always)]
pub(crate) unsafe fn c_buffer<T>(ptr: *mut T, len: usize) -> (r: Tracked<CBuf<T>>)
    ensures
        r@.is(ptr, len),
{
    // SAFETY: the caller contract above.
    unsafe { c_mint((ptr, len)) }
}

/// `core::slice::from_raw_parts_mut(ptr, len)` over a C caller's buffer,
/// using up its token. Trusted (S-cc4): the token's contract
/// gives at least `len` writable, aligned units at `ptr`, not NULL, apart
/// from anything else for the slice's life, and the length is within a
/// slice's limit (`isize::MAX` bytes): `from_raw_parts_mut`'s safety
/// contract.
///
/// # Safety
///
/// `buf` is the token of the buffer at `ptr` ([`c_buffer`]'s contract), and
/// the caller chooses `'a` within it: no longer than the buffer stays
/// valid and unaliased (for an entry point's argument, the C call).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub(crate) unsafe fn c_slice<'a, T>(ptr: *mut T, len: usize, Tracked(buf): Tracked<CBuf<T>>) -> (r: &'a mut [T])
    requires
        buf.ptr() == ptr,
        ptr@.addr != 0,
        len <= buf.len(),
        len * size_of::<T>() <= isize::MAX,
    ensures
        r@.len() == len,
{
    // SAFETY: the contract above.
    unsafe { core::slice::from_raw_parts_mut(ptr, len) }
}

/// The C caller's out-pointer argument at one call: NULL, or a writable,
/// aligned `T` that nothing else accesses during the call.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct COut<T> {
    ghost ptr: *mut T,
}

impl<T> COut<T> {
    /// The pointer C passed.
    pub(crate) closed spec fn ptr(self) -> *mut T {
        self.ptr
    }

    /// Trusted (S-ce5, the C contract of an out-pointer): the permission
    /// to the `T` at a non-NULL out-pointer, to write through.
    pub(crate) axiom fn into_perm(tracked self) -> (tracked r: PointsTo<T>)
        requires
            self.ptr()@.addr != 0,
        ensures
            r.ptr() == self.ptr(),
    ;
}

impl<T> CToken for COut<T> {
    type Args = *mut T;

    open spec fn minted(self, ptr: *mut T) -> bool {
        self.ptr() == ptr
    }
}

/// The token of an out-pointer argument (S-ce5), from [`c_mint`]. Only an
/// `extern "C"` body calls it, once per argument, with its own argument.
///
/// # Safety
///
/// `ptr` is NULL or points to a writable, aligned `T` that nothing else
/// accesses during the call.
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_out<T>(ptr: *mut T) -> (r: Tracked<COut<T>>)
    ensures
        r@.ptr() == ptr,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint(ptr) }
}

/// The C caller's buffer and the `size_t` that holds its length in units,
/// at one call (`pcre2_substring_copy_*`'s `buffer` and `bufflen`): the
/// length is read and written back, and the buffer holds that many units.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct CSized<T> {
    ghost buf: *mut T,
    ghost lenp: *mut usize,
}

impl<T> CSized<T> {
    /// The buffer argument.
    pub(crate) closed spec fn buf(self) -> *mut T {
        self.buf
    }

    /// The length argument.
    pub(crate) closed spec fn lenp(self) -> *mut usize {
        self.lenp
    }

    /// Trusted (S-ce5, the C contract of a sized buffer): for a non-NULL
    /// length pointer, the permission to the initialised `size_t` it
    /// points to, and the token of the buffer for the length it holds,
    /// apart from it.
    pub(crate) axiom fn into_parts(tracked self) -> (tracked r: (PointsTo<usize>, CBuf<T>))
        requires
            self.lenp()@.addr != 0,
        ensures
            r.0.ptr() == self.lenp(),
            r.0.is_init(),
            r.1.is(self.buf(), r.0.value()),
    ;
}

impl<T> CToken for CSized<T> {
    type Args = (*mut T, *mut usize);

    open spec fn minted(self, args: (*mut T, *mut usize)) -> bool {
        self.buf() == args.0 && self.lenp() == args.1
    }
}

/// The token of a buffer and its length pointer (S-ce5), from
/// [`c_mint`]. Only an `extern "C"` body calls it, once, with its own
/// arguments.
///
/// # Safety
///
/// `lenp` is NULL or points to a read-writable `size_t`, which need not
/// be aligned (`pcre2_substitute` reads and writes it only through
/// [`read_unaligned`] and [`write_unaligned`]); when it is not NULL,
/// `buf` is NULL or points to that many writable, aligned units, apart
/// from it, that nothing else accesses during the call. This is
/// `pcre2_substitute`'s contract for `outputbuffer` and `outlengthptr`.
/// A NULL `buf` with a non-zero length gives a token that only
/// [`c_buffer`]'s NULL clause covers: no slice is made from it
/// ([`c_slice`] requires a non-NULL pointer).
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_sized<T>(buf: *mut T, lenp: *mut usize) -> (r: Tracked<CSized<T>>)
    ensures
        r@.buf() == buf,
        r@.lenp() == lenp,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint((buf, lenp)) }
}

/// The C caller's zero-terminated string argument at one call, readable
/// and unchanged during it.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct CName<U> {
    ghost ptr: *const U,
}

impl<U> CName<U> {
    /// The pointer C passed.
    pub(crate) closed spec fn ptr(self) -> *const U {
        self.ptr
    }
}

impl<U> CToken for &CName<U> {
    type Args = *const U;

    open spec fn minted(self, ptr: *const U) -> bool {
        self.ptr() == ptr
    }
}

/// The token of a string argument (S-ce5), from [`c_mint`]. Only an
/// `extern "C"` body calls it, once, with its own argument.
///
/// # Safety
///
/// `ptr` is NULL or points to aligned units up to and including a zero
/// unit, valid and unchanged while the token is borrowed.
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_name<'a, U>(ptr: *const U) -> (r: Tracked<&'a CName<U>>)
    ensures
        r@.ptr() == ptr,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint(ptr) }
}

/// The units of the string at `ptr`, up to its zero unit
/// ([`Unit::zero_terminated`]).
///
/// # Safety
///
/// `name` is the token of the string at `ptr` ([`c_name`]'s contract), and
/// the slice lives no longer than the token's borrow.
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_name_units<U: Unit>(ptr: *const U, Tracked(name): Tracked<&CName<U>>) -> (r: &[U])
    requires
        name.ptr() == ptr,
        ptr@.addr != 0,
    ensures
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).spec_value() != 0,
{
    // SAFETY: the token's contract: zero-terminated units, valid and
    // unchanged for 'a.
    unsafe { U::zero_terminated(ptr) }
}

/// The C caller's subject argument at one call: `len` readable units at
/// `ptr`, or zero-terminated units when `len` is `PCRE2_ZERO_TERMINATED`
/// (`usize::MAX`), unchanged while the token is borrowed.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct CSubject<U> {
    ghost ptr: *const U,
    ghost len: usize,
}

impl<U> CSubject<U> {
    /// The pointer C passed.
    pub(crate) closed spec fn ptr(self) -> *const U {
        self.ptr
    }

    /// The length C passed.
    pub(crate) closed spec fn len(self) -> usize {
        self.len
    }
}

impl<U> CToken for &CSubject<U> {
    type Args = (*const U, usize);

    open spec fn minted(self, args: (*const U, usize)) -> bool {
        self.ptr() == args.0 && self.len() == args.1
    }
}

/// The token of a subject argument and its length (S-cr1), from
/// [`c_mint`]. Only an `extern "C"` body calls it, once per argument,
/// with its own arguments, or a shim it calls with them unchanged:
/// `matching::begin_taking`, for the subject of `pcre2_match`,
/// `pcre2_jit_match` and `pcre2_dfa_match`, and
/// `matching::match_entry_checked`, for `pcre2_jit_match`'s. `pcre2_substitute`'s shell
/// mints its subject's and its replacement's itself, and `pcre2_compile`'s
/// its pattern's (a pattern argument has the same contract).
///
/// # Safety
///
/// `ptr` is NULL, or points to `len` readable, aligned units, or to
/// zero-terminated units when `len` is `usize::MAX`, valid and unchanged
/// while the token is borrowed.
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_subject<'a, U>(ptr: *const U, len: usize) -> (r: Tracked<&'a CSubject<U>>)
    ensures
        r@.ptr() == ptr,
        r@.len() == len,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint((ptr, len)) }
}

/// The subject's `len` units (`slice::from_raw_parts(ptr, len)`).
///
/// Trusted (S-cr1): the token's contract, and a span within a slice's
/// limit, `from_raw_parts`'s safety contract.
///
/// # Safety
///
/// `tok` is the token of the subject at `ptr` ([`c_subject`]'s contract),
/// and the slice lives no longer than the token's borrow.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_subject_slice<U>(ptr: *const U, len: usize, Tracked(tok): Tracked<&CSubject<U>>) -> (r: &[U])
    requires
        tok.ptr() == ptr,
        tok.len() == len,
        ptr@.addr != 0,
        len * size_of::<U>() <= isize::MAX,
    ensures
        r@.len() == len,
{
    // SAFETY: the contract above.
    unsafe { core::slice::from_raw_parts(ptr, len) }
}

/// A zero-terminated subject's units, up to its zero unit.
///
/// # Safety
///
/// As [`c_subject_slice`].
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_subject_units<U: Unit>(ptr: *const U, Tracked(tok): Tracked<&CSubject<U>>) -> (r: &[U])
    requires
        tok.ptr() == ptr,
        tok.len() == crate::PCRE2_UNSET,
        ptr@.addr != 0,
    ensures
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).spec_value() != 0,
{
    // SAFETY: with PCRE2_ZERO_TERMINATED the token's contract gives
    // zero-terminated units, valid and unchanged for 'a.
    unsafe { U::zero_terminated(ptr) }
}

/// The C caller's untyped out-pointer at one call (`pcre2_config`'s and
/// `pcre2_pattern_info`'s `where`): NULL, or writable storage, perhaps
/// unaligned, of the size the call's key gives, that nothing else
/// accesses during the call.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct CWhere {
    ghost addr: usize,
}

impl CWhere {
    /// The address C passed.
    pub(crate) closed spec fn addr(self) -> usize {
        self.addr
    }
}

impl CToken for &CWhere {
    type Args = usize;

    open spec fn minted(self, addr: usize) -> bool {
        self.addr() == addr
    }
}

/// The token of an untyped out-pointer (S-cr6), from [`c_mint`] for its
/// address. Only an `extern "C"` body calls it, once, with its own
/// argument.
///
/// # Safety
///
/// `p` is NULL or points to writable storage of the size the call's key
/// gives, which nothing else accesses during the call.
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_where<'a, T>(p: *mut T) -> (r: Tracked<&'a CWhere>)
    ensures
        r@.addr() == p@.addr,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint(p as usize) }
}

/// `p.write_unaligned(v)` through the call's untyped out-pointer.
///
/// Trusted (S-cr6): the token's contract, for a `T` of the size the key
/// gives.
///
/// # Safety
///
/// `tok` is the token of the out-pointer `p` ([`c_where`]'s contract), and
/// `T` is the type the call's key gives.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn where_write<T>(p: *mut T, v: T, Tracked(tok): Tracked<&CWhere>)
    requires
        tok.addr() == p@.addr,
        p@.addr != 0,
{
    // SAFETY: the contract above; write_unaligned needs no alignment.
    unsafe { p.write_unaligned(v) };
}

/// The C caller's block argument to a free at one call
/// (`pcre2_maketables_free`'s `tables`, the substring frees): NULL, or a
/// block from the general context's allocator that C does not use again.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct CDealloc {
    ghost ptr: *mut c_void,
}

impl CDealloc {
    /// The pointer C passed.
    pub(crate) closed spec fn ptr(self) -> *mut c_void {
        self.ptr
    }
}

impl CToken for CDealloc {
    type Args = *mut c_void;

    open spec fn minted(self, p: *mut c_void) -> bool {
        self.ptr() == p
    }
}

/// The token of a block C hands back to be freed (S-cc8), from
/// [`c_mint`]. Only an `extern "C"` body calls it, once, with its own
/// argument.
///
/// # Safety
///
/// `p` is NULL or a block from the allocator it is freed to, not used
/// again.
#[inline(always)]
pub(crate) unsafe fn c_dealloc(p: *mut c_void) -> (r: Tracked<CDealloc>)
    ensures
        r@.ptr() == p,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint(p) }
}

impl Memctl {
    /// Returns a block C hands back to this allocator, using up its token.
    ///
    /// Trusted (S-cc8): [`Memctl::dealloc`] on a block from this
    /// allocator's `malloc` (the token's contract).
    ///
    /// # Safety
    ///
    /// `tok` is the token of `block` ([`c_dealloc`]'s contract) and the
    /// block came from this allocator.
    #[verifier::external_body]
    #[inline(always)]
    pub(crate) unsafe fn dealloc_c(&self, block: *mut c_void, Tracked(tok): Tracked<CDealloc>)
        requires
            tok.ptr() == block,
    {
        // SAFETY: the contract above.
        unsafe { self.dealloc(block) }
    }
}

/// The C caller's pointer to a plain-data struct it owns at one call
/// (`regex_t`): NULL, or an aligned `T` that nothing else accesses during
/// the call. Every bit pattern of the struct is valid, so its permission
/// is initialised.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct CStruct<T> {
    ghost ptr: *mut T,
}

impl<T> CStruct<T> {
    /// The pointer C passed.
    pub(crate) closed spec fn ptr(self) -> *mut T {
        self.ptr
    }

    /// Trusted (S-cr12, the C contract of the struct pointer): the
    /// struct's initialised permission, borrowed with the token.
    pub(crate) axiom fn perm<'a>(tracked &'a self) -> (tracked r: &'a PointsTo<T>)
        requires
            self.ptr()@.addr != 0,
        ensures
            r.ptr() == self.ptr(),
            r.is_init(),
    ;

    /// [`CStruct::perm`], exclusively.
    pub(crate) axiom fn perm_mut<'a>(tracked &'a mut self) -> (tracked r: &'a mut PointsTo<T>)
        requires
            old(self).ptr()@.addr != 0,
        ensures
            r.ptr() == old(self).ptr(),
            r.is_init(),
            final(r).ptr() == old(self).ptr(),
    ;
}

impl<T> CToken for &mut CStruct<T> {
    type Args = *mut T;

    open spec fn minted(self, p: *mut T) -> bool {
        self.ptr() == p
    }
}

impl<T> CToken for &CStruct<T> {
    type Args = *const T;

    open spec fn minted(self, p: *const T) -> bool {
        self.ptr() == p as *mut T
    }
}

/// The token of a struct pointer argument (S-cr12), from [`c_mint`]. Only
/// an `extern "C"` body calls it, once, with its own argument.
///
/// # Safety
///
/// `p` is NULL or points to an aligned `T`, valid for any bits, that
/// nothing else accesses while the token is borrowed.
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_struct<'a, T>(p: *mut T) -> (r: Tracked<&'a mut CStruct<T>>)
    ensures
        r@.ptr() == p,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint(p) }
}

/// [`c_struct`], shared (S-cr12): nothing writes the struct while the
/// token is borrowed.
///
/// # Safety
///
/// As [`c_struct`].
#[inline(always)]
#[allow(dead_code)]
pub(crate) unsafe fn c_struct_ref<'a, T>(p: *const T) -> (r: Tracked<&'a CStruct<T>>)
    ensures
        r@.ptr() == p as *mut T,
{
    // SAFETY: the caller contract above.
    unsafe { c_mint(p) }
}

/// `*p`, unaligned (`p.read_unaligned()`), through its permission.
///
/// Trusted (S-cf3): the permission covers the initialised `T` at `p`; the
/// read does not rely on alignment, as C callers may pass any pointer to
/// a `size_t` or a pointer.
///
/// # Safety
///
/// `perm` is the permission of the `T` at `p`, from its argument's token.
#[verifier::external_body]
#[inline(always)]
pub(crate) unsafe fn read_unaligned<T: Copy>(p: *mut T, Tracked(perm): Tracked<&PointsTo<T>>) -> (r: T)
    requires
        perm.ptr() == p,
        perm.is_init(),
    ensures
        r == perm.value(),
{
    // SAFETY: the permission covers the initialised T at `p`.
    unsafe { p.read_unaligned() }
}

/// `*p = v`, unaligned (`p.write_unaligned(v)`), through its permission.
///
/// Trusted (S-cf3): as [`read_unaligned`], for a write.
///
/// # Safety
///
/// As [`read_unaligned`].
#[verifier::external_body]
#[inline(always)]
pub(crate) unsafe fn write_unaligned<T>(p: *mut T, v: T, Tracked(perm): Tracked<&mut PointsTo<T>>)
    requires
        old(perm).ptr() == p,
    ensures
        final(perm).ptr() == p,
        final(perm).is_init(),
        final(perm).value() == v,
{
    // SAFETY: the permission covers the T at `p`.
    unsafe { p.write_unaligned(v) };
}

/// `v.try_reserve_exact(n)`, which leaves the elements as they are and on
/// success leaves room for `n` more (`cg_pcre2::budget::try_reserve_exact`,
/// verus/theorems/HL2.md, S-vm12).
#[inline(always)]
pub(crate) fn vec_try_reserve<T>(v: &mut Vec<T>, n: usize) -> (r: Result<(), std::collections::TryReserveError>)
    ensures
        final(v)@ == old(v)@,
        r is Ok ==> spec_capacity(final(v)) >= old(v)@.len() + n,
{
    budget::try_reserve_exact(v, n)
}

/// `v.extend_from_slice(s)` into room already reserved, so it does not
/// reallocate (`cg_pcre2::budget::extend_within`, verus/theorems/HL2.md,
/// S-vm13).
#[inline(always)]
pub(crate) fn vec_extend<T: Copy>(v: &mut Vec<T>, s: &[T])
    requires
        old(v)@.len() + s@.len() <= spec_capacity(old(v)),
    ensures
        final(v)@ == old(v)@ + s@,
        spec_capacity(final(v)) == spec_capacity(old(v)),
{
    budget::extend_within(v, s);
}

/// `v.push(x)` into room already reserved, so it does not reallocate
/// (`cg_pcre2::budget::push_within`, verus/theorems/HL2.md, S-vm10).
#[inline(always)]
pub(crate) fn vec_push<T>(v: &mut Vec<T>, x: T)
    requires
        old(v)@.len() < spec_capacity(old(v)),
    ensures
        final(v)@ == old(v)@.push(x),
        spec_capacity(final(v)) == spec_capacity(old(v)),
{
    budget::push_within(v, x);
}

/// Makes `v` a copy of `s`, keeping its buffer when it has room and
/// otherwise growing it with a fallible reservation, so it never
/// reallocates infallibly (verus/theorems/HL2.md). `false`, with `v`
/// empty, when that reservation fails.
pub(crate) fn vec_refill<T: Copy>(v: &mut Vec<T>, s: &[T]) -> (r: bool)
    ensures
        r ==> final(v)@ == s@,
        !r ==> final(v)@.len() == 0,
{
    budget::clear_copies(v);
    if budget::capacity(v) < s.len() && vec_try_reserve(v, s.len()).is_err() {
        return false;
    }
    vec_extend(v, s);
    assert(v@ =~= s@);
    true
}

/// `v.into_boxed_slice()` of a vector with no spare room, so the box takes
/// its buffer without reallocating (`cg_pcre2::budget::boxed_exact`,
/// verus/theorems/HL2.md, S-vm14). `None`, and nothing allocated, if the
/// vector has spare room: never, after [`vec_try_reserve`] and filling to
/// what it reserved, in std's implementation, which reserves exactly.
#[inline(always)]
pub(crate) fn boxed<T>(v: Vec<T>) -> (r: Option<Box<[T]>>)
    ensures
        r matches Some(b) ==> b@ == v@,
{
    if budget::capacity(&v) != v.len() {
        return None;
    }
    Some(budget::boxed_exact(v))
}

/// The capacity [`OutBuf::from_c`] gives a buffer of `capacity` units at
/// `ptr`: none for NULL or 0, and otherwise `capacity` cut to the most a
/// slice of `T` may span.
pub(crate) open spec fn c_capacity<T>(ptr: *mut T, capacity: usize) -> int {
    if ptr@.addr == 0 || capacity == 0 {
        0
    } else {
        let max = isize::MAX as int / (if size_of::<T>() == 0 { 1 } else { size_of::<T>() as int });
        if capacity < max { capacity as int } else { max }
    }
}

/// The one capacity-checked writer for caller buffers (design 6 rule 11).
/// It writes at most `capacity` units and counts how many the full output
/// needs, so callers can report `PCRE2_ERROR_NOMEMORY` and the needed
/// length.
#[derive(Debug)]
pub(crate) struct OutBuf<'a, T> {
    buf: &'a mut [T],
    /// Units the full output needs so far (may exceed the capacity).
    needed: usize,
}

impl<'a, T: Copy> OutBuf<'a, T> {
    /// The buffer's current contents; its length is the capacity.
    pub(crate) closed spec fn contents(&self) -> Seq<T> {
        self.buf@
    }

    /// The buffer's contents once the writer is done with it.
    #[verifier::prophetic]
    pub(crate) closed spec fn final_contents(&self) -> Seq<T> {
        final(self.buf)@
    }

    /// Units the full output needs so far.
    pub(crate) closed spec fn needed(&self) -> int {
        self.needed as int
    }

    /// A writer over a Rust slice.
    pub(crate) fn new(buf: &'a mut [T]) -> (r: Self)
        ensures
            r.contents() == old(buf)@,
            r.final_contents() == final(buf)@,
            r.needed() == 0,
    {
        OutBuf { buf, needed: 0 }
    }

    /// A writer over a C caller's buffer of `capacity` units at `ptr`,
    /// using up its token. A NULL `ptr` or zero capacity gives a writer
    /// that writes nothing; a capacity beyond what a slice may span is cut
    /// to that, rather than trusted.
    ///
    /// # Safety
    ///
    /// `buf` is the token of the buffer at `ptr` ([`c_buffer`]'s contract:
    /// unless `ptr` is NULL or `capacity` is 0, `capacity` writable, aligned
    /// units that nothing else accesses), and the caller chooses `'a`
    /// within it: no longer than the buffer stays valid and unaliased (for
    /// an entry point's argument, the C call).
    pub(crate) unsafe fn from_c(ptr: *mut T, capacity: usize, Tracked(buf): Tracked<CBuf<T>>) -> (r: Self)
        requires
            buf.is(ptr, capacity),
        ensures
            r.contents().len() == c_capacity(ptr, capacity),
            r.needed() == 0,
    {
        if ptr.is_null() || capacity == 0 {
            return Self::new(&mut []);
        }
        // No buffer exceeds isize::MAX bytes; a larger claim is cut to the
        // most a slice may span rather than trusted.
        let max = isize::MAX.unsigned_abs() / size_of::<T>().max(1);
        let capacity = capacity.min(max);
        proof {
            let s = size_of::<T>() as int;
            if s > 0 {
                assert(capacity as int * s <= isize::MAX) by (nonlinear_arith)
                    requires
                        capacity as int <= isize::MAX as int / s,
                        s > 0,
                ;
            } else {
                assert(capacity as int * s == 0) by (nonlinear_arith)
                    requires
                        s == 0,
                ;
            }
            assert(capacity * size_of::<T>() <= isize::MAX);
        }
        // SAFETY: this function's contract, and `ptr` is not NULL.
        Self::new(unsafe { c_slice(ptr, capacity, Tracked(buf)) })
    }

    /// Appends `units`, writing as many as fit: the units go from the
    /// needed count on, and none past the capacity.
    pub(crate) fn extend(&mut self, units: &[T])
        ensures
            final(self).contents() == written(old(self).contents(), old(self).needed(), units@),
            final(self).final_contents() == old(self).final_contents(),
            final(self).needed() == sat_add(old(self).needed(), units@.len() as int),
    {
        for u in it: units
            invariant
                self.contents() == written(old(self).contents(), old(self).needed(), units@.take(it.index())),
                self.final_contents() == old(self).final_contents(),
                self.needed() == sat_add(old(self).needed(), it.index()),
                it.seq() == units@.as_ref(),
        {
            let u = *u;
            let ghost before = self.contents();
            let ghost k = it.index();
            if let Some(slot) = self.buf.get_mut(self.needed) {
                *slot = u;
            }
            self.needed = self.needed.saturating_add(1);
            proof {
                // A slice has at most usize::MAX elements, so a saturated
                // count is past the end and writes nothing.
                vstd::slice::axiom_spec_len(&*self.buf);
                let at = old(self).needed();
                let w = written(old(self).contents(), at, units@.take(k + 1));
                assert forall|i: int| 0 <= i < before.len() implies #[trigger] self.contents()[i]
                    == w[i] by {
                    if at <= i < at + k {
                        assert(units@.take(k + 1)[i - at] == units@.take(k)[i - at]);
                    }
                }
                assert(self.contents() =~= w);
            }
        }
    }

    /// Terminates the output with `nul`. `Ok(len)` (without the terminator)
    /// if everything fit; otherwise the output is truncated to keep the
    /// terminator inside the buffer (when it has any room) and
    /// `Err(needed)` gives the units needed including the terminator.
    pub(crate) fn finish_nul(self, nul: T) -> (r: Result<usize, usize>)
        ensures
            r is Ok <==> self.needed() < self.contents().len(),
            r matches Ok(len) ==> len == self.needed(),
            r matches Err(needed) ==> needed == sat_add(self.needed(), 1),
            self.needed() < self.contents().len() ==> self.final_contents() == self.contents().update(
                self.needed(),
                nul,
            ),
            self.needed() >= self.contents().len() ==> self.final_contents() == if self.contents().len() > 0 {
                    self.contents().update(self.contents().len() - 1, nul)
                } else {
                    self.contents()
                },
    {
        let len = self.needed;
        let needed = len.saturating_add(1);
        if let Some(slot) = self.buf.get_mut(len) {
            *slot = nul;
            return Ok(len);
        }
        if let Some(last) = self.buf.last_mut() {
            *last = nul;
        }
        Err(needed)
    }
}

/// Stores `p` into `slot`, a word's bytes, as one unaligned pointer store
/// (`slot.as_mut_ptr().cast::<*mut u8>().write_unaligned(p)`), so a reader
/// that loads the word as a pointer gets `p` with its provenance (#632).
///
/// Trusted (verus/theorems/CE4.md, S-ce7): the store writes exactly the
/// slot, which keeps its length; the bytes' values (the address's
/// `to_ne_bytes`) are not stated.
///
/// # Safety
///
/// `slot` is exactly `size_of::<*mut u8>()` bytes long.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn store_ptr(slot: &mut [u8], p: *mut u8)
    requires
        old(slot)@.len() == size_of::<*mut u8>(),
    ensures
        final(slot)@.len() == old(slot)@.len(),
{
    // SAFETY: `slot` is a word's bytes (the contract), borrowed mutably,
    // which one `*mut u8` fills exactly; write_unaligned needs no alignment.
    unsafe { slot.as_mut_ptr().cast::<*mut u8>().write_unaligned(p) }
}

impl<'a> OutBuf<'a, u8> {
    /// Appends the pointer `p` as a native-order word, so a reader that
    /// loads the word as a pointer gets `p` with its provenance
    /// (`pcre2_substring_list_get`'s list, #632). The bytes are the
    /// address's `to_ne_bytes` and the needed count grows by a word, as
    /// [`OutBuf::extend`] of those bytes gives; where the whole word fits,
    /// it is written as one unaligned pointer store ([`store_ptr`]), not
    /// byte by byte, since byte stores of the address carry no provenance.
    /// Nothing outside the word's place is written.
    #[inline(always)]
    pub(crate) fn extend_ptr(&mut self, p: *mut u8)
        ensures
            final(self).contents().len() == old(self).contents().len(),
            final(self).final_contents() == old(self).final_contents(),
            final(self).needed() == sat_add(old(self).needed(), size_of::<*mut u8>() as int),
            forall|i: int|
                0 <= i < old(self).contents().len() && !(old(self).needed() <= i < old(self).needed()
                    + size_of::<*mut u8>()) ==> #[trigger] final(self).contents()[i] == old(
                    self,
                ).contents()[i],
    {
        let n = size_of::<*mut u8>();
        let at = self.needed;
        let len = self.buf.len();
        // As `get_mut(at..)` then `get_mut(..n)`: no bounds or overflow
        // check is left once the word fits.
        if at <= len && n <= len - at {
            let (_, rest) = self.buf.split_at_mut(at);
            let slot = &mut rest[..n];
            // SAFETY: `slot` is `n` bytes, a word's.
            unsafe { store_ptr(slot, p) };
            self.needed = at.saturating_add(n);
        } else {
            self.extend_addr(p.addr());
        }
    }

    /// Appends the bytes of `a` in native byte order (`a.to_ne_bytes()`),
    /// as [`OutBuf::extend`] of them; their values are not stated. Also
    /// `pcre2_substring_list_get`'s NULL terminator and length words.
    #[inline(always)]
    #[allow(clippy::cast_possible_truncation)] // each byte is masked to 0xff first, so it fits a u8
    pub(crate) fn extend_addr(&mut self, a: usize)
        ensures
            final(self).contents().len() == old(self).contents().len(),
            final(self).final_contents() == old(self).final_contents(),
            final(self).needed() == sat_add(old(self).needed(), size_of::<usize>() as int),
            forall|i: int|
                0 <= i < old(self).contents().len() && !(old(self).needed() <= i < old(self).needed()
                    + size_of::<usize>()) ==> #[trigger] final(self).contents()[i] == old(
                    self,
                ).contents()[i],
    {
        // A word is at most 8 bytes (usize::BITS is 32 or 64).
        let n = size_of::<usize>();
        let mut w = [0u8; 8];
        let mut rest = a;
        let mut k = 0;
        while k < n
            invariant
                n == size_of::<usize>(),
                k <= n,
            decreases n - k,
        {
            let i = if cfg!(target_endian = "little") {
                k
            } else {
                n - 1 - k
            };
            assert(rest & 0xff <= 0xff) by (bit_vector);
            w[i] = (rest & 0xff) as u8;
            rest >>= 8;
            k += 1;
        }
        self.extend(&w[..n]);
    }
}

} // verus!

#[cfg(test)]
impl<'a, T: Copy> OutBuf<'a, T> {
    /// A writer over a caller buffer of `capacity` units at `ptr`: the
    /// buffer's token ([`c_buffer`]) and [`OutBuf::from_c`], for tests.
    ///
    /// # Safety
    ///
    /// Unless `ptr` is NULL or `capacity` is 0, `ptr` points to `capacity`
    /// writable, aligned units that nothing else accesses during 'a.
    pub(crate) unsafe fn from_raw(ptr: *mut T, capacity: usize) -> Self {
        // SAFETY: the caller contract above is c_buffer's.
        let buf = unsafe { c_buffer(ptr, capacity) };
        // SAFETY: `buf` is the token of this buffer, and 'a is the caller's,
        // under the contract above.
        unsafe { Self::from_c(ptr, capacity, buf) }
    }
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
pub(crate) mod tests {
    use super::*;
    use core::cell::Cell;

    #[repr(C)]
    #[derive(Debug)]
    struct Thing {
        magic: u64,
        memctl: Memctl,
        payload: u32,
    }

    // SAFETY: #[repr(C)] with the magic word first.
    unsafe impl Object for Thing {
        const MAGIC: u64 = u64::from_be_bytes(*b"pcre3th\0");
        fn memctl(&self) -> Memctl {
            self.memctl
        }
    }

    fn thing(magic: u64) -> Thing {
        Thing {
            magic,
            memctl: Memctl::DEFAULT,
            payload: 1,
        }
    }

    /// A counting allocator: `data` points to [`Counts`]. The fields are
    /// cells: the allocator and the test both reach them while the other
    /// holds a pointer, so neither takes a `&mut` (Miri's aliasing
    /// models).
    #[derive(Debug, Default)]
    pub(crate) struct Counts {
        pub(crate) mallocs: Cell<usize>,
        pub(crate) frees: Cell<usize>,
        /// Return NULL from malloc.
        pub(crate) fail: Cell<bool>,
        /// Return a block offset by one byte (misaligned).
        pub(crate) misalign: Cell<bool>,
    }

    impl Counts {
        /// The `data` pointer for [`counting_malloc`] and
        /// [`counting_free`].
        pub(crate) fn data(&self) -> *mut c_void {
            ptr::from_ref(self).cast_mut().cast()
        }
    }

    pub(crate) unsafe extern "C-unwind" fn counting_malloc(
        size: usize,
        data: *mut c_void,
    ) -> *mut c_void {
        // SAFETY: tests pass a live Counts as the data pointer.
        let counts = unsafe { &*data.cast::<Counts>() };
        if counts.fail.get() {
            return ptr::null_mut();
        }
        counts.mallocs.set(counts.mallocs.get() + 1);
        // SAFETY: plain libc malloc, with one spare byte for misalignment.
        let block = unsafe { libc_malloc(size + 1) };
        if counts.misalign.get() {
            // SAFETY: within the size + 1 bytes just allocated.
            return unsafe { block.cast::<u8>().add(1) }.cast();
        }
        block
    }

    pub(crate) unsafe extern "C-unwind" fn counting_free(block: *mut c_void, data: *mut c_void) {
        // SAFETY: tests pass a live Counts as the data pointer.
        let counts = unsafe { &*data.cast::<Counts>() };
        counts.frees.set(counts.frees.get() + 1);
        let block = if counts.misalign.get() {
            // SAFETY: undoes the offset counting_malloc added.
            unsafe { block.cast::<u8>().sub(1) }.cast()
        } else {
            block
        };
        // SAFETY: the block came from libc malloc in counting_malloc.
        unsafe { libc_free(block) };
    }

    /// A [`Memctl`] over the counting allocator.
    pub(crate) fn counting(counts: &Counts) -> Memctl {
        Memctl::new(
            Some(MallocPtr(counting_malloc)),
            Some(FreePtr(counting_free)),
            counts.data(),
        )
    }

    #[test]
    fn objects_round_trip() {
        let p = into_raw(Thing {
            payload: 5,
            ..thing(Thing::MAGIC)
        });
        // SAFETY: `p` is live until the free below.
        unsafe {
            assert_eq!(get(p.cast_const()).map(|t| t.payload), Ok(5));
            get_mut(p).unwrap().payload = 6;
            assert_eq!(get(p.cast_const()).map(|t| t.payload), Ok(6));
            assert_eq!(
                get_opt(p.cast_const()).map(|t| t.map(|t| t.payload)),
                Ok(Some(6))
            );
            assert_eq!(get_opt::<Thing>(ptr::null()).map(|t| t.is_none()), Ok(true));
            free(p);
        }
    }

    // The block comes from the object's allocator and goes back to it,
    // with the user's data pointer.
    #[test]
    fn objects_use_their_allocator() {
        let counts = Counts::default();
        let p = into_raw(Thing {
            memctl: counting(&counts),
            ..thing(Thing::MAGIC)
        });
        assert!(!p.is_null());
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (1, 0));
        // SAFETY: `p` is live until the free.
        unsafe { free(p) };
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (1, 1));
    }

    // Negative: an allocator returning NULL or a misaligned block gives a
    // NULL object, and a misaligned block is handed back.
    #[test]
    fn allocation_failures() {
        let counts = Counts {
            fail: Cell::new(true),
            ..Counts::default()
        };
        let p = into_raw(Thing {
            memctl: counting(&counts),
            ..thing(Thing::MAGIC)
        });
        assert!(p.is_null());
        let counts = Counts {
            misalign: Cell::new(true),
            ..Counts::default()
        };
        let p = into_raw(Thing {
            memctl: counting(&counts),
            ..thing(Thing::MAGIC)
        });
        assert!(p.is_null());
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (1, 1));
    }

    // Negative: NULL, a foreign object and a freed object's magic are
    // refused, and free ignores them.
    #[test]
    fn objects_refuse_bad_pointers() {
        let mut foreign = thing(0x1234);
        let mut dead = thing(DEAD_MAGIC);
        // SAFETY: NULL or live stack objects; free sees a wrong magic and
        // never deallocates them.
        unsafe {
            assert_eq!(
                get::<Thing>(core::ptr::null()).unwrap_err(),
                codes::ERROR_NULL
            );
            assert_eq!(
                get_mut(&raw mut foreign).unwrap_err(),
                codes::ERROR_BADMAGIC
            );
            assert_eq!(get(&raw const dead).unwrap_err(), codes::ERROR_BADMAGIC);
            free(&raw mut foreign);
            free(&raw mut dead);
            free::<Thing>(core::ptr::null_mut());
        }
        assert_eq!((foreign.magic, dead.magic), (0x1234, DEAD_MAGIC));
    }

    // Negative: a short buffer is never written past its end, the write
    // count is exact, and the needed length is reported.
    #[test]
    fn outbuf_never_overflows() {
        let mut storage = [0xffu8; 8];
        let mut out = OutBuf::new(&mut storage[..4]);
        out.extend(b"hello");
        out.extend(b" world");
        assert_eq!(out.finish_nul(0), Err(12));
        assert_eq!(&storage, b"hel\0\xff\xff\xff\xff");

        let mut storage = [0xffu8; 8];
        let mut out = OutBuf::new(&mut storage[..6]);
        out.extend(b"hello");
        assert_eq!(out.finish_nul(0), Ok(5));
        assert_eq!(&storage, b"hello\0\xff\xff");

        let mut out = OutBuf::new(&mut storage[..5]);
        out.extend(b"hello");
        assert_eq!(out.finish_nul(0), Err(6));
        assert_eq!(&storage[..6], b"hell\0\0");

        // SAFETY: NULL with any capacity writes nothing.
        let mut out = unsafe { OutBuf::<u8>::from_raw(core::ptr::null_mut(), 100) };
        out.extend(b"abc");
        assert_eq!(out.finish_nul(0), Err(4));
        let mut out = OutBuf::<u8>::new(&mut []);
        out.extend(b"");
        assert_eq!(out.finish_nul(0), Err(1));
    }
}

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/object.rs"]
mod kani_proofs;
