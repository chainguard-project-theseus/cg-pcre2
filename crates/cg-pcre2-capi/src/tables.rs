//! `pcre2_maketables` and `pcre2_maketables_free` (design 3.3), at every
//! code-unit width (design 4.9 rule 7; the block is bytes at each).
//!
//! The block is built by `cg_pcre2::maketables::build` from the C library's
//! `<ctype.h>` functions in the caller's current locale, as upstream does,
//! and handed to C in a block from the general context's allocator (libc
//! `malloc` for NULL). The caller passes it back through
//! `pcre2_set_character_tables`, which copies it at compile time
//! (`context::compile_options`); the engine never keeps the pointer.

#[cfg(not(miri))]
use core::ffi::c_int;
use core::ffi::c_void;
use core::ptr;

use cg_pcre2::maketables;
#[cfg(not(miri))]
use cg_pcre2::maketables::Ctype;
use cg_pcre2::options::TABLES_LENGTH;

use crate::context::{GeneralContext, memctl_of_in};
use crate::guard;
use crate::object::{self, CDealloc, CObj, Object};
use crate::width::{self, Unit};
use vstd::prelude::*;
use vstd::raw_ptr::PointsToRaw;

#[cfg(not(miri))]
unsafe extern "C" {
    fn isalnum(c: c_int) -> c_int;
    fn isalpha(c: c_int) -> c_int;
    fn iscntrl(c: c_int) -> c_int;
    fn isdigit(c: c_int) -> c_int;
    fn isgraph(c: c_int) -> c_int;
    fn islower(c: c_int) -> c_int;
    fn isprint(c: c_int) -> c_int;
    fn ispunct(c: c_int) -> c_int;
    fn isspace(c: c_int) -> c_int;
    fn isupper(c: c_int) -> c_int;
    fn isxdigit(c: c_int) -> c_int;
    fn tolower(c: c_int) -> c_int;
    fn toupper(c: c_int) -> c_int;
}

/// Under Miri, which cannot call `<ctype.h>`, the C locale's functions:
/// the locale a Rust test binary runs in, since nothing calls `setlocale`.
#[cfg(miri)]
use cg_pcre2::maketables::CLocale as Libc;

verus! {

/// One `<ctype.h>` function, for [`ctype`].
#[cfg(not(miri))]
#[derive(Clone, Copy, Debug)]
enum CtypeFn {
    IsAlnum,
    IsAlpha,
    IsCntrl,
    IsDigit,
    IsGraph,
    IsLower,
    IsPrint,
    IsPunct,
    IsSpace,
    IsUpper,
    IsXdigit,
    ToLower,
    ToUpper,
}

/// The `<ctype.h>` function `f` on the byte value `c`, in the current
/// locale.
///
/// Trusted (S-cr10): a call into the C library, whose answers depend on
/// the locale and are unstated. Each function is defined for any
/// `unsigned char` value and only reads the locale's tables.
#[cfg(not(miri))]
#[verifier::external_body]
#[inline(always)]
fn ctype(f: CtypeFn, c: u8) -> c_int {
    let call: unsafe extern "C" fn(c_int) -> c_int = match f {
        CtypeFn::IsAlnum => isalnum,
        CtypeFn::IsAlpha => isalpha,
        CtypeFn::IsCntrl => iscntrl,
        CtypeFn::IsDigit => isdigit,
        CtypeFn::IsGraph => isgraph,
        CtypeFn::IsLower => islower,
        CtypeFn::IsPrint => isprint,
        CtypeFn::IsPunct => ispunct,
        CtypeFn::IsSpace => isspace,
        CtypeFn::IsUpper => isupper,
        CtypeFn::IsXdigit => isxdigit,
        CtypeFn::ToLower => tolower,
        CtypeFn::ToUpper => toupper,
    };
    // SAFETY: `call` is one of the libc functions declared above, each
    // defined for any `unsigned char` value (and EOF); `c` is a byte.
    unsafe { call(c_int::from(c)) }
}

/// The C library's `<ctype.h>` in the current locale.
#[cfg(not(miri))]
#[derive(Debug)]
struct Libc;

#[cfg(not(miri))]
impl Ctype for Libc {
    fn is_alnum(&self, c: u8) -> bool {
        ctype(CtypeFn::IsAlnum, c) != 0
    }
    fn is_alpha(&self, c: u8) -> bool {
        ctype(CtypeFn::IsAlpha, c) != 0
    }
    fn is_cntrl(&self, c: u8) -> bool {
        ctype(CtypeFn::IsCntrl, c) != 0
    }
    fn is_digit(&self, c: u8) -> bool {
        ctype(CtypeFn::IsDigit, c) != 0
    }
    fn is_graph(&self, c: u8) -> bool {
        ctype(CtypeFn::IsGraph, c) != 0
    }
    fn is_lower(&self, c: u8) -> bool {
        ctype(CtypeFn::IsLower, c) != 0
    }
    fn is_print(&self, c: u8) -> bool {
        ctype(CtypeFn::IsPrint, c) != 0
    }
    fn is_punct(&self, c: u8) -> bool {
        ctype(CtypeFn::IsPunct, c) != 0
    }
    fn is_space(&self, c: u8) -> bool {
        ctype(CtypeFn::IsSpace, c) != 0
    }
    fn is_upper(&self, c: u8) -> bool {
        ctype(CtypeFn::IsUpper, c) != 0
    }
    fn is_xdigit(&self, c: u8) -> bool {
        ctype(CtypeFn::IsXdigit, c) != 0
    }
    fn to_lower(&self, c: u8) -> i32 {
        ctype(CtypeFn::ToLower, c)
    }
    fn to_upper(&self, c: u8) -> i32 {
        ctype(CtypeFn::ToUpper, c)
    }
}

/// The tables for the current locale: `maketables::build`, total for any
/// [`Ctype`] (TS1), over [`Libc`].
#[inline(always)]
fn build_tables() -> [u8; TABLES_LENGTH] {
    maketables::build(&Libc)
}

/// Copies the tables into a fresh block
/// (`ptr::copy_nonoverlapping(bytes.as_ptr(), block, TABLES_LENGTH)`).
///
/// Trusted (S-cr10): the block's permission covers its `TABLES_LENGTH`
/// bytes, so the copy stays inside it and cannot overlap `bytes`.
///
/// # Safety
///
/// `raw` is the permission of the fresh block at `block`, over its
/// `TABLES_LENGTH` bytes (from `Memctl::malloc_block`), used up here: the
/// block goes to C.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn copy_tables(bytes: &[u8; TABLES_LENGTH], block: *mut u8, Tracked(raw): Tracked<PointsToRaw>)
    requires
        raw.is_range(block@.addr as int, TABLES_LENGTH as int),
        raw.provenance() == block@.provenance,
{
    // SAFETY: `block` is a fresh allocation of TABLES_LENGTH bytes (its
    // permission), which cannot overlap `bytes`; u8 needs no alignment.
    unsafe { ptr::copy_nonoverlapping(bytes.as_ptr(), block, TABLES_LENGTH) };
}

/// The body of `pcre2_maketables`: NULL for a foreign general context or
/// a failed allocation; otherwise the tables in a fresh block from its
/// allocator, written only through the block's permission.
fn make_tables_in<U>(gcontext: *const GeneralContext<U>, Tracked(g): Tracked<&CObj<GeneralContext<U>>>) -> (r: *const u8)
    where GeneralContext<U>: Object,
    requires
        g.ptr() == gcontext as *mut GeneralContext<U>,
    ensures
        gcontext@.addr != 0 && !g.is_live() ==> r@.addr == 0,
{
    let Ok(memctl) = memctl_of_in(gcontext, Tracked(g)) else {
        return ptr::null();
    };
    let bytes = build_tables();
    let (block, Tracked(raw), Tracked(_blk)) = memctl.malloc_block(TABLES_LENGTH);
    let block = block.cast::<u8>();
    if block.is_null() {
        return ptr::null();
    }
    // SAFETY: `raw` is the fresh block's permission, from `malloc_block`.
    unsafe { copy_tables(&bytes, block, Tracked(raw)) };
    // The block goes to C, which frees it with pcre2_maketables_free.
    block as *const u8
}

/// The body of `pcre2_maketables_free`: a foreign general context is
/// ignored, where upstream calls through it (ABI-037); otherwise the
/// block (NULL too, as upstream) goes to its allocator's `free`.
///
/// # Safety
///
/// `t` is the token of `tables` ([`object::c_dealloc`]'s contract), for a
/// block from this general context's allocator.
unsafe fn free_tables_in<U>(
    gcontext: *const GeneralContext<U>,
    tables: *mut c_void,
    Tracked(g): Tracked<&CObj<GeneralContext<U>>>,
    Tracked(t): Tracked<CDealloc>,
)
    where GeneralContext<U>: Object,
    requires
        g.ptr() == gcontext as *mut GeneralContext<U>,
        t.ptr() == tables,
{
    let Ok(memctl) = memctl_of_in(gcontext, Tracked(g)) else {
        return;
    };
    // SAFETY: the caller contract above.
    unsafe { memctl.dealloc_c(tables, Tracked(t)) };
}

/// The body of `pcre2_maketables`.
///
/// # Safety
///
/// As the exports below.
unsafe fn make_tables<U: Unit>(gcontext: *mut GeneralContext<U>) -> *const u8 {
    guard(ptr::null(), || {
        let g = gcontext.cast_const();
        // SAFETY: the caller contract is c_object's.
        make_tables_in(g, unsafe { object::c_object(g) })
    })
}

/// The body of `pcre2_maketables_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn free_tables<U: Unit>(gcontext: *mut GeneralContext<U>, tables: *const u8) {
    guard((), || {
        let g = gcontext.cast_const();
        let p = tables.cast_mut().cast::<c_void>();
        // SAFETY: the caller contract is c_object's.
        let gt = unsafe { object::c_object(g) };
        // SAFETY: the caller contract is c_dealloc's: the block came from
        // this allocator's malloc in pcre2_maketables.
        let tt = unsafe { object::c_dealloc(p) };
        // SAFETY: tt is the token of `p`, from this allocator.
        unsafe { free_tables_in(g, p, gt, tt) }
    })
}

} // verus!

width::exports! {
    /// `const uint8_t *pcre2_maketables(pcre2_general_context *gcontext)`
    ///
    /// A new tables block for the current locale (bytes at every width, as
    /// upstream), from the general context's allocator (libc `malloc` for
    /// NULL). NULL if the allocation fails or `gcontext` is not a general
    /// context of the width.
    ///
    /// # Safety
    ///
    /// `gcontext` is NULL or a live general context from this library.
    fn make_tables [pcre2_maketables_8, pcre2_maketables_16, pcre2_maketables_32]
        (gcontext: *mut GeneralContext<U>) -> *const u8;

    /// `void pcre2_maketables_free(pcre2_general_context *gcontext, const uint8_t *tables)`
    ///
    /// Returns a block from `pcre2_maketables` to the general context's
    /// allocator (libc `free` for NULL). As upstream, NULL tables are
    /// passed to that `free` too. A `gcontext` that is not a general
    /// context of the width is ignored (design 5.3).
    ///
    /// # Safety
    ///
    /// `gcontext` is NULL or a live general context from this library;
    /// `tables` is NULL or came from `pcre2_maketables` with a general
    /// context of the same allocator (or NULL with NULL), and is not used
    /// again.
    fn free_tables [pcre2_maketables_free_8, pcre2_maketables_free_16, pcre2_maketables_free_32]
        (gcontext: *mut GeneralContext<U>, tables: *const u8);
}

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/tables.rs"]
mod kani_proofs;

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests {
    use super::*;
    use crate::context::{pcre2_general_context_create_8, pcre2_general_context_free_8};
    use crate::object::tests::{Counts, counting_free, counting_malloc};
    use crate::object::{FreePtr, MallocPtr};

    fn read(t: *const u8) -> [u8; TABLES_LENGTH] {
        let t = ptr::NonNull::new(t.cast_mut()).unwrap();
        // SAFETY: a non-NULL block from pcre2_maketables holds
        // TABLES_LENGTH bytes.
        unsafe { t.cast::<[u8; TABLES_LENGTH]>().read_unaligned() }
    }

    // A Rust test binary runs in the C locale (nothing calls setlocale).
    #[test]
    fn c_locale_tables() {
        // SAFETY: NULL general context; the block is freed below.
        let t = unsafe { pcre2_maketables_8(ptr::null_mut()) };
        assert_eq!(read(t), cg_pcre2::tables::DEFAULT_TABLES);
        // SAFETY: the block came from pcre2_maketables with NULL.
        unsafe { pcre2_maketables_free_8(ptr::null_mut(), t) };
    }

    #[test]
    fn general_context_allocator() {
        let counts = Counts::default();
        let data: *mut c_void = counts.data();
        // SAFETY: the context and blocks are live until freed; `counts`
        // outlives them.
        unsafe {
            let gc = pcre2_general_context_create_8(
                Some(MallocPtr(counting_malloc)),
                Some(FreePtr(counting_free)),
                data,
            );
            assert!(!gc.is_null());
            let t = pcre2_maketables_8(gc);
            assert_eq!(read(t), cg_pcre2::tables::DEFAULT_TABLES);
            assert_eq!((counts.mallocs.get(), counts.frees.get()), (2, 0));
            pcre2_maketables_free_8(gc, t);
            assert_eq!((counts.mallocs.get(), counts.frees.get()), (2, 1));
            // NULL tables reach the user's free, as upstream.
            pcre2_maketables_free_8(gc, ptr::null());
            assert_eq!(counts.frees.get(), 2);
            pcre2_maketables_free_8(ptr::null_mut(), ptr::null());

            // Negative: a failing allocator gives NULL.
            counts.fail.set(true);
            assert!(pcre2_maketables_8(gc).is_null());
            counts.fail.set(false);
            pcre2_general_context_free_8(gc);
            assert_eq!((counts.mallocs.get(), counts.frees.get()), (2, 3));
        }
    }

    // Negative: a pointer without the general context's magic word gives
    // NULL, and the free ignores it rather than calling through it.
    #[test]
    fn foreign_general_context() {
        let mut fake = [0u64; 8];
        let fake: *mut GeneralContext = fake.as_mut_ptr().cast();
        // SAFETY: `fake` is 64 readable bytes, enough for the magic check.
        unsafe {
            assert!(pcre2_maketables_8(fake).is_null());
            let t = pcre2_maketables_8(ptr::null_mut());
            pcre2_maketables_free_8(fake, t);
            pcre2_maketables_free_8(ptr::null_mut(), t);
        }
    }
}
