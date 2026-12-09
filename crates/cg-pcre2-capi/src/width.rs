//! The three code-unit widths of the C ABI (design 4.9 rule 7, 5.1).
//!
//! One archive holds the `_8`, `_16` and `_32` libraries. Each entry point
//! is a generic Rust function over the code unit `U` that runs under
//! `guard()`, checks its arguments and builds its slices; [`exports!`]
//! turns it into three thin `#[unsafe(no_mangle)] pub unsafe extern "C"`
//! wrappers, one per width, given their three full names. A wrapper only
//! calls the generic body, so the body's `SAFETY:` comments are written
//! once.
//!
//! Every object handed to C carries a magic word that names its kind and
//! its width ([`magic`]): an `_8` object given to a `_16` function is
//! `PCRE2_ERROR_BADMAGIC` (or NULL, or ignored, where upstream's function
//! returns nothing; `PCRE2_ERROR_BADMODE` for a code object where upstream
//! checks the width, `code::mode_in`), never misread.
//!
//! [`Unit`] is the per-width part: the magic tag, upstream's
//! width-dependent constants, reading a zero-terminated string, and the
//! side tables of each width's code objects.

use core::ffi::{CStr, c_char};
use std::sync::OnceLock;

use cg_pcre2::vm::{CalloutHandler, CodeUnit};
use cg_pcre2::{MatchError, MatchOptions, MatchOutcome, MatchState, Regex};

use std::sync::Arc;

use crate::code::{Tables, compiled, local};
use crate::context::CalloutHook;
use vstd::prelude::*;

verus! {

/// The magic word of an object of kind `kind` (seven ASCII bytes, e.g.
/// `pcre3md`) at the width whose [`Unit::TAG`] is `tag`. The 8-bit tag is
/// 0, so the 8-bit words are the ones cg-pcre2 has always used. A spec may
/// name a word by this call (`allow_in_spec`).
#[verifier::allow_in_spec]
pub(crate) const fn magic(kind: [u8; 7], tag: u8) -> u64
    returns
        (kind[0] as u64) << 56 | (kind[1] as u64) << 48 | (kind[2] as u64) << 40 | (kind[3] as u64) << 32
            | (kind[4] as u64) << 24 | (kind[5] as u64) << 16 | (kind[6] as u64) << 8 | tag as u64,
{
    (kind[0] as u64) << 56 | (kind[1] as u64) << 48 | (kind[2] as u64) << 40 | (kind[3] as u64) << 32
        | (kind[4] as u64) << 24 | (kind[5] as u64) << 16 | (kind[6] as u64) << 8 | tag as u64
}


mod sealed {
    pub(crate) trait Sealed {}
    impl Sealed for u8 {}
    impl Sealed for u16 {}
    impl Sealed for u32 {}
}

/// A code unit of one of the three libraries: `u8`, `u16` or `u32`.
pub(crate) trait Unit: CodeUnit + Send + Sync + sealed::Sealed {
    /// The last byte of every magic word of this width ([`magic`]).
    const TAG: u8;
    /// The zero unit (`PCRE2_ZERO_TERMINATED`'s terminator).
    const NUL: Self;
    /// `PCRE2_CONFIG_EFFECTIVE_LINKSIZE`: upstream's internal link size
    /// times `sizeof(PCRE2_UCHAR)`, with the default configured link size
    /// of 2 (`pcre2_intmodedep.h` makes it 1 unit at 16 and 32 bits).
    const EFFECTIVE_LINKSIZE: u32;

    /// A unit takes one to four bytes.
    proof fn lemma_size()
        ensures
            0 < size_of::<Self>() <= 4,
    ;

    /// The unit holding the ASCII byte `b` (error and config texts).
    fn from_ascii(b: u8) -> (r: Self)
        ensures
            r.spec_value() == b as u32,
    ;

    /// The unit's bytes in native order, in the first `size_of::<Self>()`
    /// bytes of the array (how C sees a `PCRE2_UCHAR` in memory).
    fn ne_bytes(self) -> [u8; 4];

    /// The units before the first zero unit at `p`.
    ///
    /// # Safety
    ///
    /// `p` is non-NULL and points to aligned units up to and including a
    /// zero unit, valid and unmodified for 'a.
    unsafe fn zero_terminated<'a>(p: *const Self) -> (r: &'a [Self])
        ensures
            forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).spec_value() != 0,
    ;

    /// This width's code object side tables (`code.rs`).
    fn code_tables() -> &'static Tables<Self>;

    /// This width's side tables if a call has built them, without
    /// building them (the fork handlers, `crate::fork`).
    fn built_tables() -> Option<&'static Tables<Self>>;

    /// This width's front in a thread's compile cache fronts
    /// (`code::compiled::Front`).
    fn front_of(f: &mut compiled::Fronts) -> &mut compiled::Front<Self>;

    /// Runs `v` on this width's cache in `c`, this thread's caches
    /// (`code::local::Visit`).
    fn run_local<V: local::Visit<Self>>(
        c: &mut local::Caches,
        v: V,
        held: &mut Option<Arc<Regex<Self>>>,
    ) -> (r: Option<Arc<Regex<Self>>>)
        ensures
            (exists|c0: local::Cache<Self>, c1: local::Cache<Self>|
                #[trigger] v.post(c0, c1, *old(held), *final(held), r)) || (r is None && *final(held) == *old(held)),
            r is None ==> *final(held) == *old(held),
            r is Some ==> (*final(held)) is None,
    ;
}

} // verus!

verus! {

/// Runs one match, calling the match context's callout at each callout
/// point when one is set, through a callout block of `U`'s width
/// (`callout.rs`).
///
/// Trusted (S-cr3): the matcher takes the trampoline as a
/// `dyn CalloutHandler`, and Verus does not take a `dyn` of another
/// crate's trait. Its contract is `Regex::match_deferred`'s (EO1, OV1):
/// an error's offset is at most the subject's length, and every ovector
/// pair written is unset or inside the subject.
#[verifier::external_body]
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_match<U: Unit>(
    regex: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &MatchOptions,
    state: &mut MatchState,
    ovector: &mut [usize],
    callout: CalloutHook,
) -> (r: Result<MatchOutcome, MatchError>)
    ensures
        r matches Err(e) ==> e.offset <= subject@.len(),
        cg_pcre2::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    let mut trampoline = callout.parts().map(|_| crate::callout::Trampoline::new(callout, regex, subject));
    regex.match_deferred(
        subject,
        start,
        options,
        state,
        ovector,
        trampoline.as_mut().map(|t| t as &mut dyn CalloutHandler<U>),
    )
}

/// [`Regex::match_native_checked`], for a call whose options and start the
/// match entry has checked: the call answered by the pattern's native code
/// alone, or `None` for [`run_match`] (always `None` in the tests that
/// hold the match to the matcher, [`native_off`]).
#[inline(always)]
pub(crate) fn run_native<U: Unit>(
    regex: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
) -> (r: Option<Result<MatchOutcome, MatchError>>)
    requires
        options.options & !cg_pcre2::options::PUBLIC_MATCH_OPTIONS == 0,
        start <= subject@.len(),
    ensures
        r matches Some(Err(e)) ==> e.offset <= subject@.len(),
        cg_pcre2::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    if native_off() {
        return None;
    }
    regex.match_native_checked(subject, start, options, ovector)
}

/// [`Regex::match_fast`]: the call answered by the fast route, or `None` for
/// the entry and the matcher (always `None` in the tests that hold the match
/// to the matcher, [`native_off`]).
#[inline(always)]
pub(crate) fn run_fast<U: Unit>(
    regex: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
) -> (r: Option<cg_pcre2::FastOut>)
    ensures
        r matches Some(fo) ==> fo.start <= subject@.len(),
        cg_pcre2::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    if native_off() {
        return None;
    }
    regex.match_fast(subject, start, options, ovector)
}

/// Whether the tests hold `pcre2_match` and `pcre2_jit_match` to the
/// matcher: never outside them. No contract: either answer is sound, as
/// [`run_native`]'s `None` hands the call to [`run_match`].
#[cfg(not(test))]
#[inline(always)]
pub(crate) fn native_off() -> bool {
    false
}

} // verus!

/// [`native_off`] in the tests: this thread's `matching::NATIVE_OFF`.
#[cfg(test)]
#[inline(always)]
pub(crate) fn native_off() -> bool {
    crate::matching::NATIVE_OFF.with(std::cell::Cell::get)
}

verus! {

/// Each width's code object side tables, built on first use
/// ([`Unit::code_tables`]). `OnceLock::get`'s check that they are built
/// inlines at every use, where a `LazyLock`'s goes through
/// `Once::call_once_force`, which LLVM keeps out of line once more than
/// one match path reads the registry's epoch: a call on every match.
exec static TABLES_8: OnceLock<Tables<u8>> = OnceLock::new();
exec static TABLES_16: OnceLock<Tables<u16>> = OnceLock::new();
exec static TABLES_32: OnceLock<Tables<u32>> = OnceLock::new();

/// The 8-bit width's empty side tables.
///
/// Trusted (S-cw1): `Tables::default`, std's locks and maps. There is one
/// of these per width because a generic one would need
/// `Tables<U>: Default`, whose derived impl requires `U: Unit`, and Verus
/// refuses each `code_tables` as depending on its own impl.
#[verifier::external_body]
fn new_tables_8() -> Tables<u8> {
    Tables::default()
}

/// The 16-bit width's empty side tables. Trusted (S-cw1), as
/// [`new_tables_8`].
#[verifier::external_body]
fn new_tables_16() -> Tables<u16> {
    Tables::default()
}

/// The 32-bit width's empty side tables. Trusted (S-cw1), as
/// [`new_tables_8`].
#[verifier::external_body]
fn new_tables_32() -> Tables<u32> {
    Tables::default()
}

/// [`Unit::code_tables`]'s first call for a width, which builds the
/// tables with `make` if no other call has. The tables make two
/// `RandomState`s, and `pcre2_match` reads the epoch in them before its
/// own [`crate::cancel::prepare`] (design 5.3 rule 9), so this makes that
/// check itself. It registers the fork handlers first
/// ([`crate::fork::register`]), so no width's tables are ever built,
/// and their locks reachable, without them. The build runs outside the
/// cell (`cg_pcre2::lazy::get_or_init`, #1712), so a fork while another thread
/// is inside it leaves the child an empty cell, which it fills itself.
#[cold]
#[inline(never)]
fn tables_init<T, F: FnOnce() -> T>(cell: &'static OnceLock<T>, make: F) -> &'static T
    requires
        make.requires(()),
{
    crate::cancel::prepare();
    crate::fork::register();
    cg_pcre2::lazy::get_or_init(cell, make)
}

} // verus!

/// Counts the units before the first zero unit at `p`, for the wide
/// widths (the 8-bit one uses `strlen`).
///
/// # Safety
///
/// As [`Unit::zero_terminated`].
unsafe fn wide_zero_terminated<'a, U: Unit>(p: *const U) -> &'a [U] {
    let mut n = 0usize;
    loop {
        // The units up to the terminator are readable (caller contract),
        // and none of the ones before `n` was zero, so unit `n` is in the
        // string.
        let at = p.wrapping_add(n);
        // SAFETY: as above: `at` is an aligned, readable unit.
        let unit = unsafe { at.read() };
        if unit == U::NUL {
            break;
        }
        n += 1;
    }
    // SAFETY: `n` aligned, readable units at `p` (caller contract); a
    // real string is within one allocation, so n * size_of::<U>() is at
    // most isize::MAX.
    unsafe { core::slice::from_raw_parts(p, n) }
}

verus! {

impl Unit for u8 {
    const TAG: u8 = 0;
    const NUL: u8 = 0;
    const EFFECTIVE_LINKSIZE: u32 = 2;

    proof fn lemma_size() {
        broadcast use vstd::layout::layout_of_primitives;
    }

    fn from_ascii(b: u8) -> u8 {
        b
    }

    fn ne_bytes(self) -> [u8; 4] {
        [self, 0, 0, 0]
    }

    /// Trusted (S-ce5): `strlen` over the C caller's zero-terminated
    /// units.
    #[verifier::external_body]
    unsafe fn zero_terminated<'a>(p: *const u8) -> &'a [u8] {
        // SAFETY: caller contract: a NUL-terminated string, valid for 'a.
        unsafe { CStr::from_ptr(p.cast::<c_char>()) }.to_bytes()
    }

    /// The built tables, or on the first call [`tables_init`]'s.
    #[inline(always)]
    fn code_tables() -> &'static Tables<u8> {
        match TABLES_8.get() {
            Some(t) => t,
            None => tables_init(&TABLES_8, new_tables_8),
        }
    }

    fn built_tables() -> Option<&'static Tables<u8>> {
        TABLES_8.get()
    }

    #[inline(always)]
    fn front_of(f: &mut compiled::Fronts) -> &mut compiled::Front<u8> {
        &mut f.f8
    }

    #[inline(always)]
    fn run_local<V: local::Visit<u8>>(c: &mut local::Caches, v: V, held: &mut Option<Arc<Regex<u8>>>) -> Option<Arc<Regex<u8>>> {
        // The sets' room first, which may fail where `visit` must not.
        if !local::make_room(&mut c.c8) {
            return None;
        }
        let ghost (c0, v0, h0) = (c.c8, v, *held);
        let r = v.visit(&mut c.c8, held);
        assert(v0.post(c0, c.c8, h0, *held, r));
        r
    }
}

impl Unit for u16 {
    const TAG: u8 = 16;
    const NUL: u16 = 0;
    const EFFECTIVE_LINKSIZE: u32 = 2;

    proof fn lemma_size() {
        broadcast use vstd::layout::layout_of_primitives;
    }

    fn from_ascii(b: u8) -> u16 {
        u16::from(b)
    }

    #[allow(clippy::cast_possible_truncation)]
    fn ne_bytes(self) -> [u8; 4] {
        let (lo, hi) = (self as u8, (self >> 8u16) as u8);
        if cfg!(target_endian = "little") {
            [lo, hi, 0, 0]
        } else {
            [hi, lo, 0, 0]
        }
    }

    /// Trusted (S-ce5): [`wide_zero_terminated`] over the C caller's
    /// zero-terminated units.
    #[verifier::external_body]
    unsafe fn zero_terminated<'a>(p: *const u16) -> &'a [u16] {
        // SAFETY: caller contract.
        unsafe { wide_zero_terminated(p) }
    }

    /// The built tables, or on the first call [`tables_init`]'s.
    #[inline(always)]
    fn code_tables() -> &'static Tables<u16> {
        match TABLES_16.get() {
            Some(t) => t,
            None => tables_init(&TABLES_16, new_tables_16),
        }
    }

    fn built_tables() -> Option<&'static Tables<u16>> {
        TABLES_16.get()
    }

    #[inline(always)]
    fn front_of(f: &mut compiled::Fronts) -> &mut compiled::Front<u16> {
        &mut f.f16
    }

    #[inline(always)]
    fn run_local<V: local::Visit<u16>>(c: &mut local::Caches, v: V, held: &mut Option<Arc<Regex<u16>>>) -> Option<Arc<Regex<u16>>> {
        // The sets' room first, which may fail where `visit` must not.
        if !local::make_room(&mut c.c16) {
            return None;
        }
        let ghost (c0, v0, h0) = (c.c16, v, *held);
        let r = v.visit(&mut c.c16, held);
        assert(v0.post(c0, c.c16, h0, *held, r));
        r
    }
}

impl Unit for u32 {
    const TAG: u8 = 32;
    const NUL: u32 = 0;
    const EFFECTIVE_LINKSIZE: u32 = 4;

    proof fn lemma_size() {
        broadcast use vstd::layout::layout_of_primitives;
    }

    fn from_ascii(b: u8) -> u32 {
        u32::from(b)
    }

    #[allow(clippy::cast_possible_truncation)]
    fn ne_bytes(self) -> [u8; 4] {
        let b = [self as u8, (self >> 8u32) as u8, (self >> 16u32) as u8, (self >> 24u32) as u8];
        if cfg!(target_endian = "little") {
            b
        } else {
            [b[3], b[2], b[1], b[0]]
        }
    }

    /// Trusted (S-ce5): [`wide_zero_terminated`] over the C caller's
    /// zero-terminated units.
    #[verifier::external_body]
    unsafe fn zero_terminated<'a>(p: *const u32) -> &'a [u32] {
        // SAFETY: caller contract.
        unsafe { wide_zero_terminated(p) }
    }

    /// The built tables, or on the first call [`tables_init`]'s.
    #[inline(always)]
    fn code_tables() -> &'static Tables<u32> {
        match TABLES_32.get() {
            Some(t) => t,
            None => tables_init(&TABLES_32, new_tables_32),
        }
    }

    fn built_tables() -> Option<&'static Tables<u32>> {
        TABLES_32.get()
    }

    #[inline(always)]
    fn front_of(f: &mut compiled::Fronts) -> &mut compiled::Front<u32> {
        &mut f.f32
    }

    #[inline(always)]
    fn run_local<V: local::Visit<u32>>(c: &mut local::Caches, v: V, held: &mut Option<Arc<Regex<u32>>>) -> Option<Arc<Regex<u32>>> {
        // The sets' room first, which may fail where `visit` must not.
        if !local::make_room(&mut c.c32) {
            return None;
        }
        let ghost (c0, v0, h0) = (c.c32, v, *held);
        let r = v.visit(&mut c.c32, held);
        assert(v0.post(c0, c.c32, h0, *held, r));
        r
    }
}

/// Bytes `units` code units of `U` take; `None` past `isize::MAX`, which
/// no buffer reaches (design 5.3: such a length is refused, not read).
pub(crate) fn byte_len<U>(units: usize) -> (r: Option<usize>)
    ensures
        r is Some <==> units * size_of::<U>() <= isize::MAX,
        r matches Some(n) ==> n == units * size_of::<U>(),
{
    match units.checked_mul(size_of::<U>()) {
        Some(n) if n <= isize::MAX as usize => Some(n),
        _ => None,
    }
}

} // verus!

/// Declares `Name`, which holds a C function pointer of type `F` as a value
/// verified code can store and move:
///
/// ```text
/// /// docs
/// pub struct Name<U>(F);
/// ```
///
/// The struct is `#[repr(transparent)]` over a function pointer, so
/// `Option<Name>` has the layout and the C ABI of `Option<F>`, C's
/// nullable function pointer (the `Option` representation guarantee): an
/// export takes `Option<Name>` where its C signature has `F`, which
/// `verus!` rejects, and a Rust caller passes `Some(Name(f))`. The pointer
/// has the struct's visibility. It is `Copy` with no bound on its type
/// parameter. The invoking module declares it to Verus as an opaque type
/// (`external_type_specification`), so verified code never reads the
/// pointer (`.0`); only trusted code does.
macro_rules! fn_ptr {
    (
        $(#[$attr:meta])*
        $vis:vis struct $name:ident $(<$p:ident>)? ($fn:ty);
    ) => {
        $(#[$attr])*
        #[repr(transparent)]
        #[derive(Debug)]
        $vis struct $name $(<$p>)? ($vis $fn);

        // By hand: derive would bound the type parameter, which a
        // function pointer does not need.
        impl $(<$p>)? Clone for $name $(<$p>)? {
            fn clone(&self) -> Self {
                *self
            }
        }

        impl $(<$p>)? Copy for $name $(<$p>)? {}
    };
}
pub(crate) use fn_ptr;

/// Defines the `_8`, `_16` and `_32` exports of generic entry points
/// (design 4.9 rule 7). Each entry is
///
/// ```text
/// /// docs, with a # Safety section
/// fn body [name_8, name_16, name_32] (arg: Type<U>, ...) -> Ret<U>;
/// ```
///
/// where `body` is an `unsafe fn` generic over `U: Unit` in the invoking
/// module, and the argument and return types name the code unit `U`; a C
/// function pointer argument is its [`fn_ptr!`] wrapper. Each width's
/// wrappers go in a private module (`w8`, `w16`, `w32`) in which `U` is
/// that width's unit, and are re-exported from the invoking module. The
/// wrappers are written inside `verus!`, so each is verified: its call
/// meets the body's contract. Invoke it once per module.
macro_rules! exports {
    ($(
        $(#[$attr:meta])*
        fn $body:ident [$n8:ident, $n16:ident, $n32:ident]
            ($($arg:ident: $ty:ty),* $(,)?) $(-> $ret:ty)?;
    )*) => {
        $crate::width::exports!(@width w8, u8,
            $($(#[$attr])* fn $body $n8 ($($arg: $ty),*) $(-> $ret)?;)*);
        $crate::width::exports!(@width w16, u16,
            $($(#[$attr])* fn $body $n16 ($($arg: $ty),*) $(-> $ret)?;)*);
        $crate::width::exports!(@width w32, u32,
            $($(#[$attr])* fn $body $n32 ($($arg: $ty),*) $(-> $ret)?;)*);
        pub use w8::*;
        pub use w16::*;
        pub use w32::*;
    };
    (@width $m:ident, $unit:ty, $(
        $(#[$attr:meta])*
        fn $body:ident $name:ident ($($arg:ident: $ty:ty),*) $(-> $ret:ty)?;
    )*) => {
        mod $m {
            #[allow(unused_imports)]
            use super::*;

            verus! {

            /// The code unit of this width's exports.
            type U = $unit;
            $(
                $(#[$attr])*
                // Verus checks the body but takes `no_mangle` on trust:
                // S-ew1 (verus/theorems/EW1.md), whose evidence is
                // ci/abi.sh's export check.
                #[verifier::assume_unsupported_attributes]
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $name($($arg: $ty),*) $(-> $ret)? {
                    // SAFETY: the caller's contract is the body's (the
                    // # Safety section above).
                    unsafe { super::$body::<U>($($arg),*) }
                }
            )*

            } // verus!
        }
    };
}
pub(crate) use exports;

#[cfg(test)]
mod tests {
    use super::*;

    // A width's tables make two RandomStates, so their builder prepares
    // the thread first (design 5.3 rule 9): on a fresh thread, building
    // tables leaves it prepared. Every live width's tables are built by
    // `create`, under compile's guard, so no entry point reaches this as a
    // thread's first prepare; a cell of its own reaches it here.
    #[test]
    fn building_the_tables_prepares_the_thread() {
        static CELL: OnceLock<Tables<u8>> = OnceLock::new();
        std::thread::spawn(|| {
            assert!(
                !crate::cancel::ready(),
                "before: got = prepared, wanted = not"
            );
            tables_init(&CELL, new_tables_8);
            assert!(
                crate::cancel::ready(),
                "after: got = not prepared, wanted = prepared"
            );
        })
        .join()
        .unwrap();
    }

    #[test]
    fn magic_words() {
        assert_eq!(
            magic(*b"pcre3md", <u8 as Unit>::TAG),
            u64::from_be_bytes(*b"pcre3md\0")
        );
        let words = [
            magic(*b"pcre3md", <u8 as Unit>::TAG),
            magic(*b"pcre3md", <u16 as Unit>::TAG),
            magic(*b"pcre3md", <u32 as Unit>::TAG),
        ];
        assert!(words[0] != words[1] && words[1] != words[2] && words[0] != words[2]);
    }

    // A 16-bit string ends at the first zero unit, not the first zero
    // byte.
    #[test]
    fn zero_terminated_units() {
        let s: [u16; 4] = [0x100, 0x41, 0, 0x42];
        // SAFETY: a zero unit at index 2.
        assert_eq!(unsafe { u16::zero_terminated(s.as_ptr()) }, &[0x100, 0x41]);
        let s: [u32; 3] = [0x1_0000, 0, 7];
        // SAFETY: a zero unit at index 1.
        assert_eq!(unsafe { u32::zero_terminated(s.as_ptr()) }, &[0x1_0000]);
        let s = [0u16];
        // SAFETY: a zero unit at index 0.
        assert!(unsafe { u16::zero_terminated(s.as_ptr()) }.is_empty());
    }

    #[test]
    fn byte_lengths() {
        assert_eq!(byte_len::<u16>(3), Some(6));
        let max = isize::MAX.unsigned_abs();
        assert_eq!(byte_len::<u8>(max), Some(max));
        assert_eq!(byte_len::<u16>(max / 2), Some(max - 1));
        assert_eq!(byte_len::<u16>(max / 2 + 1), None);
        assert_eq!(byte_len::<u32>(usize::MAX), None);
    }
}
