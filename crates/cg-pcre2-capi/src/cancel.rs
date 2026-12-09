//! Thread cancellation: no entry point is a cancellation point (design
//! 5.3 rule 9, #313).
//!
//! glibc acts on a pending `pthread_cancel` only at a cancellation point
//! (`read`, `write`, `getrandom`, `pthread_join`, ...), by unwinding the
//! thread from there. libpcre2 makes no such call, so a thread cancelled
//! while it is inside the library is unwound at its next cancellation
//! point outside it; VTest2 cancels its syslog threads that way while they
//! may be in `pcre2_compile` or `pcre2_match`. An unwind that started
//! inside cg-pcre2 would reach the entry point's `catch_unwind` ([`guard`]),
//! which cannot pass a foreign exception on, and glibc then aborts the
//! process ("FATAL: exception not rethrown").
//!
//! cg-pcre2 reached two cancellation points, both in lazily run code:
//!
//! - `getrandom`, where it is a system call (glibc on kernels without the
//!   vDSO `getrandom`, before Linux 6.11, and musl): Rust's
//!   `RandomState::new` draws a thread's hash keys from it on its first
//!   call in that thread, and only derives new keys from them afterwards. cg-pcre2's keyed code check (`code.rs`) and
//!   regex-automata's maps (the linear engine, design 4.4) make
//!   `RandomState`s. So [`prepare`] makes the first one of each thread
//!   with cancellation disabled, before any entry point's body runs.
//!   `pcre2_match` and `pcre2_jit_match` run it later instead
//!   ([`crate::guard_unprepared`]): before a registry lookup
//!   (`code::resolve_found`, and `pcre2_jit_match`'s check of an
//!   unrecorded mode) and before the matcher and the ask for the native
//!   entry's code after `pcre2_jit_compile` (`Regex::native_ask`, which
//!   may build the automaton). What runs before those makes no
//!   `RandomState`: the argument checks, the match data's own pattern
//!   (`code::resolve_cached_checked`'s held path), the registry's epoch,
//!   and the native code's entry, which never builds the automaton
//!   (`Linear::built`). The epoch's tables (`Unit::code_tables`) make two
//!   when they are built; their builder, `width::tables_init`, runs
//!   [`prepare`] first, so reading the epoch makes no `RandomState` before
//!   [`prepare`] whatever path reached it.
//!   `pcre2_get_ovector_pointer` also runs under
//!   [`crate::guard_unprepared`] and never runs [`prepare`]: it tests the
//!   match data for NULL, reads its magic word and returns the box's
//!   pointer, none of which makes a `RandomState`. So does
//!   `pcre2_match_data_create`, which reads its general context and
//!   allocates the block and the ovector (#1280).
//! - `open`, in `std::thread::available_parallelism`, which regex-automata
//!   asks for the default size of a regex's cache pool; the linear engine
//!   sets the size instead.
//!
//! Nothing else in cg-pcre2 makes a system call that is a cancellation point
//! (no I/O, sleeping or thread joins outside tests). `tests/abi/cancel.c`
//! calls the entry points with a cancel pending.
//!
//! The caller's own code that cg-pcre2 calls back (the callouts, the compile
//! recursion guard, a general context's `malloc` and `free`) may reach a
//! cancellation point, where libpcre2 lets glibc unwind through its C
//! frames. cg-pcre2 runs each such call through [`call_back`], with
//! cancellation disabled, so the cancel stays pending until the caller's
//! next cancellation point after the entry point returns (#356,
//! `tests/abi/cancel_callback.c`).
//!
//! [`guard`]: crate::guard

use core::cell::Cell;
use std::collections::hash_map::RandomState;
use vstd::prelude::*;

thread_local! {
    /// This thread's hash keys are drawn ([`prepare`]).
    static READY: Cell<bool> = const { Cell::new(false) };
}

verus! {

/// Draws this thread's hash keys with cancellation disabled, once per
/// thread, so that no later `RandomState::new` in it calls `getrandom`.
/// Every entry point runs it first ([`crate::guard`]) but four:
/// `pcre2_match` and `pcre2_jit_match` run it before each step that may
/// make a `RandomState`, and `pcre2_get_ovector_pointer` and
/// `pcre2_match_data_create`, which make none, never run it. The check is inlined and the first call's work
/// kept out of line. Called out
/// of line, the check took 0.5 to 0.85% of a short `pcre2_match` call's
/// profile samples, plus its thread-local lookup.
#[inline]
pub(crate) fn prepare() {
    if !ready() {
        prepare_slow();
    }
}

/// Whether this thread is prepared ([`prepare`]); tests also check with it
/// that an entry point prepares the thread before each step that may make
/// a `RandomState`, and skips it where none does.
///
/// Trusted (verus/theorems/CX1.md, S-cn1): a read of the thread-local
/// flag, which Verus does not model; it states nothing.
#[verifier::external_body]
#[inline(always)]
pub(crate) fn ready() -> bool {
    READY.get()
}

/// Marks this thread prepared ([`prepare`]).
///
/// Trusted (S-cn1): a write of the thread-local flag; it states nothing.
#[verifier::external_body]
#[inline(always)]
fn set_ready() {
    READY.set(true);
}

/// Makes and drops a `RandomState`: this thread's first draws its keys.
///
/// Trusted (S-cn1): std's `RandomState`, which Verus does not model; it
/// states nothing.
#[verifier::external_body]
#[inline(always)]
fn draw_keys() {
    drop(RandomState::new());
}

/// [`prepare`]'s first call in a thread.
#[cold]
#[inline(never)]
fn prepare_slow() {
    without_cancellation(draw_keys);
    set_ready();
}

/// Calls back into the caller's code (a callout, the compile recursion
/// guard, a general context's allocator) with this thread's cancellation
/// disabled, then restores the previous state (design 5.3 rule 9). A
/// cancel pending before or made during the call is acted on at the
/// caller's next cancellation point, after the entry point returns,
/// instead of unwinding through cg-pcre2. A callback that unwinds anyway
/// (`pthread_exit`, a C++ exception) reaches [`crate::guard`], which
/// aborts the process (design 5.3 rule 1, ABI-019). The result is `f`'s.
pub(crate) fn call_back<R>(f: impl FnOnce() -> R) -> (r: R)
    requires
        f.requires(()),
    ensures
        f.ensures((), r),
{
    without_cancellation(f)
}

} // verus!

#[cfg(all(target_os = "linux", not(miri)))]
mod sys {
    use core::ffi::c_int;

    /// `PTHREAD_CANCEL_DISABLE` in glibc and musl.
    pub(super) const PTHREAD_CANCEL_DISABLE: c_int = 1;

    unsafe extern "C" {
        /// `int pthread_setcancelstate(int state, int *oldstate)`: not a
        /// cancellation point itself.
        pub(super) fn pthread_setcancelstate(state: c_int, oldstate: *mut c_int) -> c_int;
    }
}

verus! {

/// Disables this thread's cancellation: the state before, or `None` if
/// `pthread_setcancelstate` failed (it cannot for a valid state) and left
/// it as it was.
///
/// Trusted (verus/theorems/CX1.md, S-cn1): the C call, which changes only
/// the calling thread's cancel state; it states nothing.
#[cfg(all(target_os = "linux", not(miri)))]
#[verifier::external_body]
#[inline(always)]
fn disable_cancellation() -> Option<core::ffi::c_int> {
    let mut old: core::ffi::c_int = 0;
    // SAFETY: changes only the calling thread's cancel state and writes
    // the previous one to `old`, a valid c_int.
    let rc = unsafe { sys::pthread_setcancelstate(sys::PTHREAD_CANCEL_DISABLE, &raw mut old) };
    if rc != 0 { None } else { Some(old) }
}

/// Elsewhere (the host tests on macOS) there is no Linux library to keep
/// compatible, and Miri cannot call `pthread_setcancelstate`: nothing is
/// disabled, so [`without_cancellation`] runs `f` as it is.
///
/// Trusted (S-cn1): `make verus` checks the Linux build, not this one; it
/// states nothing.
#[cfg(any(not(target_os = "linux"), miri))]
#[verifier::external_body]
#[inline(always)]
fn disable_cancellation() -> Option<core::ffi::c_int> {
    None
}

/// Sets this thread's cancel state back to `state`, one
/// [`disable_cancellation`] reported.
///
/// Trusted (S-cn1): the C call; it states nothing and does not unwind.
#[cfg(all(target_os = "linux", not(miri)))]
#[verifier::external_body]
#[inline(always)]
fn restore_cancellation(state: core::ffi::c_int)
    opens_invariants none
    no_unwind
{
    // SAFETY: sets the calling thread's own cancel state to the value
    // pthread_setcancelstate reported; NULL oldstate is allowed (glibc,
    // musl).
    unsafe { sys::pthread_setcancelstate(state, core::ptr::null_mut()) };
}

/// Elsewhere [`disable_cancellation`] reports no state, so this is never
/// called.
///
/// Trusted (S-cn1): as this build's `disable_cancellation`.
#[cfg(any(not(target_os = "linux"), miri))]
#[verifier::external_body]
#[inline(always)]
fn restore_cancellation(_state: core::ffi::c_int)
    opens_invariants none
    no_unwind
{
}

/// [`without_cancellation`]'s guard: dropped when `f` returns or unwinds,
/// it restores the state before.
struct Restore(core::ffi::c_int);

impl Drop for Restore {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        restore_cancellation(self.0);
    }
}

/// Runs `f` with this thread's cancellation disabled, then restores the
/// previous state (also if `f` panics). A cancel that arrives meanwhile
/// stays pending until the caller's next cancellation point. The result
/// is `f`'s.
fn without_cancellation<R>(f: impl FnOnce() -> R) -> (r: R)
    requires
        f.requires(()),
    ensures
        f.ensures((), r),
{
    match disable_cancellation() {
        // Linux cannot fail for a valid state; run `f` as it is if it
        // does, and elsewhere.
        None => f(),
        Some(old) => {
            let _restore = Restore(old);
            f()
        },
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prepare_runs_once_per_thread() {
        prepare();
        assert!(READY.get());
        prepare();
        std::thread::spawn(|| {
            assert!(!READY.get());
            prepare();
            assert!(READY.get());
        })
        .join()
        .unwrap();
    }

    #[test]
    fn without_cancellation_returns_the_value() {
        assert_eq!(without_cancellation(|| 7), 7);
    }

    /// The calling thread's cancel state (0 enabled, 1 disabled).
    #[cfg(all(target_os = "linux", not(miri)))]
    fn state() -> core::ffi::c_int {
        let mut old = 0;
        // SAFETY: changes only this thread's cancel state, written back
        // just below.
        unsafe { sys::pthread_setcancelstate(sys::PTHREAD_CANCEL_DISABLE, &raw mut old) };
        // SAFETY: restores the state read just above.
        unsafe { sys::pthread_setcancelstate(old, core::ptr::null_mut()) };
        old
    }

    // Disabled inside, restored after, also after a panic.
    #[cfg(all(target_os = "linux", not(miri)))]
    #[test]
    fn cancellation_is_disabled_inside_and_restored() {
        assert_eq!(state(), 0);
        assert_eq!(without_cancellation(state), 1);
        assert_eq!(state(), 0);
        let r = std::panic::catch_unwind(|| without_cancellation(|| panic!("in f")));
        assert!(r.is_err());
        assert_eq!(state(), 0);
    }

    // call_back disables it too, and nests: an inner call leaves it
    // disabled for the rest of the outer one.
    #[cfg(all(target_os = "linux", not(miri)))]
    #[test]
    fn call_back_disables_cancellation_and_nests() {
        assert_eq!(state(), 0);
        assert_eq!(call_back(|| (call_back(state), state())), (1, 1));
        assert_eq!(state(), 0);
    }
}
