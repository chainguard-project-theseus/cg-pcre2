//! Fork safety (#1614): `pthread_atfork` handlers for the side tables'
//! locks.
//!
//! `fork` copies only the thread that calls it. A lock another thread
//! held at that moment stays held in the child, which then waits on it
//! forever: a registry shard's `RwLock` (`code::registry`) or one of the
//! `cache`, `invalid` and `compiled` mutexes of a width's `Tables`.
//! libpcre2 keeps no process-wide state and has nothing to inherit.
//!
//! The first use of any width's tables (`width::tables_init`) registers
//! three handlers, once per process. The prepare handler takes every lock
//! of every width whose tables are built, in a fixed order
//! (`Tables::hold`), and keeps the guards in the forking thread's
//! [`HELD`]: glibc runs the prepare handler and then the parent or child
//! handler on that thread. The parent and child handlers drop them, which
//! releases every lock. It builds nothing: a width never used costs a
//! fork nothing.
//!
//! The lazily built parts (a pattern's native code, DFA and prefilter,
//! cg-pcre2's class tables, a width's tables and the header check's key)
//! are built outside their cells and moved in through
//! `cg_pcre2::lazy`'s fork gate (#1712). After taking the locks, the
//! prepare handler closes the gate ([`cg_pcre2::lazy::fork_prepare`]),
//! which waits for the moves under way; the parent and child handlers
//! open it again (`fork_parent`, `fork_child`). So a child finds each part built or empty, and builds
//! an empty one itself, where a `OnceLock` build under way at the fork
//! would have left it waiting forever. The gate is closed after the
//! locks: a thread held at the gate holds none of them, so the prepare
//! handler never waits on a lock that thread holds.
//!
//! Each handler's body runs under [`crate::guard`], so nothing unwinds
//! into libc.

use crate::code::Held;
use crate::object;
use crate::width::Unit;
use core::cell::Cell;
use vstd::prelude::*;

/// Every width's locks, as the prepare handler takes them.
type Each = (Option<Held<u8>>, Option<Held<u16>>, Option<Held<u32>>);

/// [`Each`] in a one-element boxed slice, made from a fallibly reserved
/// `Vec` ([`hold`]), so that [`HELD`] is two words of the library's
/// static TLS (`ci/abi.sh` holds it under glibc's 512 optional bytes,
/// #1280).
type Holds = Box<[Each]>;

thread_local! {
    /// The locks the prepare handler took, until the parent or child
    /// handler drops them.
    static HELD: Cell<Option<Holds>> = const { Cell::new(None) };
}

#[cfg(all(target_os = "linux", not(miri)))]
mod sys {
    unsafe extern "C" {
        /// `int pthread_atfork(void (*prepare)(void), void (*parent)(void),
        /// void (*child)(void))`. glibc's (from libc_nonshared.a) records
        /// the calling library's `__dso_handle`, and drops the handlers
        /// when `dlclose` unloads it.
        pub(super) fn pthread_atfork(
            prepare: Option<extern "C" fn()>,
            parent: Option<extern "C" fn()>,
            child: Option<extern "C" fn()>,
        ) -> core::ffi::c_int;
    }
}

verus! {

/// Registers the fork handlers, once per process; a later call does
/// nothing. A failed registration (`ENOMEM`) leaves the process as it was
/// before #1614.
///
/// Trusted (verus/theorems/CR11.md, S-cr26): `Once` and the C call, which
/// Verus does not model; it states nothing.
#[verifier::external_body]
pub(crate) fn register() {
    // Linux outside Miri, which has no `pthread_atfork`.
    #[cfg(all(target_os = "linux", not(miri)))]
    static ONCE: std::sync::Once = std::sync::Once::new();
    #[cfg(all(target_os = "linux", not(miri)))]
    ONCE.call_once(|| {
        // SAFETY: each handler is an `extern "C" fn()` whose body runs
        // under `guard`; glibc drops them when the library is unloaded.
        let _ = unsafe { sys::pthread_atfork(Some(prepare), Some(parent), Some(child)) };
    });
}

/// Puts `h` in this thread's [`HELD`], giving back what it held.
///
/// Trusted (CR11.md, S-cr26): the thread-local, which Verus does not
/// support; it states nothing.
#[verifier::external_body]
fn held_swap(h: Option<Holds>) -> Option<Holds> {
    HELD.replace(h)
}

/// `pthread_atfork`'s prepare handler: takes every side-table lock
/// ([`hold`]), then closes the lazy builds' gate ([`hold_all`]).
extern "C" fn prepare() {
    crate::guard((), hold_all)
}

/// `pthread_atfork`'s handler in the parent: counts this fork out of the
/// gate and releases the locks ([`release_parent`]).
extern "C" fn parent() {
    crate::guard((), release_parent)
}

/// `pthread_atfork`'s handler in the child: opens the gate and releases
/// the locks ([`release_child`]).
extern "C" fn child() {
    crate::guard((), release_child)
}

/// The locks ([`hold`]), then the lazy builds' gate
/// (`cg_pcre2::lazy::fork_prepare`), in that order (the module comment).
fn hold_all() {
    hold();
    cg_pcre2::lazy::fork_prepare();
}

/// Counts this fork out of the gate [`hold_all`] closed
/// (`cg_pcre2::lazy::fork_parent`) and drops the locks it took.
fn release_parent() {
    cg_pcre2::lazy::fork_parent();
    release();
}

/// Opens the gate [`hold_all`] closed (`cg_pcre2::lazy::fork_child`) and
/// drops the locks it took.
fn release_child() {
    cg_pcre2::lazy::fork_child();
    release();
}

/// Every lock of `U`'s tables, if a call has built them; a width never
/// used has no lock to take and costs the fork nothing. `None` too when
/// the room for the guards cannot be allocated
/// ([`crate::code::Tables::hold`]).
fn hold_built<U: Unit>() -> Option<Held<U>> {
    match U::built_tables() {
        Some(t) => t.hold(),
        None => None,
    }
}

/// Takes every lock of the 8-bit, then the 16-bit, then the 32-bit
/// tables that are built, and keeps them in [`HELD`].
///
/// [`HELD`] is touched first, before any lock is taken. A thread's first
/// access of it registers its destructor, which glibc's
/// `__cxa_thread_atexit_impl` does under the loader's `dl_load_lock`,
/// with a `calloc` it aborts on if that fails. Taking the loader lock
/// while holding the side tables' could deadlock against a `dlopen`
/// whose constructor calls the library; touching it first takes the
/// loader lock with none of ours held. That registration's abort on a
/// failed allocation is the one allocation here that is not fallible
/// (docs/abi-changes.md, ABI-044); it happens once per thread, before
/// any lock. Everything else allocates fallibly: the room for
/// [`HELD`]'s box is reserved before any lock is taken, and if it cannot
/// be, this takes no lock and the fork goes on as it did before #1614;
/// a width whose guards' room cannot be reserved is left unheld.
#[inline(always)]
fn hold() {
    // Registers HELD's destructor now, with no lock held (above). HELD
    // is `None` here: the parent or child handler of the previous fork
    // emptied it.
    let _ = held_swap(None);
    let mut room: Vec<Each> = Vec::new();
    if object::vec_try_reserve(&mut room, 1).is_err() {
        return;
    }
    let held = (hold_built::<u8>(), hold_built::<u16>(), hold_built::<u32>());
    object::vec_push(&mut room, held);
    // `None` only if the vector had spare room, which it has not after
    // reserving exactly one; the guards then drop here, unheld.
    let _ = held_swap(object::boxed(room));
}

/// Drops the locks [`hold`] took, which releases them.
fn release() {
    let _ = held_swap(None);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// How many of `U`'s 19 process-wide locks another thread finds free,
    /// once they all are, or what it last found after 10 s: other tests
    /// take them for short visits.
    fn all_free<U: Unit>() -> usize {
        let tables = U::code_tables();
        let start = std::time::Instant::now();
        loop {
            let n = crate::code::tests::free_locks(tables);
            if n == 19 || start.elapsed() > std::time::Duration::from_secs(10) {
                return n;
            }
            std::thread::yield_now();
        }
    }

    // With every width's tables built, the prepare handler holds all 19
    // locks of each of the 8-, 16- and 32-bit tables in this thread until
    // the parent handler, or the child handler, releases them; then the
    // library works as before. It calls the handlers itself and never
    // `register`, which only the library's first use calls (code.rs's
    // `a_child_forked_while_another_thread_holds_a_lock_does_not_hang`).
    #[test]
    fn prepare_holds_the_locks_until_the_parent_handler() {
        let _ = (u8::code_tables(), u16::code_tables(), u32::code_tables());
        let handlers: [(&str, extern "C" fn()); 2] = [("parent", parent), ("child", child)];
        for (name, handler) in handlers {
            prepare();
            let held = HELD.take();
            let each = held.as_deref().expect("prepare held the locks");
            assert_eq!(each.len(), 1);
            assert!(each[0].0.is_some() && each[0].1.is_some() && each[0].2.is_some());
            HELD.set(held);
            let tables = (u8::code_tables(), u16::code_tables(), u32::code_tables());
            assert_eq!(
                crate::code::tests::free_locks(tables.0),
                0,
                "8-bit, before {name}"
            );
            assert_eq!(
                crate::code::tests::free_locks(tables.1),
                0,
                "16-bit, before {name}"
            );
            assert_eq!(
                crate::code::tests::free_locks(tables.2),
                0,
                "32-bit, before {name}"
            );
            handler();
            assert!(HELD.take().is_none());
            assert_eq!(all_free::<u8>(), 19, "8-bit, after {name}");
            assert_eq!(all_free::<u16>(), 19, "16-bit, after {name}");
            assert_eq!(all_free::<u32>(), 19, "32-bit, after {name}");
        }
        let pattern = b"(a|b)+c";
        let (mut rc, mut off) = (0, 0usize);
        // SAFETY: the pattern is valid for its length, the out-parameters
        // are valid, and a NULL context is the default one.
        let code = unsafe {
            crate::code::pcre2_compile_8(
                pattern.as_ptr(),
                pattern.len(),
                0,
                &raw mut rc,
                &raw mut off,
                core::ptr::null_mut(),
            )
        };
        assert!(!code.is_null());
        // SAFETY: `code` is the live code just compiled, freed once.
        unsafe { crate::code::pcre2_code_free_8(code) };
    }

    // A child forked while another thread is inside a lazy build of a
    // shared pattern (here its first DFA match builds the DFA's compile)
    // does not wait for that build: it makes its own (#1712).
    #[cfg(all(target_os = "linux", not(miri)))]
    #[test]
    #[allow(clippy::multiple_unsafe_ops_per_block)]
    fn a_child_forked_during_another_threads_lazy_build_does_not_hang() {
        use crate::code::{Code, pcre2_code_free_8, pcre2_compile_8};
        use crate::dfa::pcre2_dfa_match_8;
        use crate::matching::MatchData;
        use crate::matching::{pcre2_match_data_create_8, pcre2_match_data_free_8};
        use core::ffi::c_int;
        use std::time::Instant;
        unsafe extern "C" {
            fn fork() -> c_int;
            fn waitpid(pid: c_int, status: *mut c_int, options: c_int) -> c_int;
            fn alarm(seconds: u32) -> u32;
            fn _exit(status: c_int) -> !;
        }
        /// A DFA match of `code` on "zz"; the first builds its DFA.
        fn dfa_run(code: *const Code, md: *mut MatchData, ws: &mut [c_int]) -> c_int {
            // SAFETY: `code` and `md` are live, the subject is valid for
            // its length, and `ws` holds `ws.len()` ints.
            unsafe {
                let s = b"zz";
                pcre2_dfa_match_8(
                    code,
                    s.as_ptr(),
                    s.len(),
                    0,
                    0,
                    md,
                    core::ptr::null_mut(),
                    ws.as_mut_ptr(),
                    ws.len(),
                )
            }
        }
        /// [`dfa_run`] with its own match data and workspace.
        fn dfa_once(code: *const Code) -> c_int {
            let mut ws = vec![0 as c_int; 1 << 16];
            // SAFETY: a NULL context is the default one.
            let md = unsafe { pcre2_match_data_create_8(4, core::ptr::null_mut()) };
            let rc = dfa_run(code, md, &mut ws);
            // SAFETY: `md` is live and freed once.
            unsafe { pcre2_match_data_free_8(md) };
            rc
        }
        let (mut inside, mut builds) = (0, Vec::new());
        let mut wait = std::time::Duration::from_millis(2);
        for attempt in 0..5 {
            // A distinct pattern each time, so the compile cache gives no
            // earlier attempt's built DFA.
            let mut pattern = format!("a{attempt}");
            for i in 0..4000 {
                pattern.push_str(&format!("|w{i}x{attempt}"));
            }
            pattern.push_str("|zz");
            let (mut rc, mut off) = (0, 0usize);
            let t0 = Instant::now();
            // SAFETY: the pattern is valid for its length, the
            // out-parameters are valid, and a NULL context is the default.
            let code = unsafe {
                pcre2_compile_8(
                    pattern.as_ptr(),
                    pattern.len(),
                    0,
                    &raw mut rc,
                    &raw mut off,
                    core::ptr::null_mut(),
                )
            };
            assert!(!code.is_null(), "rc {rc}");
            let compile = t0.elapsed();
            let (go, started) = std::sync::mpsc::channel();
            let addr = code as usize;
            let builder = std::thread::spawn(move || {
                let mut ws = vec![0 as c_int; 1 << 16];
                // SAFETY: a NULL context is the default one.
                let md = unsafe { pcre2_match_data_create_8(4, core::ptr::null_mut()) };
                // Just before the match, whose first step is the build.
                go.send(Instant::now()).unwrap();
                let rc = dfa_run(addr as *const Code, md, &mut ws);
                let done = Instant::now();
                // SAFETY: `md` is live and freed once.
                unsafe { pcre2_match_data_free_8(md) };
                (rc, done)
            });
            let start = started.recv().unwrap();
            std::thread::sleep(wait);
            let forked = Instant::now();
            // SAFETY: the child runs only this branch's calls and leaves by
            // `_exit`, never returning into the test harness.
            let pid = unsafe { fork() };
            if pid == 0 {
                // SAFETY: `alarm` and `_exit` take no pointers; `code` is
                // the child's copy of the live code.
                unsafe {
                    alarm(10);
                    _exit(if dfa_once(code) == 1 { 0 } else { 1 });
                }
            }
            assert!(pid > 0, "fork failed");
            let mut status: c_int = -1;
            // SAFETY: `status` is a valid out-parameter.
            let r = unsafe { waitpid(pid, &raw mut status, 0) };
            let (rc, done) = builder.join().unwrap();
            assert_eq!(rc, 1, "the builder's match");
            assert_eq!(r, pid);
            // 0 is a clean exit; 14 is SIGALRM (the child hung).
            assert_eq!(
                status, 0,
                "the child's wait status (attempt {attempt}, compile {compile:?})"
            );
            // Inside when the fork fell between the build's start and its
            // end; otherwise wait less next time.
            builds.push((done - start, forked - start));
            if start < forked && forked < done {
                inside += 1;
            } else {
                wait /= 2;
            }
            // SAFETY: `code` is live and freed once.
            unsafe { pcre2_code_free_8(code) };
            if inside >= 2 {
                break;
            }
        }
        assert!(
            inside > 0,
            "no fork landed inside the build: (build, fork) {builds:?}"
        );
    }
}
