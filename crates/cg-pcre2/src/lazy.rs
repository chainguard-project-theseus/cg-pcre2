//! Lazily built parts that a fork cannot leave half built (#1712).
//!
//! `fork` copies only the thread that calls it. std's
//! `OnceLock::get_or_init` runs its build with the cell marked as
//! running, so a child forked while another thread was inside a build
//! inherits the mark, and its first use of the cell waits forever.
//!
//! [`get_or_init`] builds outside the cell instead: each caller that finds the
//! cell empty builds the value itself, and only then moves it in
//! ([`publish`]). The first value in is kept and a later one is dropped,
//! so threads that ask for the same empty part at once each pay for a
//! build. The move ([`set`], which a part set without a build uses too)
//! is the one step that marks the cell as running, and it runs inside
//! the fork gate ([`GATE`]): cg-pcre2-capi's `pthread_atfork` prepare
//! handler calls [`fork_prepare`], which waits for the moves under way
//! and holds new ones back until [`fork_parent`] or [`fork_child`] lets
//! them go. A child
//! then finds every cell either set or empty, never running.

use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use vstd::prelude::*;

/// The fork gate: the number of threads inside [`set`]'s move in the low
/// half, and the number of forks under way, each from its prepare
/// handler to its parent or child handler ([`fork_prepare`],
/// [`fork_parent`], [`fork_child`]), in units of [`FORK`] in the high
/// half. A count, not a bit: two threads can fork at once, and the first
/// one's parent handler must not let moves in while the second's fork
/// is still under way.
static GATE: AtomicUsize = AtomicUsize::new(0);

/// One fork under way, in [`GATE`].
const FORK: usize = 1 << (usize::BITS / 2);

verus! {

/// The cell's value, built with `f` if the cell was empty, as
/// `OnceLock::get_or_init` (engine.rs's contract, S-s3-12) but with the
/// build outside the cell (the module comment). It states nothing of the
/// value. The name is the one CD1's compile-inputs check reads: the
/// calls in its arguments are lazy builders (verus/theorems/CD1.md).
#[inline(always)]
pub fn get_or_init<T, F: FnOnce() -> T>(cell: &OnceLock<T>, f: F) -> &T
    requires
        f.requires(()),
{
    match cell.get() {
        Some(v) => v,
        None => build(cell, f),
    }
}

/// [`get_or_init`]'s build, out of line.
#[cold]
#[inline(never)]
fn build<T, F: FnOnce() -> T>(cell: &OnceLock<T>, f: F) -> &T
    requires
        f.requires(()),
{
    let v = f();
    publish(cell, v)
}

/// Moves `v` into `cell` unless another value is there, and gives the
/// cell's value; a value that lost is dropped after the move, outside the
/// gate.
///
/// Trusted (verus/theorems/EN2.md, S-s3-20): `OnceLock::get` after
/// [`set`], which leaves the cell set; it states nothing.
#[verifier::external_body]
fn publish<T>(cell: &OnceLock<T>, v: T) -> &T {
    drop(set(cell, v));
    match cell.get() {
        Some(v) => v,
        None => unreachable!("a set cell is empty"),
    }
}

/// `OnceLock::set` inside the fork gate: `Err(v)` when the cell held a
/// value already. Every set of a lazily built part goes through here, so
/// a fork never finds a cell running.
///
/// Trusted (EN2.md, S-s3-20): the gate's atomics, which Verus does not
/// model; it states nothing.
#[verifier::external_body]
pub fn set<T>(cell: &OnceLock<T>, v: T) -> Result<(), T> {
    // In only while no fork is under way: once the prepare handler's
    // part has seen no move under way, none starts until the fork is done,
    // so the child inherits a gate with no move in it.
    let mut seen = GATE.load(Ordering::SeqCst);
    loop {
        if seen >= FORK {
            std::thread::yield_now();
            seen = GATE.load(Ordering::SeqCst);
        } else {
            match GATE.compare_exchange_weak(seen, seen + 1, Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => break,
                Err(now) => seen = now,
            }
        }
    }
    let r = cell.set(v);
    GATE.fetch_sub(1, Ordering::SeqCst);
    r
}

/// The prepare handler's part: holds new moves back, then waits for the
/// ones under way, so the fork finds no cell running.
///
/// Trusted (EN2.md, S-s3-20): the gate's atomics; it states nothing.
#[verifier::external_body]
pub fn fork_prepare() {
    GATE.fetch_add(FORK, Ordering::SeqCst);
    while GATE.load(Ordering::SeqCst) & (FORK - 1) != 0 {
        std::thread::yield_now();
    }
}

/// The parent handler's part: this fork is done; the held-back moves go
/// once no other fork is under way.
///
/// Trusted (EN2.md, S-s3-20): the gate's atomics; it states nothing.
#[verifier::external_body]
pub fn fork_parent() {
    GATE.fetch_sub(FORK, Ordering::SeqCst);
}

/// The child handler's part: opens the gate. The child has one thread,
/// so no other fork is under way in it, and no move either: none starts
/// while this fork is counted.
///
/// Trusted (EN2.md, S-s3-20): the gate's atomics; it states nothing.
#[verifier::external_body]
pub fn fork_child() {
    GATE.store(0, Ordering::SeqCst);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicBool;
    use std::time::Duration;

    // Each caller that finds the cell empty builds; the first value in is
    // the one every caller gets.
    #[test]
    fn the_first_value_in_is_kept() {
        let cell = OnceLock::new();
        assert_eq!(*get_or_init(&cell, || 1), 1);
        assert_eq!(*get_or_init(&cell, || 2), 1);
        let other = OnceLock::new();
        assert_eq!(*publish(&other, 3), 3);
        assert_eq!(*publish(&other, 4), 3);
    }

    // A build another thread is inside does not hold this thread's
    // `get_or_init` up: it builds its own value.
    #[test]
    fn a_build_under_way_does_not_hold_another_caller() {
        let cell: OnceLock<u32> = OnceLock::new();
        let (inside, go) = (AtomicBool::new(false), AtomicBool::new(false));
        std::thread::scope(|s| {
            let slow = s.spawn(|| {
                *get_or_init(&cell, || {
                    inside.store(true, Ordering::SeqCst);
                    while !go.load(Ordering::SeqCst) {
                        std::thread::yield_now();
                    }
                    1
                })
            });
            while !inside.load(Ordering::SeqCst) {
                std::thread::yield_now();
            }
            assert_eq!(*get_or_init(&cell, || 2), 2);
            go.store(true, Ordering::SeqCst);
            assert_eq!(slow.join().unwrap(), 2);
        });
    }

    // The gate tests run one at a time: each reads what the others set.
    static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

    // While a fork is under way, a move waits until the parent handler's
    // part lets it go. (Other tests' moves only wait for these tests.)
    #[test]
    fn a_move_waits_out_the_fork() {
        let _one = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        fork_prepare();
        let cell: OnceLock<u32> = OnceLock::new();
        let done = AtomicBool::new(false);
        std::thread::scope(|s| {
            s.spawn(|| {
                let _ = get_or_init(&cell, || 1);
                done.store(true, Ordering::SeqCst);
            });
            std::thread::sleep(Duration::from_millis(100));
            assert!(!done.load(Ordering::SeqCst), "the move waited");
            assert!(cell.get().is_none());
            fork_parent();
        });
        assert!(done.load(Ordering::SeqCst));
        assert_eq!(cell.get(), Some(&1));
    }

    // The prepare handler's part waits for a move already under way, so
    // the fork never copies a cell in the middle of `OnceLock::set`.
    #[test]
    fn the_prepare_part_waits_for_a_move_under_way() {
        let _one = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        // A move under way, as `set` counts one in.
        GATE.fetch_add(1, Ordering::SeqCst);
        let done = AtomicBool::new(false);
        std::thread::scope(|s| {
            s.spawn(|| {
                fork_prepare();
                done.store(true, Ordering::SeqCst);
            });
            std::thread::sleep(Duration::from_millis(100));
            assert!(!done.load(Ordering::SeqCst), "the prepare part waited");
            GATE.fetch_sub(1, Ordering::SeqCst);
        });
        assert!(done.load(Ordering::SeqCst));
        fork_parent();
    }

    // Two forks at once: the first one's parent handler does not let a
    // move in while the second is still under way.
    #[test]
    fn a_move_waits_while_any_fork_is_under_way() {
        let _one = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        fork_prepare();
        fork_prepare();
        fork_parent();
        let cell: OnceLock<u32> = OnceLock::new();
        let done = AtomicBool::new(false);
        std::thread::scope(|s| {
            s.spawn(|| {
                let _ = get_or_init(&cell, || 1);
                done.store(true, Ordering::SeqCst);
            });
            std::thread::sleep(Duration::from_millis(100));
            assert!(
                !done.load(Ordering::SeqCst),
                "the move waited for the second fork"
            );
            fork_parent();
        });
        assert!(done.load(Ordering::SeqCst));
        assert_eq!(cell.get(), Some(&1));
    }
}
