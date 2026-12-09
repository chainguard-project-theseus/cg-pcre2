//! Executable memory for cg-pcre2's native code (design 4.7; the encoders
//! are in `cg_pcre2::linear::native`, safe code that runs nothing).
//!
//! - W^X: the code is copied into fresh read-write pages, the instruction
//!   cache is made coherent, and the pages become read-execute, never
//!   writable again. No page is ever writable and executable at once.
//!   (macOS, for development only: `MAP_JIT` pages, written with this
//!   thread's write protection off, which macOS keeps per thread.)
//! - A host that refuses executable memory (`MemoryDenyWriteExecute`,
//!   `PR_SET_MDWE`, SELinux `execmem`, seccomp) gets no native code, and
//!   the pattern runs as without it.
//! - Proved (JS1, JS2, JS3): every run is memory safe, keeps the ABI,
//!   returns within linear steps and answers as the program the code was
//!   encoded from. Anchored code (one-pass and dense) is an `Encoded`,
//!   whose invariant `cg-pcre2` proves of its bytes (`emit::encode`, JIT1
//!   statement 10), and `map_encoded` maps those bytes with no check at
//!   runtime. Find code (JF1) is an `EncodedFind`, whose invariant `cg-pcre2`
//!   proves the same way (`emit::encode_find`, JIT1 statement 9), and
//!   `map_encoded_find` maps it with no check either. The bytes proved are
//!   the bytes that run: the mapping function holds the only pointer to
//!   the pages until it returns them as executable, so nothing writes them
//!   after `pages_new`, and the entry is called only through the [`Code`]
//!   it returns. `check_program` and `check_find_program` run only in tests
//!   (`map_checked`, `map_checked_find`), on bytes read back from the
//!   writable pages.
//! - The mapping lives as long as the pattern's automaton, which owns it
//!   and which every match borrows for the whole call.
//!
//! - x86-64 (with the `x86-jit` feature, on by default, and in tests):
//!   the x86-64 placement `Encoded::x64_bytes` and
//!   `EncodedFind::x64_bytes` carry, proved to answer as the program
//!   (`x64_program_code`, `x64_find_program_code`), is mapped the same
//!   W^X way (a [`Code`] marked `x64`) and called as a plain System V
//!   call. Without
//!   BMI1 nothing is mapped, and the pattern runs as without native code.
//!
//! Trusted (S-jit-3): mmap, mprotect and munmap's contracts, the cache
//! maintenance sequence, the call through the entry pointer, and the
//! instruction model the checker proves against (S-jit-2); for x86-64
//! (S-jit-3-x64) the same, BMI1's detection and the System V call, over
//! S-jit-2-x64's model.

// Without a backend for the architecture, nothing maps code.
#![cfg_attr(not(target_arch = "aarch64"), allow(dead_code))]

use core::ffi::{c_int, c_void};

#[cfg(verus_keep_ghost)]
use cg_pcre2::linear::native::bt_program_code;
use cg_pcre2::linear::native::btcall::BtEncoded;
#[cfg(verus_keep_ghost)]
use cg_pcre2::linear::native::btcall::{
    bt_block0, bt_kept, bt_ran, bt_searched, bt_vk, calls_ok, lemma_bt_kept, lemma_bt_native, u64s,
};
#[cfg(test)]
use cg_pcre2::linear::native::btcall::{bt_vk_bytes, check_bt_bytes};
use cg_pcre2::linear::native::btcheck::Shape;
#[cfg(test)]
use cg_pcre2::linear::native::btenc::BtCode;
use cg_pcre2::linear::native::btenc::{B_HI, Ctx};
#[cfg(verus_keep_ghost)]
use cg_pcre2::linear::native::check::{Facts, Insn, cert, le_words};
#[cfg(verus_keep_ghost)]
use cg_pcre2::linear::native::op::x64::xbtn::{
    lemma_bt_kept_x64, lemma_bt_native_x64, x64_bt_program_code, xbt_ran,
};
use cg_pcre2::linear::native::{BtLayout, NativeBt, NativeBtCode};
use cg_pcre2::linear::native::{
    CODE_DATA, Encoded, EncodedFind, Entry, Found, Mapper, Native, NativeCode, NativeFind,
    NativeFindCode, Program, SLOTS, WIDE,
};
#[cfg(test)]
use cg_pcre2::linear::native::{check_find_program, check_program};
#[cfg(verus_keep_ghost)]
use cg_pcre2::linear::native::{
    find_program_code, program_code, x64_find_program_code, x64_program_code,
};
use cg_pcre2::options::UNSET;
use vstd::prelude::*;

const PROT_READ: c_int = 1;
const PROT_WRITE: c_int = 2;
const PROT_EXEC: c_int = 4;
const MAP_PRIVATE: c_int = 2;
#[cfg(target_os = "linux")]
const MAP_ANONYMOUS: c_int = 0x20;
#[cfg(target_os = "macos")]
const MAP_ANONYMOUS: c_int = 0x1000;
#[cfg(target_os = "macos")]
const MAP_JIT: c_int = 0x800;

unsafe extern "C" {
    fn mmap(
        addr: *mut c_void,
        len: usize,
        prot: c_int,
        flags: c_int,
        fd: c_int,
        off: i64,
    ) -> *mut c_void;
    #[cfg(target_os = "linux")]
    fn mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
    fn munmap(addr: *mut c_void, len: usize) -> c_int;
    #[cfg(target_os = "macos")]
    fn pthread_jit_write_protect_np(enabled: c_int);
    #[cfg(target_os = "macos")]
    fn sys_icache_invalidate(start: *mut c_void, len: usize);
}

verus! {

/// The C API's [`Mapper`].
#[derive(Debug)]
pub(crate) struct Exec;

} // verus!

/// The one [`Exec`].
pub(crate) static EXEC: Exec = Exec;

// SAFETY: the mapping is never written after `map` returns (no token for
// it is writable then), and calling it reads only the arguments; nothing
// in it is thread-local.
unsafe impl<const W: usize> Send for Code<W> {}
// SAFETY: as for Send: shared calls only read the code.
unsafe impl<const W: usize> Sync for Code<W> {}

verus! {

// Code of width `W` runs only with slot arrays of at least `W` slots: a
// [`WIDE`] program's code declines the [`SLOTS`] calls, as the trait says.
// `W` is a constant, so the narrow calls cost what they did. Verified
// (CX1): each call meets `find_at`'s and `search_at`'s `W <= N <= WIDE`,
// the narrow ones by that check, the wide ones by `Code`'s type invariant
// (`W` is the program's width, 16 or 32).
impl<const W: usize> NativeFind for Code<W> {
    fn find(&self, subject: &[u8], at: usize, out: &mut [usize; SLOTS]) -> Found {
        if W > SLOTS {
            return Found::Resume(at);
        }
        found(self.find_at(subject, at, out))
    }

    fn find_wide(&self, subject: &[u8], at: usize, out: &mut [usize; WIDE]) -> Found {
        proof {
            use_type_invariant(self);
        }
        found(self.find_at(subject, at, out))
    }

    // `find_at` is verified: it calls the code through `pages_call` with
    // the token and the `callable` premise `Code`'s type invariant holds.
    fn find_ends(&self, subject: &[u8], at: usize, out: &mut [usize; SLOTS]) -> (usize, usize) {
        if W > SLOTS {
            return (usize::MAX, at);
        }
        self.find_at(subject, at, out)
    }
}

/// The [`Found`] a find program's two words say ([`NativeFind::find_ends`]).
#[inline(always)]
fn found(ends: (usize, usize)) -> (r: Found)
    ensures
        ends.0 == usize::MAX && ends.1 == usize::MAX ==> r == Found::Miss,
        ends.0 == usize::MAX && ends.1 != usize::MAX ==> r == Found::Resume(ends.1),
        ends.0 != usize::MAX ==> r == (Found::Hit { start: ends.1, end: ends.0 }),
{
    let (end, start) = ends;
    if end != usize::MAX {
        Found::Hit { start, end }
    } else if start == usize::MAX {
        Found::Miss
    } else {
        Found::Resume(start)
    }
}

impl<const W: usize> Native for Code<W> {
    fn search(&self, subject: &[u8], at: usize, out: &mut [usize; SLOTS]) -> Option<usize> {
        if W > SLOTS {
            return None;
        }
        self.search_at(subject, at, out)
    }

    fn search_wide(&self, subject: &[u8], at: usize, out: &mut [usize; WIDE]) -> Option<usize> {
        proof {
            use_type_invariant(self);
        }
        self.search_at(subject, at, out)
    }
}

// The code is boxed by cg-pcre2's `NativeCode`, `NativeFindCode` and
// `NativeBtCode`: Verus 0.2026.11.02 refuses `dyn` of a trait from another
// crate in a verified signature (#1201).
impl Mapper for Exec {
    fn map(&self, code: &Encoded) -> Option<NativeCode> {
        if code.prog().width() <= SLOTS {
            Some(NativeCode::new(host_code::<SLOTS>(code)?))
        } else {
            Some(NativeCode::new(host_code::<WIDE>(code)?))
        }
    }

    fn map_find(&self, code: &EncodedFind) -> Option<NativeFindCode> {
        if code.prog().width() <= SLOTS {
            Some(NativeFindCode::new(host_find_code::<SLOTS>(code)?))
        } else {
            Some(NativeFindCode::new(host_find_code::<WIDE>(code)?))
        }
    }

    fn map_bt(&self, code: &BtEncoded, p: &cg_pcre2::vm::Program<u8>) -> Option<NativeBtCode> {
        let _ = p;
        Some(NativeBtCode::new(new_bt_map(
            code,
            cfg!(all(target_arch = "x86_64", feature = "x86-jit")),
        )?))
    }
}

} // verus!

// The ghost fields have no `Debug`.
impl<const W: usize> core::fmt::Debug for Code<W> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Code")
            .field("base", &self.base)
            .field("len", &self.len)
            .finish_non_exhaustive()
    }
}

// `base..base+len` is the mapping `map_encoded` or `map_encoded_find` made
// (`map_checked` or `map_checked_find` in tests), which only this value
// owns (its `Pages` token went into it), and no call into it is running:
// a call borrows the pattern's automaton, which owns this value.
// Rust drops a value once, so the mapping is unmapped once.
impl<const W: usize> Drop for Code<W> {
    fn drop(&mut self) {
        // SAFETY: the mapping only this value owns, unmapped once (above).
        let _ = unsafe { munmap(self.base as *mut c_void, self.len) };
    }
}

/// The backtracking profile's ABI (docs/jit.md section 3.2): the window
/// and its length, the position, the block, the frame region's base, the
/// class map, the frame top (the base) and the region's limit; the status
/// in x0.
type BtEntry = extern "C" fn(
    *const u8,
    usize,
    usize,
    *mut u64,
    *mut u64,
    *const u8,
    *mut u64,
    *const u64,
) -> usize;

// SAFETY: as for `Code`: the mapping is never written after it is made,
// and a call reads only its arguments and writes only the buffers it is
// handed; nothing in it is thread-local.
unsafe impl Send for BtMap {}
// SAFETY: as for Send: shared calls only read the code.
unsafe impl Sync for BtMap {}

verus! {

impl NativeBt for BtMap {
    fn attempt(
        &self,
        window: &[u8],
        at: usize,
        block: &mut Vec<u64>,
        frames: &mut Vec<u64>,
    ) -> usize {
        self.run(window, at, block, frames)
    }
}

} // verus!

// The ghost fields have no `Debug`.
impl core::fmt::Debug for BtMap {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("BtMap")
            .field("base", &self.base)
            .field("len", &self.len)
            .finish_non_exhaustive()
    }
}

// As for `Code`: the mapping `map_checked_bt` made, which only this value
// owns, unmapped once.
impl Drop for BtMap {
    fn drop(&mut self) {
        // SAFETY: the mapping only this value owns, unmapped once (above).
        let _ = unsafe { munmap(self.base as *mut c_void, self.len) };
    }
}

/// Makes `base..base+len`'s new instructions visible to instruction fetch
/// on every core (what `__clear_cache` does on aarch64).
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
fn sync_icache(base: *mut c_void, len: usize) {
    let ctr: u64;
    // SAFETY: CTR_EL0 is readable at EL0 on Linux (the kernel sets SCTLR_EL1.UCT).
    unsafe { core::arch::asm!("mrs {}, ctr_el0", out(reg) ctr, options(nomem, nostack)) };
    let dline = 4usize << ((ctr >> 16) & 0xF);
    let iline = 4usize << (ctr & 0xF);
    let start = base as usize;
    let end = start + len;
    let mut a = start & !(dline - 1);
    while a < end {
        // SAFETY: a cache clean by address in a mapping this process owns.
        unsafe { core::arch::asm!("dc cvau, {}", in(reg) a, options(nostack)) };
        a += dline;
    }
    // SAFETY: a barrier.
    unsafe { core::arch::asm!("dsb ish", options(nostack)) };
    let mut a = start & !(iline - 1);
    while a < end {
        // SAFETY: an instruction cache invalidate by address in a mapping this process owns.
        unsafe { core::arch::asm!("ic ivau, {}", in(reg) a, options(nostack)) };
        a += iline;
    }
    // SAFETY: barriers.
    unsafe { core::arch::asm!("dsb ish", "isb", options(nostack)) };
}

verus! {

/// One code mapping's state (JS5), as a tracked token: its base and
/// length, whether it is executable (else writable), and the bytes it
/// holds. [`pages_new`] mints the only token for a fresh mapping, the
/// code written; nothing writes it after. [`pages_exec`] makes it
/// executable, and [`pages_unmap`] consumes it.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct Pages {
    ghost base: usize,
    ghost len: usize,
    ghost exec: bool,
    ghost bytes: Seq<u8>,
}

impl Pages {
    /// The mapping's first byte.
    pub(crate) closed spec fn base(self) -> usize {
        self.base
    }

    /// The mapping's length.
    pub(crate) closed spec fn len(self) -> usize {
        self.len
    }

    /// The mapping is executable (and not writable).
    pub(crate) closed spec fn exec(self) -> bool {
        self.exec
    }

    /// What the mapping holds.
    pub(crate) closed spec fn bytes(self) -> Seq<u8> {
        self.bytes
    }
}

/// The bytes carry the checker's certificate for slot arrays of `w` slots
/// (JS1, JS2): every run of them, as little-endian words, with slot arrays
/// of at least `w` slots, is memory safe, keeps the ABI and returns within
/// linear steps (`cg_pcre2::linear::native::check`).
pub(crate) open spec fn checked(bytes: Seq<u8>, w: u32) -> bool {
    &&& bytes.len() % 4 == 0
    &&& exists|is: Seq<Insn>, fs: Seq<Facts>| cert(le_words(bytes), is, fs, w)
}

/// Trusted (S-jit-3): a fresh private anonymous mapping holding `code`,
/// writable by this thread (on macOS `MAP_JIT`, this thread's write
/// protection off), with its token; `None` when the host refuses it.
/// Only the host's code gets one: aarch64 code (`x64` false) on aarch64,
/// and (S-jit-3-x64) x86-64 code (`x64` true) on x86-64 Linux with BMI1
/// (`tzcnt`, which the vector scan uses and S-jit-2-x64 takes;
/// `is_x86_feature_detected!` caches what it reads), and there only with
/// the `x86-jit` feature or in tests. So no x86-64 code runs without
/// BMI1, and neither architecture's code is mapped on the other.
#[verifier::external_body]
#[cfg_attr(not(target_arch = "aarch64"), allow(unused_variables))]
fn pages_new(code: &[u8], x64: bool) -> (r: Option<(usize, Tracked<Pages>)>)
    ensures
        r matches Some((b, t)) ==> t@.base() == b && t@.len() == code@.len() && !t@.exec() && t@.bytes() == code@,
{
    #[cfg(target_arch = "aarch64")]
    if x64 {
        return None;
    }
    #[cfg(all(target_arch = "x86_64", target_os = "linux", not(miri), any(test, feature = "x86-jit")))]
    if !x64 || !std::arch::is_x86_feature_detected!("bmi1") {
        return None;
    }
    #[cfg(not(any(target_arch = "aarch64", all(target_arch = "x86_64", target_os = "linux", not(miri), any(test, feature = "x86-jit")))))]
    return None;
    #[cfg(any(target_arch = "aarch64", all(target_arch = "x86_64", target_os = "linux", not(miri), any(test, feature = "x86-jit"))))]
    {
        #[cfg(target_os = "linux")]
        let (prot, flags) = (PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS);
        #[cfg(target_os = "macos")]
        let (prot, flags) = (PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT);
        // SAFETY: a fresh anonymous private mapping; no existing memory is named.
        let base = unsafe { mmap(core::ptr::null_mut(), code.len(), prot, flags, -1, 0) };
        if base as isize == -1 || base.is_null() {
            return None;
        }
        // SAFETY: this thread's view of its MAP_JIT pages becomes writable.
        #[cfg(target_os = "macos")]
        unsafe { pthread_jit_write_protect_np(0) };
        // SAFETY: `code.len()` fresh writable bytes at `base`, apart from `code`.
        unsafe { core::ptr::copy_nonoverlapping(code.as_ptr(), base.cast::<u8>(), code.len()) };
        Some((base as usize, Tracked::assume_new()))
    }
}

/// Trusted (S-jit-3): the writable mapping's bytes, read back. Only the
/// tests' checked mapping reads them.
#[cfg(test)]
#[verifier::external_body]
fn pages_bytes(base: usize, len: usize, Tracked(t): Tracked<&Pages>) -> (r: &[u8])
    requires
        t.base() == base && t.len() == len && !t.exec(),
    ensures
        r@ == t.bytes(),
{
    // SAFETY: the token's `len` bytes at `base`; nothing writes them after `pages_new`.
    unsafe { core::slice::from_raw_parts(base as *const u8, len) }
}

/// Trusted (S-jit-3): makes the mapping executable and never writable
/// again (the instruction cache made coherent first), keeping its bytes;
/// `Err` with the token unchanged when the host refuses. On x86-64
/// (S-jit-3-x64) instruction fetch sees this thread's stores to the pages
/// (SDM Vol. 3A 11.6), and every other thread reaches the code only
/// through the pattern's automaton, after the cell that publishes it: no
/// cache maintenance, as upstream's sljit has none on x86.
#[verifier::external_body]
#[cfg_attr(not(target_arch = "aarch64"), allow(unused_variables))]
fn pages_exec(base: usize, len: usize, Tracked(t): Tracked<Pages>) -> (r: Result<Tracked<Pages>, Tracked<Pages>>)
    requires
        t.base() == base && t.len() == len && !t.exec(),
    ensures
        r matches Ok(n) ==> n@.exec() && n@.base() == base && n@.len() == len && n@.bytes() == t.bytes(),
        r matches Err(n) ==> n@ == t,
{
    #[cfg(target_os = "linux")]
    let ok = {
        #[cfg(target_arch = "aarch64")]
        sync_icache(base as *mut c_void, len);
        // SAFETY: `base..base+len` is a mapping this process made.
        unsafe { mprotect(base as *mut c_void, len, PROT_READ | PROT_EXEC) == 0 }
    };
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    let ok = {
        // SAFETY: this thread's view of its MAP_JIT pages becomes executable.
        unsafe { pthread_jit_write_protect_np(1) };
        // SAFETY: the range just written, in a mapping this process made.
        unsafe { sys_icache_invalidate(base as *mut c_void, len) };
        true
    };
    #[cfg(not(any(target_os = "linux", all(target_arch = "aarch64", target_os = "macos"))))]
    let ok = false;
    if ok { Ok(Tracked::assume_new()) } else { Err(Tracked::assume_new()) }
}

/// Maps x86-64 `code` executable (JS5 for x86-64): the bytes
/// [`pages_new`] writes are the bytes [`pages_exec`] makes executable,
/// unchanged. `None` for no code, or as [`pages_new`] says.
fn map_x64_bytes(code: &[u8]) -> (r: Option<(usize, usize, Tracked<Pages>)>)
    ensures
        r matches Some((b, l, t)) ==> t@.exec() && t@.base() == b && t@.len() == l && t@.bytes() == code@,
{
    let len = code.len();
    if len == 0 {
        return None;
    }
    let (base, t) = pages_new(code, true)?;
    match pages_exec(base, len, t) {
        Ok(x) => Some((base, len, x)),
        Err(w) => {
            pages_unmap(base, len, w);
            None
        },
    }
}

/// `code`'s x86-64 bytes ([`Encoded::x64_bytes`]) as a [`Code`], mapped
/// and executable, or `None` (also for none).
fn new_xcode<const W: usize>(code: &Encoded) -> (r: Option<Code<W>>)
    requires
        W == code.prog_view().width_spec(),
{
    let (base, len, pages) = map_x64_bytes(code.x64_bytes()?)?;
    let prog = code.prog();
    Some(Code {
        base,
        len,
        classes: Box::new(prog.classes),
        x64: true,
        pages,
        prog: Ghost(code.prog_view()),
        heads: Ghost(code.heads_view()),
        lay: Ghost(None),
    })
}

/// [`new_xcode`] for a find program's x86-64 bytes
/// ([`EncodedFind::x64_bytes`], JF1).
fn new_xfind_code<const W: usize>(code: &EncodedFind) -> (r: Option<Code<W>>)
    requires
        W == code.prog_view().width_spec(),
{
    let (base, len, pages) = map_x64_bytes(code.x64_bytes()?)?;
    let prog = code.prog();
    Some(Code {
        base,
        len,
        classes: Box::new(prog.classes),
        x64: true,
        pages,
        prog: Ghost(code.prog_view()),
        heads: Ghost(code.heads_view()),
        lay: Ghost(Some((code.ret_view(), code.tried_view()))),
    })
}

/// The host's code for `code` ([`Mapper::map`]): its x86-64 bytes
/// ([`new_xcode`]) on x86-64 with the `x86-jit` feature, which also has
/// `cg-pcre2` make them, else its aarch64 code ([`new_code`]; none
/// elsewhere, so without the feature x86-64 maps nothing, as before).
fn host_code<const W: usize>(code: &Encoded) -> (r: Option<Code<W>>)
    requires
        W == code.prog_view().width_spec(),
{
    if cfg!(all(target_arch = "x86_64", feature = "x86-jit")) {
        new_xcode(code)
    } else {
        new_code(code)
    }
}

/// [`host_code`] for find code ([`Mapper::map_find`]).
fn host_find_code<const W: usize>(code: &EncodedFind) -> (r: Option<Code<W>>)
    requires
        W == code.prog_view().width_spec(),
{
    if cfg!(all(target_arch = "x86_64", feature = "x86-jit")) {
        new_xfind_code(code)
    } else {
        new_find_code(code)
    }
}

/// Trusted (S-jit-3): unmaps the writable mapping, consuming its token.
/// On macOS it first turns this thread's JIT write protection back on, as
/// `pages_exec` does, so the thread leaves the mapping function as it
/// came on every path.
#[verifier::external_body]
fn pages_unmap(base: usize, len: usize, Tracked(t): Tracked<Pages>)
    requires
        t.base() == base && t.len() == len && !t.exec(),
{
    // SAFETY: this thread's view of its MAP_JIT pages becomes executable again.
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    unsafe { pthread_jit_write_protect_np(1) };
    // SAFETY: the mapping the consumed token names.
    let _ = unsafe { munmap(base as *mut c_void, len) };
}

/// Maps `code` executable (JS5): its bytes, which `Encoded`'s invariant
/// proves certified (JS1, JS2) and answering as its program (JS3), are the
/// bytes `pages_new` writes and `pages_exec` makes executable unchanged.
fn map_encoded(e: &Encoded) -> (r: Option<(usize, usize, Tracked<Pages>)>)
    ensures
        r matches Some((b, l, t)) ==> t@.exec() && t@.base() == b && t@.len() == l && checked(t@.bytes(), e.prog_view().width_spec())
            && program_code(t@.bytes(), e.prog_view(), e.heads_view()),
{
    let code = e.bytes();
    let len = code.len();
    let (base, t) = pages_new(code, false)?;
    match pages_exec(base, len, t) {
        Ok(x) => Some((base, len, x)),
        Err(w) => {
            pages_unmap(base, len, w);
            None
        },
    }
}

/// Maps `code` executable, checked (JS1, JS2, JS5): the bytes checked
/// are the bytes made executable, read back from the writable pages,
/// which nothing writes after `pages_new`. The tests' oracle: it maps
/// code no encoder proved, such as a mutant's.
#[cfg(test)]
fn map_checked(code: &[u8], prog: &Program, heads: &[u32]) -> (r: Option<(usize, usize, Tracked<Pages>)>)
    ensures
        r matches Some((b, l, t)) ==> t@.exec() && t@.base() == b && t@.len() == l && checked(t@.bytes(), prog.width_spec())
            && program_code(t@.bytes(), *prog, heads@),
{
    let len = code.len();
    let (base, t) = pages_new(code, false)?;
    if !check_program(pages_bytes(base, len, Tracked(t.borrow())), prog, heads) {
        pages_unmap(base, len, t);
        return None;
    }
    match pages_exec(base, len, t) {
        Ok(e) => Some((base, len, e)),
        Err(w) => {
            pages_unmap(base, len, w);
            None
        },
    }
}

/// One program's code, mapped read-execute and checked, with its class
/// table: an anchored search's, or an unanchored one's (JF1); aarch64
/// code, or x86-64 code (`x64`, proved rather than checked).
pub(crate) struct Code<const W: usize> {
    base: usize,
    len: usize,
    classes: Box<[u8; 256]>,
    /// The bytes are x86-64 code (`Encoded::x64_bytes`), called by
    /// [`pages_call`] with its x86-64 premise; else aarch64 code. Read
    /// only by the proof (`call` picks the premise by it); the plain build
    /// erases the read.
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    x64: bool,
    // Read only by the proof; the plain build erases the read.
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    pages: Tracked<Pages>,
    /// The program and block starts the code was checked against (JS3).
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    prog: Ghost<Program>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    heads: Ghost<Seq<u32>>,
    /// For a find program, its try's end and try; `None` for an anchored
    /// search's.
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    lay: Ghost<Option<(usize, usize)>>,
}

impl<const W: usize> Code<W> {
    /// The mapping is this value's, executable and checked for its
    /// program's slot arrays (`W` slots): memory safe and terminating
    /// (JS1, JS2), and answering as its program, or as the unanchored
    /// driver over it (JS3). x86-64 code is proved to answer so (JS3 and
    /// JF1 on x86-64: `x64_program_code`, `x64_find_program_code`) with
    /// the program's class table, holding only what JS7 admits and
    /// carrying the same operations' aarch64 certificate.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.pages@.exec()
        &&& self.pages@.base() == self.base
        &&& self.pages@.len() == self.len
        &&& W == self.prog@.width_spec()
        &&& if self.x64 {
            &&& self.classes@ == self.prog@.classes@
            &&& match self.lay@ {
                None => x64_program_code(self.pages@.bytes(), self.prog@, self.heads@),
                Some(_) => x64_find_program_code(self.pages@.bytes(), self.prog@, self.heads@),
            }
        } else {
            &&& checked(self.pages@.bytes(), W as u32)
            &&& match self.lay@ {
                None => program_code(self.pages@.bytes(), self.prog@, self.heads@),
                Some((ret, tried)) => find_program_code(self.pages@.bytes(), self.prog@, self.heads@, ret, tried),
            }
        }
    }

    /// The code run ([`Entry`]) on `subject` from `at` with slot arrays of
    /// `N` slots, at least the code's, by [`pages_call`] with its
    /// architecture's premise: the end it returns and path slot 0 after it.
    fn call<const N: usize>(&self, subject: &[u8], at: usize, out: &mut [usize; N]) -> (usize, usize)
        requires
            W <= N <= WIDE,
            at <= subject@.len(),
    {
        proof {
            use_type_invariant(self);
        }
        let ghost x64 = if self.x64 {
            Some((self.prog@, self.heads@))
        } else {
            None
        };
        pages_call(self.base, Tracked(self.pages.borrow()), subject, at, out, &self.classes, Ghost(x64), Ghost(W as u32))
    }

    /// [`Native::search`]: runs the code ([`Entry`]) on `subject` from
    /// `at` with slot arrays of `N` slots, at least the code's, its end or
    /// `None`.
    fn search_at<const N: usize>(&self, subject: &[u8], at: usize, out: &mut [usize; N]) -> Option<usize>
        requires
            W <= N <= WIDE,
    {
        if at > subject.len() {
            return None;
        }
        let (end, _) = self.call(subject, at, out);
        if end == usize::MAX { None } else { Some(end) }
    }
}

/// Native code for `code`, mapped and executable, or `None` (also for no
/// code).
fn new_code<const W: usize>(code: &Encoded) -> (r: Option<Code<W>>)
    requires
        W == code.prog_view().width_spec(),
{
    if code.bytes().is_empty() {
        return None;
    }
    let (base, len, pages) = map_encoded(code)?;
    let prog = code.prog();
    Some(Code {
        base,
        len,
        classes: Box::new(prog.classes),
        x64: false,
        pages,
        prog: Ghost(code.prog_view()),
        heads: Ghost(code.heads_view()),
        lay: Ghost(None),
    })
}

/// [`new_code`] for code no encoder proved, checked first ([`map_checked`]):
/// the tests' oracle.
#[cfg(test)]
fn new_code_checked<const W: usize>(code: &[u8], prog: &Program, heads: &[u32]) -> (r: Option<Code<W>>)
    requires
        W == prog.width_spec(),
{
    if code.is_empty() {
        return None;
    }
    let (base, len, pages) = map_checked(code, prog, heads)?;
    Some(Code { base, len, classes: Box::new(prog.classes), x64: false, pages, prog: Ghost(*prog), heads: Ghost(heads@), lay: Ghost(None) })
}

/// What [`pages_call`] needs of the executable bytes `code` and the call:
/// aarch64 code (`x64` `None`) certified for `w <= n` slots, or x86-64
/// code proved for the program `x64` names (with its block starts), of
/// width at most `n`, called with its class table `classes`. The x86-64
/// predicates carry JS7 over the bytes and the aarch64 certificate of the
/// same operations (`validate::x64_ops`).
pub(crate) open spec fn callable(code: Seq<u8>, x64: Option<(Program, Seq<u32>)>, w: u32, n: int, classes: Seq<u8>) -> bool {
    match x64 {
        None => checked(code, w) && w <= n,
        Some((p, heads)) => (x64_program_code(code, p, heads) || x64_find_program_code(code, p, heads))
            && p.width_spec() <= n && classes == p.classes@,
    }
}

/// Trusted (S-jit-2, S-jit-3): calls the executable, checked code at
/// `base` with the [`Entry`] ABI: the end it returns, and path slot 0 after
/// it (a find program's start or resume, JF1). Only an executable token
/// whose bytes are certified (proved; in tests, checked) can be shown
/// here.
///
/// Trusted (S-jit-2-x64, S-jit-3-x64) for x86-64 code (`x64` names its
/// program and block starts): the token's bytes are proved to answer as
/// the program or as the unanchored driver over it
/// (`x64_program_code`, `x64_find_program_code`:
/// `op::x64::lemma_x64_native`, `lemma_x64_native_find`), and this call
/// is the plain System V call `op::x64::xentry` is, with `classes` the
/// program's and `N` at least its width. The slot arrays are two
/// allocations apart from each other, the subject, the class table and
/// [`CODE_DATA`] (`out` is borrowed mutably, `path` is this call's), and
/// no live object lies below this function's stack pointer at the call,
/// so the frame's words are apart from all of them (`op::x64::xsep`).
/// The 16-byte loads read inside the subject and `CODE_DATA`: the
/// token's bytes carry the aarch64 certificate of the same operations
/// (`x64_program_code`'s `validate::a64_certified`: JS1, `check::safe`'s
/// `LdrQ` and `LdrQTable`), and the x86-64 lowering reads the same
/// addresses through the register map (`op::x64::lemma_x64_vload_addr`);
/// the certified bound carries over to the x86-64 run
/// (`op::x64::xload::lemma_x64_loads_c`: at every operation the run
/// reaches, each load's address is inside its buffer) given that this
/// call's arguments are the certificate's entry (`check::entry`, slots
/// the width) and the buffers lie in the address space
/// (`op::x64::xload::xspace`), which is what is trusted here
/// (S-jit-3-x64). Every field the pattern reaches in the bytes is
/// one JS7 admits (`templates::xlowered`, also carried). [`pages_new`]
/// mints a token only for the host's code.
#[verifier::external_body]
#[allow(clippy::too_many_arguments)]
fn pages_call<const N: usize>(base: usize, Tracked(t): Tracked<&Pages>, s: &[u8], at: usize, out: &mut [usize; N], classes: &[u8; 256], Ghost(x64): Ghost<Option<(Program, Seq<u32>)>>, Ghost(w): Ghost<u32>) -> (usize, usize)
    requires
        t.base() == base && t.exec() && callable(t.bytes(), x64, w, N as int, classes@),
        at <= s@.len(),
{
    let mut path = [UNSET; N];
    // SAFETY: `base` starts certified (JS1, JS2) or, for x86-64, proved
    // (JS3, JF1 on x86-64; JS7) `Entry` code for the host, whose slots are
    // below the program's width, at most `N`, executable while the token
    // lives; for x86-64 its loads are bounded by the aarch64 certificate
    // `callable`'s premise carries, carried to the x86-64 run by
    // `op::x64::xload::lemma_x64_loads_c` from these arguments.
    let entry: Entry = unsafe { core::mem::transmute::<*mut c_void, Entry>(base as *mut c_void) };
    let end = entry(s.as_ptr(), s.len(), at, out.as_mut_ptr(), path.as_mut_ptr(), classes.as_ptr(), usize::MAX, CODE_DATA.0.as_ptr());
    (end, path[0])
}


/// [`map_encoded`] for a find program (JF1): its bytes, which
/// `EncodedFind`'s invariant proves certified (JS1, JS2) and answering as
/// the unanchored driver over its program (JS3), are the bytes `pages_new`
/// writes and `pages_exec` makes executable unchanged.
fn map_encoded_find(e: &EncodedFind) -> (r: Option<(usize, usize, Tracked<Pages>)>)
    ensures
        r matches Some((b, l, t)) ==> t@.exec() && t@.base() == b && t@.len() == l && checked(t@.bytes(), e.prog_view().width_spec())
            && find_program_code(t@.bytes(), e.prog_view(), e.heads_view(), e.ret_view(), e.tried_view()),
{
    let code = e.bytes();
    let len = code.len();
    let (base, t) = pages_new(code, false)?;
    match pages_exec(base, len, t) {
        Ok(x) => Some((base, len, x)),
        Err(w) => {
            pages_unmap(base, len, w);
            None
        },
    }
}

/// [`map_checked`] for a find program (JF1): the bytes made executable
/// passed `check_find_program`. The tests' oracle, as `map_checked` is.
#[cfg(test)]
fn map_checked_find(code: &[u8], prog: &Program, heads: &[u32], ret: usize, tried: usize) -> (r: Option<(usize, usize, Tracked<Pages>)>)
    ensures
        r matches Some((b, l, t)) ==> t@.exec() && t@.base() == b && t@.len() == l && checked(t@.bytes(), prog.width_spec())
            && find_program_code(t@.bytes(), *prog, heads@, ret, tried),
{
    let len = code.len();
    let (base, t) = pages_new(code, false)?;
    if !check_find_program(pages_bytes(base, len, Tracked(t.borrow())), prog, heads, ret, tried) {
        pages_unmap(base, len, t);
        return None;
    }
    match pages_exec(base, len, t) {
        Ok(e) => Some((base, len, e)),
        Err(w) => {
            pages_unmap(base, len, w);
            None
        },
    }
}

impl<const W: usize> Code<W> {
    /// [`NativeFind::find`]: runs a find program's code ([`Entry`]) on
    /// `subject` from `at` with slot arrays of `N` slots, at least the
    /// code's: the end it returns in x0 and path slot 0 after it, which
    /// say which [`Found`] it is (all ones twice for none).
    fn find_at<const N: usize>(&self, subject: &[u8], at: usize, out: &mut [usize; N]) -> (usize, usize)
        requires
            W <= N <= WIDE,
    {
        if at > subject.len() {
            return (usize::MAX, usize::MAX);
        }
        self.call(subject, at, out)
    }
}

/// Native code for a find program (JF1), mapped and executable, or `None`
/// (also for no code).
fn new_find_code<const W: usize>(code: &EncodedFind) -> (r: Option<Code<W>>)
    requires
        W == code.prog_view().width_spec(),
{
    if code.bytes().is_empty() {
        return None;
    }
    let (base, len, pages) = map_encoded_find(code)?;
    let prog = code.prog();
    Some(Code {
        base,
        len,
        classes: Box::new(prog.classes),
        x64: false,
        pages,
        prog: Ghost(code.prog_view()),
        heads: Ghost(code.heads_view()),
        lay: Ghost(Some((code.ret_view(), code.tried_view()))),
    })
}

/// [`new_find_code`] for code no encoder proved, checked first
/// ([`map_checked_find`]): the tests' oracle.
#[cfg(test)]
fn new_find_code_checked<const W: usize>(code: &[u8], prog: &Program, heads: &[u32], ret: usize, tried: usize) -> (r: Option<Code<W>>)
    requires
        W == prog.width_spec(),
{
    if code.is_empty() {
        return None;
    }
    let (base, len, pages) = map_checked_find(code, prog, heads, ret, tried)?;
    Some(Code {
        base,
        len,
        classes: Box::new(prog.classes),
        x64: false,
        pages,
        prog: Ghost(*prog),
        heads: Ghost(heads@),
        lay: Ghost(Some((ret, tried))),
    })
}

// ---- The backtracking JIT (BT1c, JIT1.md statement 14) ----

/// [`map_checked`] for a VM program's code (the backtracking profile):
/// the bytes made executable passed `check_bt_bytes` (certified, JS1 and
/// JS2 of statement 10, and validated against the templates rebuilt from
/// `prog`, statement 11), with the layout it found, whose class map is a
/// byte's.
/// The tests' oracle: it maps code no emitter proved, such as a mutant's.
#[cfg(test)]
fn map_checked_bt(code: &[u8], prog: &cg_pcre2::vm::Program<u8>, bt: &BtCode) -> (r: Option<
    (usize, usize, Tracked<Pages>, BtLayout),
>)
    ensures
        r matches Some((b, l, t, lay)) ==> t@.exec() && t@.base() == b && t@.len() == l && t@.bytes().len() % 4 == 0
            && bt_program_code(le_words(t@.bytes()), *prog, bt.shape, lay) && lay.cls@.len() == 256,
{
    let len = code.len();
    let (base, t) = pages_new(code, false)?;
    let lay = match check_bt_bytes(pages_bytes(base, len, Tracked(t.borrow())), prog, bt) {
        Some(l) => l,
        None => {
            pages_unmap(base, len, t);
            return None;
        },
    };
    if lay.cls.len() != 256 {
        pages_unmap(base, len, t);
        return None;
    }
    match pages_exec(base, len, t) {
        Ok(e) => Some((base, len, e, lay)),
        Err(w) => {
            pages_unmap(base, len, w);
            None
        },
    }
}

/// What [`pages_call_bt`] needs of the executable bytes `code` for the
/// shape `sh`: aarch64 code (`x64` false), the words of some program's
/// certified encoder code (`bt_program_code`), or (`x64` true) x86-64
/// code, the placement of some program's backtracking operations proved
/// for it (`x64_bt_program_code`: the operations' aarch64 placement
/// certified and the encoder's, JS7 over the lowering).
pub(crate) open spec fn callable_bt(code: Seq<u8>, x64: bool, sh: Shape) -> bool {
    if x64 {
        exists|p: cg_pcre2::vm::Program<u8>, l: BtLayout, c: Ctx| x64_bt_program_code(code, p, sh, l, c)
    } else {
        exists|p: cg_pcre2::vm::Program<u8>, l: BtLayout| bt_program_code(le_words(code), p, sh, l)
    }
}

/// A VM program's code, mapped read-execute and checked, with the class
/// map its block's units are classed by (the layout's, then 256 zero
/// bytes) and the block's and a frame's words: aarch64 code, or (`x64`)
/// x86-64 code (`BtEncoded::x64_bytes`, proved rather than checked).
pub(crate) struct BtMap {
    base: usize,
    len: usize,
    classes: Vec<u8>,
    bw: usize,
    fw: usize,
    /// The bytes are x86-64 code, called by [`pages_call_bt`] with its
    /// x86-64 premise; else aarch64 code.
    x64: bool,
    // Read only by the proof; the plain build erases the reads.
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    pages: Tracked<Pages>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    prog: Ghost<cg_pcre2::vm::Program<u8>>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    shape: Ghost<Shape>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    lay: Ghost<BtLayout>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    ctx: Ghost<Ctx>,
}

impl BtMap {
    /// The mapping is this value's, executable, and its bytes the words
    /// `check_bt_program` accepted for the program with this layout and
    /// shape (JS5), or for x86-64 code the placement proved for them
    /// (`x64_bt_program_code`, with JS7 for the code's context); the class
    /// map is the layout's.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.pages@.exec()
        &&& self.pages@.base() == self.base
        &&& self.pages@.len() == self.len
        &&& if self.x64 {
            x64_bt_program_code(self.pages@.bytes(), self.prog@, self.shape@, self.lay@, self.ctx@)
        } else {
            self.pages@.bytes().len() % 4 == 0 && bt_program_code(
                le_words(self.pages@.bytes()),
                self.prog@,
                self.shape@,
                self.lay@,
            )
        }
        &&& self.classes@.len() == 576
        &&& self.classes@.subrange(0, 256) == self.lay@.cls@
        &&& self.classes@.subrange(256, 320) == bt_vk(self.lay@)
        &&& self.classes@.subrange(320, 576) == self.lay@.fold@
        &&& self.bw == self.shape@.bw
        &&& self.fw == self.shape@.fw
    }

    /// One search (`NativeBt::attempt`): the code run on `window` from `at`
    /// with `block` and the frame region `frames`. Status 0 or 1, from a
    /// block `bt_block0` describes, is the state model's answer for the
    /// starts from `at` to the block's last (`bt_searched`, by JS3':
    /// `lemma_bt_native`), and so is 3 (a unit of the bail class read: the
    /// starts before the block's `B_AT` fail); 2 is a bail, also for a call
    /// whose buffers do not fit the code or whose last start is past the
    /// window. On 0 or 1 every block word outside the store range is as it
    /// was (`bt_kept`, JS1).
    fn run(&self, window: &[u8], at: usize, block: &mut Vec<u64>, frames: &mut Vec<u64>) -> (s: usize)
        ensures
            (s <= 1 || s == 3) && bt_block0(self.lay@, u64s(old(block)@), at as int) && calls_ok(self.lay@, u64s(old(block)@)) ==> bt_searched(
                self.prog@,
                window@,
                at as int,
                u64s(old(block)@),
                s as int,
                u64s(final(block)@),
                self.lay@,
            ),
            s <= 1 ==> bt_kept(self.shape@, u64s(old(block)@), u64s(final(block)@)),
            final(block)@.len() == old(block)@.len(),
    {
        // A slice holds at most `isize::MAX` bytes, so the length check never
        // fires; JS3' takes it (`lemma_bt_native`).
        if at > window.len() || window.len() > isize::MAX as usize || block.len() != self.bw || frames.len() < self.fw {
            return 2;
        }
        if self.bw <= B_HI as usize || block[B_HI as usize] > window.len() as u64 {
            return 2;
        }
        proof {
            use_type_invariant(self);
            if self.x64 {
                assert(x64_bt_program_code(self.pages@.bytes(), self.prog@, self.shape@, self.lay@, self.ctx@));
            }
        }
        let ghost blk0 = u64s(block@);
        let s = pages_call_bt(
            self.base,
            Tracked(self.pages.borrow()),
            Ghost(self.shape@),
            self.x64,
            self.classes.as_slice(),
            self.fw,
            window,
            at,
            block,
            frames,
        );
        proof {
            if self.x64 {
                self.lemma_run_x64(window@, at as int, blk0, s as int, u64s(block@));
            } else {
                self.lemma_run_a64(window@, at as int, blk0, s as int, u64s(block@));
            }
        }
        s
    }

    /// [`BtMap::run`]'s answer for aarch64 code: JS3' and JS1 over the
    /// words' run (`lemma_bt_native`, `lemma_bt_kept`).
    proof fn lemma_run_a64(&self, w: Seq<u8>, at: int, blk0: Seq<int>, s: int, blk: Seq<int>)
        requires
            self.inv(),
            !self.x64,
            0 <= s,
            0 <= at <= w.len(),
            w.len() <= isize::MAX,
            self.bw > B_HI,
            blk0.len() == self.bw,
            blk0[B_HI as int] <= w.len(),
            (s <= 1 || s == 3) ==> bt_ran(le_words(self.pages@.bytes()), self.shape@, self.classes@, w, at, blk0, s, blk),
        ensures
            (s <= 1 || s == 3) && bt_block0(self.lay@, blk0, at) && calls_ok(self.lay@, blk0) ==> bt_searched(
                self.prog@,
                w,
                at,
                blk0,
                s,
                blk,
                self.lay@,
            ),
            s <= 1 ==> bt_kept(self.shape@, blk0, blk),
    {
        if s <= 1 {
            lemma_bt_kept(le_words(self.pages@.bytes()), self.prog@, self.shape@, self.lay@, self.classes@, w, at, blk0, s, blk);
        }
        if (s <= 1 || s == 3) && bt_block0(self.lay@, blk0, at) && calls_ok(self.lay@, blk0) {
            lemma_bt_native(le_words(self.pages@.bytes()), self.prog@, self.shape@, self.lay@, self.classes@, w, at, blk0, s, blk);
        }
    }

    /// [`BtMap::run`]'s answer for x86-64 code: JS3' and JS1 over the
    /// x86-64 bytes' run (`op::x64::xbtn::lemma_bt_native_x64`,
    /// `lemma_bt_kept_x64`; every access that run makes at the
    /// certificate's bound, `op::x64::xbtn::lemma_x64_bt_native`).
    proof fn lemma_run_x64(&self, w: Seq<u8>, at: int, blk0: Seq<int>, s: int, blk: Seq<int>)
        requires
            self.inv(),
            self.x64,
            0 <= s,
            0 <= at <= w.len(),
            w.len() <= isize::MAX,
            self.bw > B_HI,
            blk0.len() == self.bw,
            blk0[B_HI as int] <= w.len(),
            (s <= 1 || s == 3) ==> xbt_ran(self.pages@.bytes(), self.shape@, self.classes@, w, at, blk0, s, blk),
        ensures
            (s <= 1 || s == 3) && bt_block0(self.lay@, blk0, at) && calls_ok(self.lay@, blk0) ==> bt_searched(
                self.prog@,
                w,
                at,
                blk0,
                s,
                blk,
                self.lay@,
            ),
            s <= 1 ==> bt_kept(self.shape@, blk0, blk),
    {
        let code = self.pages@.bytes();
        let c = self.ctx@;
        if s <= 1 {
            lemma_bt_kept_x64(code, self.prog@, self.shape@, self.lay@, c, self.classes@, w, at, blk0, s, blk);
        }
        if (s <= 1 || s == 3) && bt_block0(self.lay@, blk0, at) && calls_ok(self.lay@, blk0) {
            lemma_bt_native_x64(code, self.prog@, self.shape@, self.lay@, c, self.classes@, w, at, blk0, s, blk);
        }
    }
}

/// Trusted (S-jit-2, S-jit-3, S-jit-5): calls the executable, checked
/// code at `base` with the backtracking ABI ([`BtEntry`]): the window, the
/// block, the frame region `frames` (its whole frames of `fw` words, empty
/// at the call) and the class map `cls`, separate buffers the caller
/// allocated. A return from the code (status 0, 1 or 3) is S-jit-2's
/// model of the words' run (`bt_ran`); 2 may be this function's. A frame
/// region whose place `btcheck::premise` does not admit (its base below
/// 64 KiB, or its limit within 64 KiB of the address space's end, or its
/// base not 8-aligned, which a `Vec<u64>`'s never is) is a bail, with no
/// call.
///
/// Trusted (S-jit-2-x64, S-jit-3-x64) for x86-64 code (`x64`; the token's
/// bytes proved for some program, [`callable_bt`]): this call is the plain
/// System V call of `BtEntry` that `op::x64::xbtn::xbt_run_from`'s entry
/// is (`op::x64::xbtm::xentry_b`: the arguments in rdi, rsi, rdx, rcx, r8,
/// r9 and the two stack words, the entry's frame top the region's base;
/// the block, the frame region and the nine words below this function's
/// stack pointer pairwise apart, which separate allocations and no live
/// object below the stack pointer give), and a return from the code
/// (status 0, 1 or 3) is S-jit-2-x64's model of the bytes' run, each load
/// reading the bytes at its address (`xbt_ran`). Every access that run
/// makes lands at the aarch64 certificate's bound of the same operations
/// (`op::x64::xbtn::lemma_x64_bt_native`'s `xat_ok`: the subject's units
/// inside the window, the class map's entries and the vector skip's
/// constants inside its first 320 bytes, the fold loads of a caseless
/// backreference (BT-ref-i) at 320..576, block words below the block's words and
/// stores in the store range, frame words inside the region), given that
/// the window, the class map, the block and the region lie in the address
/// space. [`pages_new`] mints a token only for the host's code.
#[verifier::external_body]
#[allow(clippy::too_many_arguments)]
fn pages_call_bt(
    base: usize,
    Tracked(t): Tracked<&Pages>,
    Ghost(sh): Ghost<Shape>,
    x64: bool,
    cls: &[u8],
    fw: usize,
    w: &[u8],
    at: usize,
    block: &mut Vec<u64>,
    frames: &mut Vec<u64>,
) -> (s: usize)
    requires
        t.base() == base && t.exec(),
        callable_bt(t.bytes(), x64, sh),
        at <= w@.len(),
        old(block)@.len() == sh.bw,
        fw == sh.fw,
        old(frames)@.len() >= fw,
        cls@.len() == 576,
    ensures
        final(block)@.len() == old(block)@.len(),
        (s <= 1 || s == 3) && !x64 ==> bt_ran(le_words(t.bytes()), sh, cls@, w@, at as int, u64s(old(block)@), s as int, u64s(final(block)@)),
        (s <= 1 || s == 3) && x64 ==> xbt_ran(t.bytes(), sh, cls@, w@, at as int, u64s(old(block)@), s as int, u64s(final(block)@)),
{
    let _ = x64;
    let whole = frames.len() / fw * fw;
    let lo = frames.as_mut_ptr();
    // SAFETY: `whole <= frames.len()`, so the limit is inside or one past
    // the region's allocation.
    let hi = unsafe { lo.add(whole) };
    if (lo as usize) < 0x1_0000 || (hi as usize) > usize::MAX - 0x1_0000 || !(lo as usize).is_multiple_of(8) {
        return 2;
    }
    // SAFETY: `base` starts checked (JS1, JS2 of the backtracking profile)
    // `BtEntry` code, executable while the token lives.
    let entry: BtEntry = unsafe { core::mem::transmute::<*mut c_void, BtEntry>(base as *mut c_void) };
    entry(w.as_ptr(), w.len(), at, block.as_mut_ptr(), lo, cls.as_ptr(), lo, hi.cast_const())
}

/// A VM program's code, mapped and executable, with its class map, or
/// `None` (also for no code): its bytes, which `BtEncoded`'s invariant
/// proves certified (JS1, JS2) and the encoder's code for the program
/// (`bt_program_code`, JS3'), are the bytes `pages_new` writes and
/// `pages_exec` makes executable unchanged (JS5). With `x64`, its x86-64
/// bytes (`BtEncoded::x64_bytes`, proved `x64_bt_program_code`) instead,
/// mapped the same way; `None` when it has none.
fn new_bt_map(e: &BtEncoded, x64: bool) -> (r: Option<BtMap>) {
    let code: &[u8] = if x64 {
        e.x64_bytes()?
    } else {
        e.bytes()
    };
    proof {
        if x64 {
            assert(x64_bt_program_code(code@, e.prog_view(), e.shape_view(), e.lay_view(), e.ctx_view()));
        } else {
            assert(code@ == e.bytes_view());
        }
    }
    let len = code.len();
    if len == 0 {
        return None;
    }
    let (base, t) = pages_new(code, x64)?;
    let pages = match pages_exec(base, len, t) {
        Ok(x) => x,
        Err(w) => {
            pages_unmap(base, len, w);
            return None;
        },
    };
    let cls = e.classes();
    let vk = e.vk_bytes();
    let fold = e.fold_bytes();
    let mut classes: Vec<u8> = Vec::with_capacity(576);
    let mut u = 0;
    while u < 576
        invariant
            cls@.len() == 256,
            u <= 576,
            classes@.len() == u,
            forall|q: int| 0 <= q < u && q < 256 ==> #[trigger] classes@[q] == cls@[q],
            vk@.len() == 64,
            forall|q: int| 256 <= q < u && q < 320 ==> #[trigger] classes@[q] == vk@[q - 256],
            fold@.len() == 256,
            forall|q: int| 320 <= q < u ==> #[trigger] classes@[q] == fold@[q - 320],
        decreases 576 - u,
    {
        classes.push(if u < 256 {
            cls[u]
        } else if u < 320 {
            vk[u - 256]
        } else {
            fold[u - 320]
        });
        u += 1;
    }
    let shape = e.shape();
    e.lemma_code();
    proof {
        assert(classes@.subrange(0, 256) =~= e.lay_view().cls@);
        assert(classes@.subrange(256, 320) =~= vk@);
        assert(classes@.subrange(320, 576) =~= fold@);
        if x64 {
            assert(x64_bt_program_code(pages@.bytes(), e.prog_view(), shape, e.lay_view(), e.ctx_view()));
        }
    }
    Some(BtMap {
        base,
        len,
        classes,
        bw: shape.bw as usize,
        fw: shape.fw as usize,
        x64,
        pages,
        prog: Ghost(e.prog_view()),
        shape: Ghost(shape),
        lay: Ghost(e.lay_view()),
        ctx: Ghost(e.ctx_view()),
    })
}

/// [`new_bt_map`] for code no emitter proved, checked first
/// ([`map_checked_bt`]): the tests' oracle, which maps a mutant's code.
#[cfg(test)]
fn new_bt_map_checked(code: &BtCode, prog: &cg_pcre2::vm::Program<u8>) -> (r: Option<BtMap>) {
    let n = code.words.len();
    if n == 0 || n > 0x4_0000 {
        return None;
    }
    let mut bytes: Vec<u8> = Vec::with_capacity(4 * n);
    let mut i = 0;
    while i < n
        invariant
            n == code.words@.len(),
            n <= 0x4_0000,
            i <= n,
            bytes@.len() == 4 * i,
        decreases n - i,
    {
        let w = code.words[i];
        bytes.push((w & 0xFF) as u8);
        bytes.push(((w >> 8) & 0xFF) as u8);
        bytes.push(((w >> 16) & 0xFF) as u8);
        bytes.push(((w >> 24) & 0xFF) as u8);
        i += 1;
    }
    let (base, len, pages, lay) = map_checked_bt(&bytes, prog, code)?;
    let vk = bt_vk_bytes(&lay);
    if lay.fold.len() != 256 {
        return None;
    }
    let fold = &lay.fold;
    let mut classes: Vec<u8> = Vec::with_capacity(576);
    let mut u = 0;
    while u < 576
        invariant
            lay.cls@.len() == 256,
            u <= 576,
            classes@.len() == u,
            forall|q: int| 0 <= q < u && q < 256 ==> #[trigger] classes@[q] == lay.cls@[q],
            vk@.len() == 64,
            forall|q: int| 256 <= q < u && q < 320 ==> #[trigger] classes@[q] == vk@[q - 256],
            fold@.len() == 256,
            forall|q: int| 320 <= q < u ==> #[trigger] classes@[q] == fold@[q - 320],
        decreases 576 - u,
    {
        classes.push(if u < 256 {
            lay.cls[u]
        } else if u < 320 {
            vk[u - 256]
        } else {
            fold[u - 320]
        });
        u += 1;
    }
    proof {
        assert(classes@.subrange(0, 256) =~= lay.cls@);
        assert(classes@.subrange(256, 320) =~= vk@);
        assert(classes@.subrange(320, 576) =~= fold@);
    }
    Some(BtMap {
        base,
        len,
        classes,
        bw: code.shape.bw as usize,
        fw: code.shape.fw as usize,
        x64: false,
        pages,
        prog: Ghost(*prog),
        shape: Ghost(code.shape),
        lay: Ghost(lay),
        ctx: Ghost(Ctx { classes: 0, sites: 0 }),
    })
}

} // verus!

/// A Latin-1 `<ctype.h>` beside the C locale's: 0xc0 to 0xff letters
/// (but 0xd7 and 0xf7), lower from 0xdf, and `-` a letter too. The
/// tests build a pattern's own tables from it (`maketables::build`).
#[cfg(test)]
pub(crate) struct Latin1;

#[cfg(test)]
impl cg_pcre2::maketables::Ctype for Latin1 {
    fn is_alnum(&self, c: u8) -> bool {
        self.is_alpha(c) || c.is_ascii_digit()
    }
    fn is_alpha(&self, c: u8) -> bool {
        c.is_ascii_alphabetic() || c == b'-' || (c >= 0xc0 && c != 0xd7 && c != 0xf7)
    }
    fn is_cntrl(&self, c: u8) -> bool {
        c.is_ascii_control()
    }
    fn is_digit(&self, c: u8) -> bool {
        c.is_ascii_digit()
    }
    fn is_graph(&self, c: u8) -> bool {
        c.is_ascii_graphic() || c >= 0xa1
    }
    fn is_lower(&self, c: u8) -> bool {
        c.is_ascii_lowercase() || (c >= 0xdf && c != 0xf7)
    }
    fn is_print(&self, c: u8) -> bool {
        self.is_graph(c) || c == b' '
    }
    fn is_punct(&self, c: u8) -> bool {
        self.is_graph(c) && !self.is_alnum(c)
    }
    fn is_space(&self, c: u8) -> bool {
        c.is_ascii_whitespace() || c == 0x0b
    }
    fn is_upper(&self, c: u8) -> bool {
        c.is_ascii_uppercase() || (0xc0..0xdf).contains(&c) && c != 0xd7
    }
    fn is_xdigit(&self, c: u8) -> bool {
        c.is_ascii_hexdigit()
    }
    fn to_lower(&self, c: u8) -> i32 {
        if self.is_upper(c) && c >= 0xc0 {
            i32::from(c) + 0x20
        } else {
            i32::from(c.to_ascii_lowercase())
        }
    }
    fn to_upper(&self, c: u8) -> i32 {
        if self.is_lower(c) && c >= 0xe0 {
            i32::from(c) - 0x20
        } else {
            i32::from(c.to_ascii_uppercase())
        }
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
mod tests {
    // Generated lengths and indexes are small.
    #![allow(clippy::cast_possible_truncation)]

    use cg_pcre2::Regex;
    use cg_pcre2::options::{CASELESS, CompileOptions, MULTILINE};

    use super::{EXEC, NativeCode, NativeFindCode};

    /// Patterns with one-pass tables over every operation: runs, records
    /// with and without looks, `match_wins`, every look, and saves.
    const PATTERNS: [(&[u8], u32); 27] = [
        (
            br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
            MULTILINE,
        ),
        (br"\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}", 0),
        (br"(\s+|[{}()\[\];,=>.$-])", 0),
        (br"\[([^\]]+)\]\(([^)]+)\)", 0),
        (br"^## (.*)$", MULTILINE),
        (
            br"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$",
            0,
        ),
        (
            br"^([0-9a-f]{8})-([0-9a-f]{4})-([0-9a-f]{4})-([0-9a-f]{4})-([0-9a-f]{12})$",
            CASELESS,
        ),
        (br"\b(\w+)\B(x)", 0),
        (br"(a+)(b*)", 0),
        (br"(a|b)*?c", 0),
        (br"(ab)?(c)", 0),
        (br"(?m)(^a|b$)", 0),
        (br"(x)\z", 0),
        (br"(a)$", 0),
        (br"\A(a+)", 0),
        (br"(\d+)-(\d+)", 0),
        (br"([^,]*),([^,]*)", 0),
        (br"(foo|bar)baz", 0),
        (br"(a*)(?:b|$)", MULTILINE),
        (br"(\w+)\b", 0),
        (br"(.)(.)(.)(.)(.)(.)(.)(.)", 0),
        (br"(?i)(get|post) (/\S*)", 0),
        (br"(a)(?:\B|c)", 0),
        (b"(\x00)(a|b)\x00", 0),
        (br"^([a-zA-Z0-9._%+-]+)@([a-zA-Z0-9.-]+\.[a-zA-Z]{2,})$", 0),
        (br"(a+)(?:\b|-)", 0),
        (br"(a)(?:$|\n)", MULTILINE),
    ];

    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    /// S-jit-1, checked: the native code answers as the table and the
    /// program at every start of random subjects over the pattern's own
    /// units and a few others.
    #[test]
    fn native_code_answers_as_the_table() {
        let mut seed = 0x2545_F491_4F6C_DD1D;
        let mut native = 0;
        for (p, o) in PATTERNS {
            let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
            let mut units: Vec<u8> = p.to_vec();
            units.extend_from_slice(b" \n_-aAxz09\"[]{}()/:?#.\0");
            let mut any = false;
            for _ in 0..400 {
                let n = (next(&mut seed) as usize) % 40;
                let s: Vec<u8> = (0..n)
                    .map(|_| units[(next(&mut seed) as usize) % units.len()])
                    .collect();
                match cg_pcre2::linear::native::check_native(&re, &EXEC, &s) {
                    Ok(Some(_)) => any = true,
                    Ok(None) => break,
                    Err(e) => panic!("{}: {e}", String::from_utf8_lossy(p)),
                }
            }
            native += usize::from(any);
        }
        assert!(native >= 19, "patterns with native code: {native}");
    }

    /// JF1: how PHP's and GNU grep's call sequences end on the find code
    /// (a count, not a test): hits, misses and resumes per row, each call
    /// from the previous match's end. `BENCH_SRC` is the file tokenize
    /// splits and grep reads.
    #[test]
    #[ignore = "a count: run with --release --ignored --nocapture"]
    #[allow(clippy::type_complexity)]
    fn native_find_outcomes() {
        use cg_pcre2::linear::native::{Found, SLOTS, native_find_once};
        let src = std::fs::read(std::env::var("BENCH_SRC").unwrap()).unwrap();
        let tpl = b"<li class=\"{{ cls }}\">{{name}} - {{ price }} ({{qty}})</li>\n<p>Hello {{ user }}, you have {{ count }} items.</p>\n".repeat(40);
        let log: Vec<u8> = (0..5000)
            .flat_map(|i| format!("10.0.{}.{} - - [27/Oct/2026:10:{:02}:{:02} +0000] \"GET /api/v1/items/{i} HTTP/1.1\" {} {} \"-\" \"Mozilla/5.0\"\n", i % 256, i % 200, i % 60, i % 60, [200, 404, 500, 301][i % 4], i * 13 % 9000).into_bytes())
            .collect();
        let rows: [(&str, &[u8], u32, Vec<&[u8]>); 4] = [
            ("template", br"\{\{\s*(\w+)\s*\}\}", 0, vec![&tpl[..]]),
            ("tokenize", br"(\s+|[{}()\[\];,=>.$-])", 0, vec![&src[..]]),
            (
                "logparse",
                br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
                MULTILINE,
                vec![&log[..]],
            ),
            (
                "grep",
                br"EXPORT_SYMBOL(_GPL)?\(",
                0,
                src.split(|&b| b == b'\n').collect(),
            ),
        ];
        for (name, p, o, subjects) in rows {
            let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
            let (mut hit, mut miss, mut resume) = (0usize, 0usize, 0usize);
            for s in subjects {
                let mut at = 0;
                while at <= s.len() {
                    let mut out = [usize::MAX; SLOTS];
                    match native_find_once(&re, &EXEC, s, at, &mut out).expect("find code") {
                        Found::Hit { start, end } => {
                            hit += 1;
                            at = if end == start { end + 1 } else { end };
                        }
                        Found::Miss => {
                            miss += 1;
                            break;
                        }
                        Found::Resume(q) => {
                            resume += 1;
                            at = q;
                        }
                    }
                }
            }
            eprintln!("{name}: hit {hit} miss {miss} resume {resume}");
        }
    }

    /// JF1: the unanchored search's native code finds the leftmost match by
    /// tries (the table's anchored search at each position in turn) at every
    /// start of random subjects made of each pattern's units, or no match,
    /// or a resume before which no position matches; and patterns whose
    /// matches all start at the start offset get none.
    #[test]
    fn native_find_answers_as_the_tries() {
        let mut seed = 0x2545_F491_4F6C_DD1D;
        let (mut found, mut searches, mut resumed) = (0, 0, 0);
        for (p, o) in PATTERNS {
            let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
            let mut units: Vec<u8> = p.to_vec();
            units.extend_from_slice(b" \n_-aAxz09\"[]{}()/:?#.\0");
            let mut any = false;
            for _ in 0..400 {
                let n = (next(&mut seed) as usize) % 60;
                let s: Vec<u8> = (0..n)
                    .map(|_| units[(next(&mut seed) as usize) % units.len()])
                    .collect();
                match cg_pcre2::linear::native::check_native_find(&re, &EXEC, &s) {
                    Ok(Some((k, r))) => {
                        any = true;
                        searches += k;
                        resumed += r;
                    }
                    Ok(None) => break,
                    Err(e) => panic!("{}: {e}", String::from_utf8_lossy(p)),
                }
            }
            if any && p.starts_with(b"^") && o & MULTILINE == 0 {
                panic!(
                    "{}: find code for a start-anchored pattern",
                    String::from_utf8_lossy(p)
                );
            }
            found += usize::from(any);
        }
        eprintln!("{found} patterns with find code, {searches} searches, {resumed} resumed");
        assert!(
            found >= 15 && resumed > 0,
            "patterns {found}, resumed {resumed}"
        );
    }

    /// Each find code's `find_ends` (the fast route's call) answers no
    /// match for a start past the subject without running the code, as
    /// `Code::find_at` does, and answers as `find` otherwise.
    #[test]
    fn find_ends_answers_no_match_past_the_subject() {
        use cg_pcre2::linear::native::{Found, SLOTS};
        use cg_pcre2::options::UNSET;
        use core::sync::atomic::{AtomicUsize, Ordering};
        static CHECKED: AtomicUsize = AtomicUsize::new(0);
        struct EndsProbe;
        impl cg_pcre2::linear::native::Mapper for EndsProbe {
            fn map(&self, code: &cg_pcre2::linear::native::Encoded) -> Option<NativeCode> {
                super::Mapper::map(&EXEC, code)
            }

            fn map_find(
                &self,
                code: &cg_pcre2::linear::native::EncodedFind,
            ) -> Option<NativeFindCode> {
                let code = super::Mapper::map_find(&EXEC, code)?;
                let n = code.get();
                let s = b"ab xyz";
                let starts = [
                    (&s[..], 0),
                    (&s[..], 3),
                    (&s[..], s.len() + 1),
                    (&s[..0], 1),
                    (&s[..], usize::MAX),
                ];
                for (subject, at) in starts {
                    let mut out = [UNSET; SLOTS];
                    let ends = n.find_ends(subject, at, &mut out);
                    let mut out2 = [UNSET; SLOTS];
                    let want = match n.find(subject, at, &mut out2) {
                        Found::Miss => (usize::MAX, usize::MAX),
                        Found::Resume(first) => (usize::MAX, first),
                        Found::Hit { start, end } => (end, start),
                    };
                    assert_eq!((ends, out), (want, out2), "find_ends against find at {at}");
                    // Past the subject: no match, or, from a wider
                    // program's code, the search declined at `at`.
                    if at > subject.len() {
                        assert!(
                            ends == (usize::MAX, usize::MAX) || ends == (usize::MAX, at),
                            "start {at} past {}: got = {ends:?}, wanted = no match",
                            subject.len()
                        );
                    }
                }
                CHECKED.fetch_add(1, Ordering::Relaxed);
                Some(code)
            }
        }
        for (p, o) in PATTERNS {
            let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
            let mut probe = [UNSET; SLOTS];
            let _ = cg_pcre2::linear::native::native_find_once(&re, &EndsProbe, b"", 0, &mut probe);
        }
        let checked = CHECKED.load(Ordering::Relaxed);
        assert!(
            checked >= 15,
            "find codes checked: got = {checked}, wanted >= 15"
        );
    }

    /// The code with every `cmp x2, x1` gone, so its unit loads are
    /// unbounded: what a broken encoder might emit.
    fn unbounded(code: &[u8]) -> Vec<u8> {
        let mut bad = code.to_vec();
        for w in bad.as_chunks_mut::<4>().0 {
            if *w == 0xEB01_005Fu32.to_le_bytes() {
                *w = 0xAA02_03E6u32.to_le_bytes();
            }
        }
        assert_ne!(bad, code);
        bad
    }

    /// Maps [`unbounded`] anchored code. `Linear::jit` asks for the find
    /// code only once the anchored code is mapped, so it never asks this.
    struct Corrupt;

    impl cg_pcre2::linear::native::Mapper for Corrupt {
        fn map(&self, code: &cg_pcre2::linear::native::Encoded) -> Option<NativeCode> {
            let bad = unbounded(code.bytes());
            if code.prog().width() <= super::SLOTS {
                Some(NativeCode::new(
                    super::new_code_checked::<{ super::SLOTS }>(&bad, code.prog(), code.heads())?,
                ))
            } else {
                Some(NativeCode::new(super::new_code_checked::<{ super::WIDE }>(
                    &bad,
                    code.prog(),
                    code.heads(),
                )?))
            }
        }

        fn map_find(&self, _: &cg_pcre2::linear::native::EncodedFind) -> Option<NativeFindCode> {
            unreachable!("find code asked for after the anchored code was refused")
        }
    }

    /// Maps the anchored code as it is and [`unbounded`] find code.
    struct CorruptFind;

    impl cg_pcre2::linear::native::Mapper for CorruptFind {
        fn map(&self, code: &cg_pcre2::linear::native::Encoded) -> Option<NativeCode> {
            super::Mapper::map(&EXEC, code)
        }

        fn map_find(&self, code: &cg_pcre2::linear::native::EncodedFind) -> Option<NativeFindCode> {
            let bad = unbounded(code.bytes());
            let (p, h, r, t) = (code.prog(), code.heads(), code.ret(), code.tried());
            if p.width() <= super::SLOTS {
                Some(NativeFindCode::new(super::new_find_code_checked::<
                    { super::SLOTS },
                >(&bad, p, h, r, t)?))
            } else {
                Some(NativeFindCode::new(super::new_find_code_checked::<
                    { super::WIDE },
                >(&bad, p, h, r, t)?))
            }
        }
    }

    /// JS1 where a search makes the code, and JS8: code the checker
    /// refuses is never mapped, and the pattern answers as it does with no
    /// JIT compiled.
    #[test]
    fn refused_code_falls_back() {
        // The capture path's code, which CAP's match-only searches skip.
        cg_pcre2::linear::cap_off_for_tests();
        let mut seed = 0x9E37_79B9_7F4A_7C15;
        // Anchored calls run the one-pass table, so they make its code.
        let opts_of = |k: usize| {
            cg_pcre2::options::MatchOptions::with_options(if k.is_multiple_of(2) {
                0
            } else {
                cg_pcre2::options::ANCHORED
            })
        };
        let mut refused = 0;
        for (p, opts) in PATTERNS {
            let co = CompileOptions::with_options(opts);
            let re = Regex::new_tiered_up(p, &co).unwrap();
            let plain = Regex::new_tiered_up(p, &co).unwrap();
            assert!(re.jit_compile(&Corrupt));
            let mut units: Vec<u8> = p.to_vec();
            units.extend_from_slice(b" \n_-aAxz09\"[]{}()/:?#.\0");
            let (mut st, mut st2) = (
                cg_pcre2::MatchState::default(),
                cg_pcre2::MatchState::default(),
            );
            for k in 0..200 {
                let o = opts_of(k);
                let n = (next(&mut seed) as usize) % 40;
                let s: Vec<u8> = (0..n)
                    .map(|_| units[(next(&mut seed) as usize) % units.len()])
                    .collect();
                let mut a = [cg_pcre2::options::UNSET; 32];
                let mut b = [cg_pcre2::options::UNSET; 32];
                let ra = re.match_at(&s, 0, &o, &mut st, &mut a).map(|m| m.status);
                let rb = plain
                    .match_at(&s, 0, &o, &mut st2, &mut b)
                    .map(|m| m.status);
                assert_eq!(
                    (ra, a),
                    (rb, b),
                    "{} on {:?}",
                    String::from_utf8_lossy(p),
                    String::from_utf8_lossy(&s)
                );
            }
            let made = cg_pcre2::linear::native::onepass_native(&re);
            assert_ne!(
                made,
                Some(true),
                "{}: corrupted code mapped",
                String::from_utf8_lossy(p)
            );
            refused += usize::from(made == Some(false));
        }
        assert!(refused >= 19, "patterns whose code was refused: {refused}");
    }

    /// JS1 where a search makes the code, and JS8, for the find code
    /// (JF1): find code the checker refuses is never mapped, the anchored
    /// code still is, the entry stays closed to unanchored calls
    /// (`Linear::native_entry` 2), and the pattern answers as it does with
    /// no JIT compiled.
    #[test]
    fn refused_find_code_falls_back() {
        // The capture path's code, which CAP's match-only searches skip.
        cg_pcre2::linear::cap_off_for_tests();
        let mut seed = 0x6A09_E667_F3BC_C908;
        let o = cg_pcre2::options::MatchOptions::default();
        let anchored = cg_pcre2::options::MatchOptions::with_options(cg_pcre2::options::ANCHORED);
        let mut covered = 0;
        for (p, opts) in PATTERNS {
            let co = CompileOptions::with_options(opts);
            let good = Regex::new_tiered_up(p, &co).unwrap();
            let mut probe = [cg_pcre2::options::UNSET; cg_pcre2::linear::native::SLOTS];
            if cg_pcre2::linear::native::native_find_once(&good, &EXEC, b"", 0, &mut probe)
                .is_none()
            {
                continue;
            }
            let re = Regex::new_tiered_up(p, &co).unwrap();
            let plain = Regex::new_tiered_up(p, &co).unwrap();
            let what = String::from_utf8_lossy(p);
            assert!(re.jit_compile(&CorruptFind));
            // Making the table's code opens the entry (`native::native_of`),
            // whatever the gate makes of the asks.
            assert!(
                cg_pcre2::linear::native::native_find_once(&re, &CorruptFind, b"", 0, &mut probe)
                    .is_none(),
                "{what}: refused find code mapped"
            );
            assert!(!re.native_may(&o), "{what}: entry open to unanchored calls");
            assert!(
                re.native_may(&anchored),
                "{what}: entry closed to anchored calls"
            );
            covered += 1;
            let mut units: Vec<u8> = p.to_vec();
            units.extend_from_slice(b" \n_-aAxz09\"[]{}()/:?#.\0");
            let (mut st, mut st2) = (
                cg_pcre2::MatchState::default(),
                cg_pcre2::MatchState::default(),
            );
            for _ in 0..100 {
                let n = (next(&mut seed) as usize) % 40;
                let s: Vec<u8> = (0..n)
                    .map(|_| units[(next(&mut seed) as usize) % units.len()])
                    .collect();
                let at = (next(&mut seed) as usize) % (n + 1);
                let mut a = [cg_pcre2::options::UNSET; 32];
                let mut b = [cg_pcre2::options::UNSET; 32];
                let ra = re.match_at(&s, at, &o, &mut st, &mut a).map(|m| m.status);
                let rb = plain
                    .match_at(&s, at, &o, &mut st2, &mut b)
                    .map(|m| m.status);
                assert_eq!(
                    (ra, a),
                    (rb, b),
                    "{what} on {:?} at {at}",
                    String::from_utf8_lossy(&s)
                );
            }
        }
        assert!(
            covered >= 15,
            "patterns with find code: got = {covered}, wanted >= 15"
        );
    }

    /// The unanchored search's entry (JF1) answers each call to that call's
    /// own limits, the automaton's part of the cost having been computed
    /// when it was built: one compiled pattern takes calls whose match and
    /// heap limits change from call to call, on short subjects and on one
    /// longer than the free work of any automaton. Where the entry answers,
    /// it answers as the pattern with no JIT compiled, which never takes
    /// the entry; under the default limits it answers a subject as it did
    /// before any call under other limits, and it declines the calls whose
    /// limits the interpreter trips.
    #[test]
    fn native_find_answers_to_each_calls_limits() {
        use cg_pcre2::MatchState;
        use cg_pcre2::defaults::{HEAP_LIMIT, MATCH_LIMIT};
        use cg_pcre2::options::{MatchOptions, UNSET};
        // (match limit, heap limit in KiB), each after the defaults; the long
        // subject takes the first two.
        let settings: [(u32, u32); 5] = [
            (1, HEAP_LIMIT),
            (MATCH_LIMIT, 0),
            (MATCH_LIMIT, 1),
            (2, HEAP_LIMIT),
            (MATCH_LIMIT, HEAP_LIMIT),
        ];
        let mut seed = 0x3C6E_F372_FE94_F82B;
        let (mut covered, mut took, mut declined) = (0, 0, 0);
        for (p, opts) in PATTERNS {
            let co = CompileOptions::with_options(opts);
            let re = Regex::new_tiered_up(p, &co).unwrap();
            let mut probe = [UNSET; cg_pcre2::linear::native::SLOTS];
            if cg_pcre2::linear::native::native_find_once(&re, &EXEC, b"", 0, &mut probe).is_none()
            {
                continue;
            }
            assert!(re.jit_compile(&EXEC));
            let plain = Regex::new_tiered_up(p, &co).unwrap();
            let what = String::from_utf8_lossy(p);
            if !re.native_may(&MatchOptions::default()) {
                continue;
            }
            covered += 1;
            let mut units: Vec<u8> = p.to_vec();
            units.extend_from_slice(b" \n_-aAxz09\"[]{}()/:?#.\0");
            let mut subjects: Vec<Vec<u8>> = (0..8)
                .map(|_| {
                    let n = (next(&mut seed) as usize) % 40;
                    (0..n)
                        .map(|_| units[(next(&mut seed) as usize) % units.len()])
                        .collect()
                })
                .collect();
            // Longer than the free work of an automaton of 4 states.
            let n = usize::try_from(MATCH_LIMIT / 4).unwrap() + 1;
            subjects.push(
                (0..n)
                    .map(|_| units[(next(&mut seed) as usize) % units.len()])
                    .collect(),
            );
            let (mut st, mut st2) = (MatchState::default(), MatchState::default());
            // The window's capture searches build the one-pass table, and
            // the table's runs in the window make the code the entry runs.
            for _ in 0..2 * cg_pcre2::linear::native::ENTRY_WINDOW {
                let mut ov = [UNSET; 32];
                let _ = re.match_at(&subjects[0], 0, &MatchOptions::default(), &mut st, &mut ov);
            }
            for s in &subjects {
                // Once the entry has taken this subject under the default
                // limits it takes it under them after any other call: the
                // required unit's profile may open it to a call, and only
                // a call's own limits turn it away.
                let mut taken = false;
                let n = if s.len() > 40 { 2 } else { settings.len() };
                for &(ml, hl) in &settings[..n] {
                    for (ml, hl) in [(MATCH_LIMIT, HEAP_LIMIT), (ml, hl)] {
                        let mut o = MatchOptions::default();
                        o.limits.match_limit = ml;
                        o.limits.heap_limit = hl;
                        let mut a = [UNSET; 32];
                        let mut b = [UNSET; 32];
                        let mut c = [UNSET; 32];
                        let native = re
                            .match_native(s, 0, &o, &mut a)
                            .map(|r| (r.map(|m| m.status), a));
                        let wanted = (
                            plain.match_at(s, 0, &o, &mut st2, &mut b).map(|m| m.status),
                            b,
                        );
                        let got = (re.match_at(s, 0, &o, &mut st, &mut c).map(|m| m.status), c);
                        let at = format!("{what} on {} units, limits {ml} {hl}", s.len());
                        assert_eq!(got, wanted, "{at}: got = JIT compiled, wanted = not");
                        if let Some(n) = native {
                            assert_eq!(n, wanted, "{at}: got = the entry's, wanted = no JIT's");
                        }
                        let defaults = (ml, hl) == (MATCH_LIMIT, HEAP_LIMIT);
                        if defaults {
                            assert!(
                                !taken || native.is_some(),
                                "{at}: got = declined after other limits, wanted = taken"
                            );
                            taken |= native.is_some();
                            took += usize::from(native.is_some());
                        }
                        if native.is_none() && wanted.0.is_err() {
                            declined += 1;
                        }
                    }
                }
            }
        }
        eprintln!("{covered} patterns, {took} taken, {declined} declined");
        assert!(
            covered >= 15,
            "patterns with find code: got = {covered}, wanted >= 15"
        );
        assert!(
            took > 500,
            "default calls the entry took: got = {took}, wanted > 500"
        );
        assert!(
            declined > 2 * covered,
            "calls declined that the limits trip: got = {declined}, wanted > {}",
            2 * covered
        );
    }
}

/// The backtracking JIT's native attempts (BT1c, JIT1.md statement 14)
/// against the VM over upstream's testinput 1, 2, 4 and 5 (the options
/// modelled) and a few patterns of their own.
#[cfg(all(
    test,
    any(
        target_arch = "aarch64",
        all(
            target_arch = "x86_64",
            target_os = "linux",
            not(miri),
            feature = "x86-jit"
        )
    )
))]
pub(crate) mod bt_tests {
    // Generated lengths and indexes are small.
    #![allow(clippy::cast_possible_truncation, clippy::type_complexity)]
    // The helpers below are test code.
    #![allow(clippy::unwrap_used)]

    use cg_pcre2::options::{
        ALT_CIRCUMFLEX, ANCHORED, CASELESS, CompileOptions, DOLLAR_ENDONLY, DOTALL, EXTENDED,
        MATCH_UNSET_BACKREF, MULTILINE, MatchOptions, NO_JIT, NO_UTF_CHECK, UNSET, UTF,
    };
    use cg_pcre2::{MatchState, Regex};

    use super::EXEC;

    /// Patterns layer 1 encodes, beside the corpus's: groups, alternations
    /// and repeats of each mode, with subjects that backtrack.
    const EXTRA: [(&[u8], u32, &[&[u8]]); 8] = [
        (b"a(b|c)*d", 0, &[b"abcbd", b"ad", b"abx", b"xabcd"]),
        (b"(a+?)(b*)c", 0, &[b"aabbc", b"ac", b"aab", b"aaac"]),
        (b"x(?:ab|a)*?y", 0, &[b"xababy", b"xaay", b"xy", b"xab"]),
        (
            br"(\w+)=(\d{2,4})",
            0,
            &[b"key=123", b"k=1", b"a=12345", b"=12"],
        ),
        (b"(a|ab)(c|bcd)(d*)", 0, &[b"abcd", b"acd", b"abcdd"]),
        (b"(a.{0,3}?)b", 0, &[b"axxb", b"ab", b"axxxxb", b"a\nb"]),
        (b"([^,]*),([^,]*),", 0, &[b"a,b,c", b",,", b"abc", b"a,b"]),
        (b"(?:(a)|b)*c", 0, &[b"ababc", b"bbc", b"aaa", b"c"]),
    ];

    /// Case-sensitive backreferences (BT3): a set group, an unset one (with
    /// and without `PCRE2_MATCH_UNSET_BACKREF`), an empty one, a span that
    /// runs past the subject's end, references in loops and repeats, and
    /// UTF programs over ASCII subjects (and non-ASCII ones, which the VM
    /// runs).
    pub(crate) const EXTRA_REF: [(&[u8], u32, &[&[u8]]); 14] = [
        (
            br"(\w+) \1",
            0,
            &[
                b"the the cat",
                b"the then",
                b"a a",
                b"ab a",
                b"abc ab",
                b"x xy y",
            ],
        ),
        (
            br"(a+)b\1",
            0,
            &[b"aabaa", b"aaba", b"abaaa", b"ab", b"bab", b"aaab"],
        ),
        (br"(a)?\1x", 0, &[b"aax", b"x", b"ax", b"bx", b"aaax"]),
        (
            br"(a)?\1x",
            MATCH_UNSET_BACKREF,
            &[b"aax", b"x", b"ax", b"bx"],
        ),
        (br"(?:(a)|b)\1c", 0, &[b"aac", b"bc", b"bac", b"abc"]),
        (
            br"(?:(a)|b)\1c",
            MATCH_UNSET_BACKREF,
            &[b"aac", b"bc", b"bac", b"abc"],
        ),
        (br"(a|())\1\2b", 0, &[b"aab", b"b", b"ab", b"aa"]),
        (br"(a*)\1c", 0, &[b"aaaac", b"aaac", b"c", b"ac", b"aaaaa"]),
        (br"(([a-c])b*?\2)*", 0, &[b"ababbbcbc", b"abba", b"cc"]),
        (br"(a+?)\1{2}", 0, &[b"aaaaaa", b"aaaa", b"aa"]),
        (
            br"(\w+)\s+\1",
            0,
            &[b"one two two three", b"aa  a", b"abcabc"],
        ),
        (
            br"(\w+) \1",
            UTF,
            &[b"the the", b"ab a", b"x x", b"caf\xc3\xa9 caf\xc3\xa9"],
        ),
        (
            br"(\w+)=\1",
            UTF | MATCH_UNSET_BACKREF,
            &[b"k=k", b"ab=a", b"=", b"a="],
        ),
        (
            br"(.)\1",
            UTF,
            &[b"aab", b"abc", b"", b"zz", b"\xc3\xa9\xc3\xa9"],
        ),
    ];

    /// Anchors and word boundaries (BT-WB): `^`, `$`, `\A`, `\z`, `\Z` and
    /// `\G` with and without `PCRE2_MULTILINE`, `PCRE2_DOLLAR_ENDONLY` and
    /// `PCRE2_ALT_CIRCUMFLEX`, under the LF, CR and NUL conventions (and
    /// CRLF and ANY, whose newline-reading anchors the VM runs); `\b` and
    /// `\B` at the window's ends and inside words, grep's log rows, and UTF
    /// programs over ASCII and non-ASCII subjects. The tests also run the
    /// patterns with `PCRE2_NOTBOL` and `PCRE2_NOTEOL` and from every start.
    pub(crate) const EXTRA_ANCHOR: [(&[u8], u32, &[&[u8]]); 26] = [
        (
            br"\b(\w+) \1\b",
            0,
            &[
                b"error: retrying the the device now",
                b"the then",
                b"xthe the",
                b"is is is",
                b"a a",
                b"ab ab_",
            ],
        ),
        (br"^(\w+):", 0, &[b"key: v", b"k:", b":x", b"a b:", b"\nk:"]),
        (
            br"^(\w+):",
            MULTILINE,
            &[b"x\nkey: v", b"a:\nb:", b"\n:", b"ab\n", b"a\n\nb:"],
        ),
        (br"(\w+)$", 0, &[b"ab", b"ab\n", b"ab\n\n", b"a b", b""]),
        (
            br"(\w+)$",
            MULTILINE,
            &[b"ab\ncd", b"a\n\nb\n", b"x ", b"\n"],
        ),
        (br"(\w+)$", DOLLAR_ENDONLY, &[b"ab", b"ab\n", b"a\nb"]),
        (br"\A(\w)(\w*)\z", 0, &[b"abc", b"ab\n", b"", b"a", b" a"]),
        (br"(\w+)\Z", 0, &[b"ab\n", b"ab", b"ab\n\n", b"a\nb", b"\n"]),
        (br"\G(\w)", 0, &[b"abc", b" a", b"a b"]),
        (
            br"^(\s*)$",
            MULTILINE,
            &[b"\n\n", b"a\n\nb", b"", b"\n", b" \n"],
        ),
        (
            br"^(x?)",
            MULTILINE | ALT_CIRCUMFLEX,
            &[b"a\n", b"x\nx", b"\n", b""],
        ),
        (br"^(x?)", MULTILINE, &[b"a\n", b"x\nx", b"\n", b""]),
        (br"\B(\w)\B", 0, &[b"abc", b"a", b"ab cd", b""]),
        (br"(\w)\b", 0, &[b"ab cd", b"a", b"", b"-"]),
        (br"\b(\w+)\b", 0, &[b"foo bar", b"x", b" ", b"a_b-c"]),
        (
            br"\b(foo)\b",
            0,
            &[b"a foo b", b"food", b"foo", b"xfoo foo"],
        ),
        (
            br"(?<=status=)5\d\d\b",
            0,
            &[b"GET / status=503 ok", b"status=5000"],
        ),
        (br"(*CR)(\w+)$", MULTILINE, &[b"ab\rcd", b"a\r", b"a\nb"]),
        (br"(*CR)(\w+)\Z", 0, &[b"ab\r", b"ab\n", b"a\rb"]),
        (br"(*NUL)^(\w+)", MULTILINE, &[b"a\0b", b"\0x", b"x"]),
        (br"(*CRLF)(\w+)$", 0, &[b"ab\r\n", b"ab\n", b"ab"]),
        (br"(*ANY)^(\w+)", MULTILINE, &[b"a\rb", b"a\x85b", b"x"]),
        (br"(*ANY)\A(\w+)", 0, &[b"a\rb", b"x"]),
        (br"\b(\w+)\b", UTF, &[b"caf\xc3\xa9 x", b"ab cd", b"a"]),
        (br"(\w)\B", UTF, &[b"ab", b"\xc3\xa9a", b"a b"]),
        (
            br"^(\w+)$",
            UTF | MULTILINE,
            &[b"ab\ncd", b"\xc3\xa9\n", b"x"],
        ),
    ];

    /// UTF patterns layer 1 encodes (BT-U): multi-byte literals and
    /// characters of 2, 3 and 4 units, case folding past 0x7f, classes
    /// above 0x7f, `.` and repeats of each mode, with subjects of each
    /// length, ill-formed ones (a lone lead, a stray continuation, an
    /// overlong form, an encoded surrogate, past U+10FFFF, five
    /// continuations) and every start, inside a character too
    /// (`PCRE2_NO_UTF_CHECK`).
    pub(crate) const EXTRA_UTF: [(&str, u32); 27] = [
        (r"([\x{e9}\x{e8}]+)x", 0),
        (r"(\x{e9}|\x{e8})(.)", 0),
        (r"([\x{e0}-\x{ff}]+)", 0),
        (r"([^a-z ]+)", 0),
        (r"(\x{e9})", CASELESS),
        (r"(stra\x{df}e)", 0),
        (r"(\x{e9}t\x{e9})", CASELESS),
        (r"([\x{100}-\x{2ff}]+)(.)", 0),
        (r"([\x{800}-\x{ffff}])", 0),
        (r"([\x{10000}-\x{10ffff}]+)", 0),
        (r"([\x{1f600}\x{1f601}]+?)(x)", 0),
        (r"(.)(.)", 0),
        (r"(.*)\x{e9}", 0),
        (r"(.*?)\x{e9}", DOTALL),
        (r"a(.)c", 0),
        (r"([^\x{e9}]*)x", 0),
        (r"(\w+)\s", 0),
        (r"([\x{e4}-\x{f6}]+)", CASELESS),
        (r"(linux/[a-z_]+\.h)", 0),
        (r"(\x{e9}|e)x", 0),
        (r"a(.{2,3}?)b", 0),
        (r"([\x{20ac}\x{a3}$]\d+)", 0),
        (r"(\x{10348}|\x{1d11e})+", 0),
        (r"([^\x{20ac}]{2,})(\x{20ac})", 0),
        (r"(\x{100}*)z", CASELESS),
        (r"(\x{c0}+)(.)", CASELESS),
        (r"([\x{3b1}-\x{3c9}]+)(.)", CASELESS),
    ];

    /// Subjects for [`EXTRA_UTF`].
    pub(crate) fn utf_subjects() -> Vec<Vec<u8>> {
        let mut v: Vec<Vec<u8>> = [
            "\u{e9}t\u{e9}x",
            "\u{e9}\u{e8}\u{ea}",
            "\u{e0}\u{e2}\u{e4}\u{e7}\u{e9} x",
            "\u{c0}\u{c9}\u{c8}x",
            "stra\u{df}e STRASSE STRA\u{1e9e}E",
            "\u{100} \u{201}\u{24f}z",
            "\u{20ac}100 \u{a3}5 $3",
            "\u{1f600}\u{1f600}x",
            "\u{10348}\u{1d11e}\u{10348}",
            "a\u{e9}c abc a\u{20ac}c a\u{1f600}c",
            "#include <linux/fs_dev.h>",
            "caf\u{e9} \u{3b1}\u{3b2}\u{3b3} \u{391}\u{392}\n\u{3c9}x",
            "",
            "\u{101}\u{100}\u{101}z",
            "\u{e0}\u{c0}\u{e0}\u{e9}",
            "\u{c9}T\u{c9} \u{e9}t\u{c9}",
            "\u{1f601}\u{1f600}x",
            "xx\u{20ac}y\u{20ac}",
            "ete x",
            "caf ete ex",
            "a.c abc axc",
            "STRASSE strasse",
            "#include <linux/fs_dev.h> x",
            "aaa x\nzz",
            "e e e x",
            "AbC 12 $3",
        ]
        .iter()
        .map(|s| s.as_bytes().to_vec())
        .collect();
        for b in [
            &b"\xc3"[..],
            b"\xc3\x28x",
            b"\xed\xa0\x80x",
            b"\xe0\x80\x80\xc3\xa9",
            b"\xf4\x90\x80\x80x",
            b"\x80\x80\x80\x80\x80x",
            b"\xff\xfe",
            b"\xc3\xa9\xa9\xa9\xa9\xa9x",
            b"\xc0\xa9\xc1\xbf",
            b"\xf0\x9f\x98",
            b"a\xc3\xa9\xe2\x82c",
        ] {
            v.push(b.to_vec());
        }
        v
    }

    /// The compile options: `options`, and with `CG_PCRE2_EXTRA_NO_LINEAR` when
    /// `vm` (every call then reaches the VM).
    pub(crate) fn opts(options: u32, vm: bool) -> CompileOptions {
        CompileOptions {
            options,
            extra_options: if vm {
                cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR
            } else {
                0
            },
            ..CompileOptions::default()
        }
    }

    /// Each corpus pattern (testinput 1, 2, 4 and 5 with the options
    /// modelled, then [`EXTRA`]) with its options and subjects.
    pub(crate) fn corpus(mut each: impl FnMut(&[u8], u32, &[Vec<u8>], &str)) {
        for (p, o, s) in EXTRA {
            let subjects: Vec<Vec<u8>> = s.iter().map(|x| x.to_vec()).collect();
            each(p, o, &subjects, &String::from_utf8_lossy(p));
        }
        for (p, o, s) in EXTRA_ANCHOR {
            let subjects: Vec<Vec<u8>> = s.iter().map(|x| x.to_vec()).collect();
            each(
                p,
                o,
                &subjects,
                &format!("{} ({o:#x})", String::from_utf8_lossy(p)),
            );
        }
        for (p, o, s) in EXTRA_REF {
            let subjects: Vec<Vec<u8>> = s.iter().map(|x| x.to_vec()).collect();
            each(
                p,
                o,
                &subjects,
                &format!("{} ({o:#x})", String::from_utf8_lossy(p)),
            );
        }
        let us = utf_subjects();
        for (p, o) in EXTRA_UTF {
            each(p.as_bytes(), o | UTF, &us, p);
        }
        for file in [1, 2, 4, 5] {
            let tf = cg_pcre2_testdata::load(file).unwrap();
            for block in &tf.blocks {
                let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                    continue;
                };
                let mut options = 0;
                let mut modelled = true;
                for m in mods {
                    let bit = match m.name {
                        "caseless" => CASELESS,
                        "multiline" => MULTILINE,
                        "dotall" => DOTALL,
                        "extended" => EXTENDED,
                        "utf" => UTF,
                        _ => {
                            modelled = false;
                            0
                        }
                    };
                    if m.off {
                        options &= !bit;
                    } else {
                        options |= bit;
                    }
                }
                if !modelled {
                    continue;
                }
                let subjects: Vec<Vec<u8>> = block
                    .subjects
                    .iter()
                    .filter_map(|s| s.parsed.as_ref().ok()?.encode(options & UTF != 0).ok())
                    .collect();
                each(
                    pattern,
                    options,
                    &subjects,
                    &format!("testinput{file}:{}", block.line),
                );
            }
        }
    }

    /// `re` after `pcre2_jit_compile` (`mapper`) and the match calls that
    /// make its backtracking code (the second that reaches the VM), on
    /// `subjects`: whether the code was made.
    pub(crate) fn made(
        re: &Regex,
        mapper: &'static dyn cg_pcre2::linear::native::Mapper,
        subjects: &[Vec<u8>],
    ) -> Option<bool> {
        re.jit_compile(mapper);
        let mut st = MatchState::default();
        let mut ov = [UNSET; 2];
        for s in subjects.iter().chain([Vec::new()].iter()) {
            for _ in 0..2 {
                let _ = re.match_at(s, 0, &MatchOptions::default(), &mut st, &mut ov);
                if re.bt_native().is_some() {
                    return re.bt_native();
                }
            }
        }
        re.bt_native()
    }

    /// TIER: a pattern's window calls run the VM without native attempts,
    /// and the linear engine takes the calls after them, so a pattern with
    /// a linear program makes no backtracking code; the same pattern on
    /// the VM alone makes it on its second call.
    #[test]
    fn the_window_makes_no_backtracking_code() {
        if cfg!(miri) || !maps_bt() {
            return;
        }
        let p = br"\*\*(.+?)\*\*";
        let s = b"Some **bold 7** and *em* text".to_vec();
        let vm = Regex::new_tiered_up(p, &opts(0, true)).unwrap();
        assert_eq!(
            made(&vm, &EXEC, std::slice::from_ref(&s)),
            Some(true),
            "the VM alone: got = no code, wanted = code"
        );
        let re = Regex::new_tiered_up(p, &opts(0, false)).unwrap();
        re.jit_compile(&EXEC);
        let (mut st, mut ov) = (MatchState::default(), [UNSET; 4]);
        for _ in 0..2 * cg_pcre2::linear::native::ENTRY_WINDOW {
            re.match_at(&s, 0, &MatchOptions::default(), &mut st, &mut ov)
                .unwrap();
        }
        assert_eq!(
            re.bt_native(),
            None,
            "with a linear program: got = code asked, wanted = none"
        );
    }

    /// On x86-64 with the `x86-jit` feature, where the processor has BMI1,
    /// `pcre2_jit_compile` makes and maps backtracking code (`vm::bt::make`
    /// takes the x86-64 bytes `Exec::map_bt` maps), and the native attempt
    /// answers: the code, not the VM, gives the match.
    #[cfg(target_arch = "x86_64")]
    #[test]
    fn x86_64_makes_and_runs_backtracking_code() {
        if !maps_bt() {
            return;
        }
        for (p, o, s, want) in [
            (&br"\*\*(.+?)\*\*"[..], 0, &b"**bold 7** text"[..], (0, 10)),
            (br"(x|ab)", UTF, b"ab", (0, 2)),
        ] {
            let name = String::from_utf8_lossy(p);
            let re = Regex::new_tiered_up(p, &opts(o, true)).unwrap();
            assert_eq!(
                made(&re, &EXEC, &[s.to_vec()]),
                Some(true),
                "/{name}/: got = no code, wanted = code"
            );
            let (st, found) = re.bt_attempt_raw(s, 0, u32::MAX).unwrap();
            let found = found.map(|ov| (ov[0], ov[1]));
            assert_eq!((st, found), (1, Some(want)), "/{name}/ native attempt at 0");
        }
    }

    /// The plain route asks the backtracking JIT last
    /// (`driver::run_plain`), so a plain pattern's first call after
    /// `pcre2_jit_compile` that the route turns away (ANCHORED,
    /// ENDANCHORED, a prefilter in play) asks once, on the full route, and
    /// makes no code; the second call makes it (or refuses it).
    #[test]
    fn a_first_call_the_plain_route_turns_away_makes_no_code() {
        if cfg!(miri) {
            return;
        }
        use cg_pcre2::options::{ANCHORED, ENDANCHORED};
        for (p, s, options) in [
            (&br"[a-z]*?a[;,]"[..], &b"xa;"[..], ANCHORED),
            (br"[a-z]*?a[;,]", b"xa;", ENDANCHORED),
            (br"(?:alpha|beta)[a-z]*?;", b"x alphax;", 0),
        ] {
            let name = String::from_utf8_lossy(p);
            let re = Regex::new_tiered_up(p, &opts(0, true)).unwrap();
            re.jit_compile(&EXEC);
            let (mut st, mut ov) = (MatchState::default(), [UNSET; 2]);
            let o = MatchOptions::with_options(options);
            let _ = re.match_at(s, 0, &o, &mut st, &mut ov);
            assert_eq!(
                re.bt_native(),
                None,
                "{name} {options:#x}, first call: got = code asked, wanted = none"
            );
            let _ = re.match_at(s, 0, &o, &mut st, &mut ov);
            assert!(
                re.bt_native().is_some(),
                "{name} {options:#x}, second call: got = not asked, wanted = made or refused"
            );
        }
    }

    /// The VM's answer for an anchored attempt at `at`: `None` for no
    /// match, else the first `pairs` pairs (unset groups `PCRE2_UNSET`).
    fn vm_attempt(re: &Regex, s: &[u8], at: usize, pairs: usize) -> Option<Vec<usize>> {
        let mut st = MatchState::default();
        let mut ov = vec![UNSET; 2 * pairs];
        let o = re
            .match_at(
                s,
                at,
                &MatchOptions::with_options(ANCHORED | NO_JIT | NO_UTF_CHECK),
                &mut st,
                &mut ov,
            )
            .unwrap();
        match o.status {
            cg_pcre2::MatchStatus::Matched => {
                for (k, w) in ov.iter_mut().enumerate().skip(2) {
                    if k / 2 >= o.captures as usize {
                        *w = UNSET;
                    }
                }
                Some(ov)
            }
            _ => None,
        }
    }

    /// Whether the VM answers the anchored attempt at `at` with
    /// `PCRE2_ERROR_BAD_BACKSLASH_K`: a `\K` a call inside a lookaround
    /// reaches (BT-recurse-bsk) set the match's start past its end or
    /// before the start offset.
    fn vm_bsk(re: &Regex, s: &[u8], at: usize) -> bool {
        let mut st = MatchState::default();
        let mut ov = vec![UNSET; 2];
        let o = MatchOptions::with_options(ANCHORED | NO_JIT | NO_UTF_CHECK);
        matches!(re.match_at(s, at, &o, &mut st, &mut ov), Err(e) if e.code == -75)
    }

    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    /// Whether this host maps backtracking code, which the tests that count
    /// native answers need: aarch64, or x86-64 (with the `x86-jit`
    /// feature, this module's) where the processor has BMI1
    /// (`exec::pages_new` mints no x86-64 token without it).
    pub(crate) fn maps_bt() -> bool {
        #[cfg(target_arch = "x86_64")]
        return std::arch::is_x86_feature_detected!("bmi1");
        #[cfg(not(target_arch = "x86_64"))]
        return true;
    }

    /// Whether the pattern `p` has an anchor or a word boundary (`^`, `$`,
    /// `\A`, `\z`, `\Z`, `\G`, `\b` or `\B`).
    pub(crate) fn has_anchor(p: &[u8]) -> bool {
        p.iter()
            .enumerate()
            .any(|(i, &c)| c == b'^' && (i == 0 || p[i - 1] != b'['))
            || p.contains(&b'$')
            || p.windows(2)
                .any(|w| w[0] == b'\\' && b"AzZGbB".contains(&w[1]))
    }

    /// Whether the pattern `p` has a numbered backreference (`\1` to `\9`).
    pub(crate) fn has_backref(p: &[u8]) -> bool {
        p.windows(2)
            .any(|w| w[0] == b'\\' && (b'1'..=b'9').contains(&w[1]))
    }

    /// The native attempt answers every anchored attempt of the corpus as
    /// the VM does, slots included, where it answers, with all the credit
    /// it may have and with 0, 1, 2 and 10 steps of it (where it bails).
    #[test]
    fn native_attempts_answer_as_the_vm() {
        if !maps_bt() {
            return;
        }
        let (mut programs, mut answered, mut matched, mut bailed) = (0, 0, 0, 0);
        let (mut utf_programs, mut utf_answered, mut utf_matched) = (0, 0, 0);
        let (mut ref_programs, mut ref_answered, mut ref_matched) = (0, 0, 0);
        let (mut wb_programs, mut wb_answered, mut wb_matched) = (0, 0, 0);
        let (mut searched, mut search_matched, mut search_bailed, mut utf_searched) = (0, 0, 0, 0);
        let (mut ref_searched, mut bsk) = (0, 0);
        corpus(|p, o, subjects, name| {
            for vm in [false, true] {
                let Ok(re) = Regex::new_tiered_up(p, &opts(o, vm)) else {
                    continue;
                };
                if made(&re, &EXEC, subjects) != Some(true) {
                    continue;
                }
                programs += 1;
                let utf = o & UTF != 0;
                utf_programs += usize::from(utf);
                let refs = has_backref(p);
                ref_programs += usize::from(refs);
                let wb = has_anchor(p);
                wb_programs += usize::from(wb);
                let pairs = re.capture_count() as usize + 1;
                for s in subjects {
                    // A subject with an attempt the VM answers
                    // `PCRE2_ERROR_BAD_BACKSLASH_K` (BT-recurse-bsk): the
                    // raw code answers that attempt as the state model
                    // does, with a match whose start is past its end or
                    // before the attempt's start, which
                    // `vm::bt::copy_match_cold` refuses (the C API's
                    // `jit::a_backslash_k_through_a_call_bails_to_the_vm`
                    // runs them through the driver). Checked so here and
                    // the subject skipped.
                    if (0..=s.len()).any(|at| vm_bsk(&re, s, at)) {
                        for at in (0..=s.len()).filter(|&at| vm_bsk(&re, s, at)) {
                            if let Some(Some(ov)) = re.bt_attempt(s, at, u32::MAX) {
                                assert!(
                                    ov[0] > ov[1] || ov[0] < at,
                                    "{name} on {:?} at {at}: the VM's -75, got {ov:?}",
                                    String::from_utf8_lossy(s)
                                );
                            }
                        }
                        bsk += 1;
                        continue;
                    }
                    for at in 0..=s.len() {
                        let want = vm_attempt(&re, s, at, pairs);
                        for calls in [u32::MAX, 0, 1, 2, 10] {
                            match re.bt_attempt(s, at, calls) {
                                None => bailed += 1,
                                Some(got) => {
                                    let got = got.map(|mut ov| {
                                        ov.resize(2 * pairs, UNSET);
                                        ov
                                    });
                                    assert_eq!(
                                        got,
                                        want,
                                        "{name} on {:?} at {at} with credit {calls}",
                                        String::from_utf8_lossy(s)
                                    );
                                    answered += 1;
                                    matched += usize::from(got.is_some());
                                    if utf {
                                        utf_answered += 1;
                                        utf_matched += usize::from(got.is_some());
                                    }
                                    if refs {
                                        ref_answered += 1;
                                        ref_matched += usize::from(got.is_some());
                                    }
                                    if wb {
                                        wb_answered += 1;
                                        wb_matched += usize::from(got.is_some());
                                    }
                                }
                            }
                        }
                    }
                    // The search (BT-F) over the starts `at..=hi`: the
                    // leftmost start whose anchored attempt the VM
                    // matches, with that match, or none.
                    // `\G` reads the start offset, which the anchored
                    // attempts move and the search keeps, so it has no
                    // search row here.
                    if p.windows(2).any(|w| w == br"\G") {
                        continue;
                    }
                    let vm: Vec<Option<Vec<usize>>> = (0..=s.len())
                        .map(|at| vm_attempt(&re, s, at, pairs))
                        .collect();
                    for at in 0..=s.len() {
                        for hi in [at, (at + s.len()) / 2, s.len()] {
                            let want = (at..=hi).find_map(|q| vm[q].clone().map(|ov| (q, ov)));
                            for calls in [u32::MAX, 0, 1, 2, 10] {
                                match re.bt_search(s, at, hi, calls) {
                                    None => search_bailed += 1,
                                    Some(got) => {
                                        let got = got.map(|(q, mut ov)| {
                                            ov.resize(2 * pairs, UNSET);
                                            (q, ov)
                                        });
                                        assert_eq!(
                                            got,
                                            want,
                                            "{name} on {:?} over {at}..={hi} with credit {calls}",
                                            String::from_utf8_lossy(s)
                                        );
                                        searched += 1;
                                        search_matched += usize::from(got.is_some());
                                        utf_searched += usize::from(utf);
                                        ref_searched += usize::from(refs);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        });
        eprintln!(
            "{programs} programs, {answered} answered ({matched} matches), {bailed} bailed, {bsk} subjects with the VM's -75 skipped"
        );
        eprintln!("UTF: {utf_programs} programs, {utf_answered} answered ({utf_matched} matches)");
        eprintln!(
            "backreferences: {ref_programs} programs, {ref_answered} answered ({ref_matched} matches)"
        );
        eprintln!(
            "anchors and word boundaries: {wb_programs} programs, {wb_answered} answered ({wb_matched} matches)"
        );
        assert!(
            wb_programs >= 20 && wb_matched > 100,
            "anchor programs {wb_programs}, matched {wb_matched}"
        );
        assert!(
            ref_programs >= 20 && ref_matched > 100,
            "backreference programs {ref_programs}, matched {ref_matched}"
        );
        eprintln!(
            "searches: {searched} answered ({search_matched} matches, {utf_searched} UTF, {ref_searched} with references), {search_bailed} bailed"
        );
        assert!(
            searched > 1000
                && search_matched > 500
                && search_bailed > 100
                && utf_searched > 500
                && ref_searched > 500,
            "searched {searched}, matched {search_matched}, bailed {search_bailed}, UTF {utf_searched}, references {ref_searched}"
        );
        assert!(
            programs >= 20 && matched > 100 && bailed > 100,
            "programs {programs}, matched {matched}, bailed {bailed}"
        );
        assert!(
            utf_programs >= 20 && utf_matched > 100,
            "UTF programs {utf_programs}, matched {utf_matched}"
        );
    }

    /// What a native attempt gives: a bail, no match, or a match's span.
    #[derive(Debug, PartialEq, Eq)]
    enum Native {
        Bail,
        NoMatch,
        Match(usize, usize),
    }

    /// BT-wide (#1825): a UTF program with wide caseless items (each case
    /// at or above U+0080) and no backreference, compiled without
    /// `PCRE2_MATCH_INVALID_UTF`, gets code from its wide view's copy
    /// (`btwide::wview_route`), which matches the wide characters
    /// natively and answers as the VM at every character's start; its
    /// native search over every start and the lean entry answer as the
    /// VM's search, and its attempts on invalid subjects under
    /// `PCRE2_NO_UTF_CHECK` as the VM's; with the option it gets none
    /// (its search may be lazy, and the cut is not asked of the view's
    /// code), and the VM answers.
    #[test]
    fn wide_items_get_code_without_invalid_utf() {
        if !maps_bt() {
            return;
        }
        let patterns = [
            "(\u{e9})",
            "(a\u{e9}b)",
            "(\u{e9}|\u{f6})x",
            "x(\u{3c3})y",
            "(\u{c5}\u{c5})",
            "(\u{23a})z",
            // Members of four units (𐐀, 𐐨: `F0 90 90 80`, `F0 90 90 A8`),
            // alone and beside a two-unit item.
            "(\u{10400})",
            "(\u{e9}\u{10400})z",
        ];
        let subjects = [
            "\u{e9}",
            "\u{c9}",
            "a\u{c9}B a\u{e9}c",
            "x\u{3a3}y x\u{3c2}y x\u{3c3}y",
            "\u{e5}\u{c5}\u{c5}",
            "\u{2c65}z \u{23a}Z",
            "\u{f6}x\u{d6}X",
            "abc",
            "\u{e8}\u{e9}",
            "\u{10400}\u{10428}",
            "\u{c9}\u{10428}Z \u{e9}\u{10400}z",
            "\u{10401}\u{e9}\u{10429}z",
        ];
        let subj: Vec<Vec<u8>> = subjects.iter().map(|s| s.as_bytes().to_vec()).collect();
        // Every attempt at a character's start the code answers is the
        // VM's: how many it answered, and how many of its matches hold a
        // unit at or above 0x80 (matched natively, not bailed).
        let attempts = |re: &Regex, p: &str| -> (usize, usize) {
            let (mut answered, mut wide) = (0, 0);
            let pairs = re.capture_count() as usize + 1;
            for s in &subj {
                for at in (0..=s.len()).filter(|&i| i == s.len() || s[i] & 0xc0 != 0x80) {
                    let (st, found) = re.bt_attempt_raw(s, at, u32::MAX).unwrap();
                    let vm = vm_attempt(re, s, at, pairs).map(|o| o[..2].to_vec());
                    let ctx = format!("/{p}/ on {:?} at {at}", String::from_utf8_lossy(s));
                    match st {
                        0 => assert_eq!(vm, None, "{ctx}"),
                        1 => {
                            let ov = found.unwrap();
                            assert_eq!(vm, Some(ov[..2].to_vec()), "{ctx}");
                            if s[ov[0]..ov[1]].iter().any(|&u| u >= 0x80) {
                                wide += 1;
                            }
                        }
                        3 => continue,
                        st => panic!("{ctx}: status {st}"),
                    }
                    answered += 1;
                }
            }
            (answered, wide)
        };
        // The VM's search from 0 under `PCRE2_NO_UTF_CHECK`: the first
        // match's span, or none.
        let vm_search = |re: &Regex, s: &[u8]| -> Option<Vec<usize>> {
            let mut st = MatchState::default();
            let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
            let o = re
                .match_at(
                    s,
                    0,
                    &MatchOptions::with_options(NO_JIT | NO_UTF_CHECK),
                    &mut st,
                    &mut ov,
                )
                .unwrap();
            match o.status {
                cg_pcre2::MatchStatus::Matched => Some(ov[..2].to_vec()),
                _ => None,
            }
        };
        // The native search over every start (`hi` at the subject's end)
        // is the VM's search: the first match, so `(é)` on `èé` takes the
        // later one. A bail (status 3) leaves `B_AT` at a start whose
        // attempts before it all fail in the VM. How many it answered,
        // with a match holding a unit at or above 0x80.
        let searches = |re: &Regex, p: &str| -> usize {
            let pairs = re.capture_count() as usize + 1;
            let mut wide = 0;
            for s in &subj {
                let ctx = format!("/{p}/ searched over {:?}", String::from_utf8_lossy(s));
                let (st, b_at, found) = re.bt_search_raw(s, 0, s.len(), u32::MAX).unwrap();
                let vm = vm_search(re, s);
                match st {
                    0 => assert_eq!(vm, None, "{ctx}"),
                    1 => {
                        let ov = found.unwrap();
                        assert_eq!(vm, Some(ov[..2].to_vec()), "{ctx}");
                        if s[ov[0]..ov[1]].iter().any(|&u| u >= 0x80) {
                            wide += 1;
                        }
                    }
                    3 => {
                        for q in 0..b_at {
                            assert_eq!(vm_attempt(re, s, q, pairs), None, "{ctx}: at {q}");
                        }
                    }
                    st => panic!("{ctx}: status {st}"),
                }
            }
            wide
        };
        // The lean entry (`pcre2_jit_match`'s, which adds
        // `PCRE2_NO_UTF_CHECK`): each call it answers is the VM's search.
        // It takes only a subject whose rest is ASCII
        // (`vm::bt::search_may`); the others go to the matcher.
        let leans = |re: &Regex, p: &str| -> usize {
            let mut answered = 0;
            for s in &subj {
                let mut st = MatchState::default();
                let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
                let o = MatchOptions::with_options(NO_UTF_CHECK);
                let ctx = format!("/{p}/ lean on {:?}", String::from_utf8_lossy(s));
                if let Some(r) = re.match_bt_lean(s, 0, &o, &mut st, &mut ov) {
                    let got = match r.unwrap().status {
                        cg_pcre2::MatchStatus::Matched => Some(ov[..2].to_vec()),
                        _ => None,
                    };
                    assert_eq!(got, vm_search(re, s), "{ctx}");
                    answered += 1;
                }
            }
            answered
        };
        // Invalid subjects under `PCRE2_NO_UTF_CHECK`: a lone lead unit,
        // a lead unit with a continuation that makes no member followed by
        // a stray continuation (`\xc3\x89\xa9`: É then `\xa9`), and a
        // member truncated at the end (of two units, and of four: 𐐀's first
        // three). Every attempt the code answers, at
        // every unit, is the VM's.
        let broken: [&[u8]; 8] = [
            b"\xc3",
            b"\xc3\x89\xa9",
            b"a\xc3",
            b"x\xcf",
            b"\xe2\xb1",
            b"\xc3\xa9\xc3",
            b"\xf0\x90\x90",
            b"\xf0\x90\x90\xa8\xc3\xa9\xf0\x90\x90",
        ];
        let malformed = |re: &Regex, p: &str| -> usize {
            let pairs = re.capture_count() as usize + 1;
            let mut answered = 0;
            for s in broken {
                for at in 0..=s.len() {
                    let (st, found) = re.bt_attempt_raw(s, at, u32::MAX).unwrap();
                    let vm = vm_attempt(re, s, at, pairs).map(|o| o[..2].to_vec());
                    let ctx = format!("/{p}/ on {s:x?} at {at}");
                    match st {
                        0 => assert_eq!(vm, None, "{ctx}"),
                        1 => assert_eq!(vm, Some(found.unwrap()[..2].to_vec()), "{ctx}"),
                        3 => continue,
                        st => panic!("{ctx}: status {st}"),
                    }
                    answered += 1;
                }
            }
            answered
        };
        let (mut answered, mut wide) = (0, 0);
        let (mut searched, mut leaned, mut bad) = (0, 0, 0);
        for p in patterns {
            let re = Regex::new_tiered_up(p.as_bytes(), &opts(UTF | CASELESS, true)).unwrap();
            assert_eq!(made(&re, &EXEC, &subj), Some(true), "/{p}/");
            let (a, w) = attempts(&re, p);
            assert!(w > 0, "/{p}/: no wide match answered natively");
            answered += a;
            wide += w;
            let w = searches(&re, p);
            assert!(w > 0, "/{p}/: no wide match searched natively");
            searched += w;
            leaned += leans(&re, p);
            bad += malformed(&re, p);
            // With `PCRE2_MATCH_INVALID_UTF` the view's code is not made: the
            // program's own code, if any, bails at each wide character.
            let invalid = Regex::new_tiered_up(
                p.as_bytes(),
                &opts(UTF | CASELESS | cg_pcre2::options::MATCH_INVALID_UTF, true),
            )
            .unwrap();
            if made(&invalid, &EXEC, &subj) == Some(true) {
                assert_eq!(attempts(&invalid, p).1, 0, "/{p}/ with MATCH_INVALID_UTF");
            }
        }
        assert!(
            answered > 100 && wide > 10,
            "{answered} answered, {wide} wide"
        );
        assert!(
            searched >= 8 && leaned > 0 && bad > 0,
            "{searched} wide searches, {leaned} lean calls, {bad} invalid attempts answered"
        );
    }

    /// The bail class (#835) on the hardware: a UTF program's code, run
    /// past `vm::bt`'s check of the subject (`Regex::bt_attempt_raw`) with
    /// credit to spare, bails (status 3, the bail class's exit) where its attempt
    /// looks up a unit at or above 0x80 and nowhere else: each attempt
    /// below reads that unit first or not at all, so a wrong compare (its
    /// class or its condition) changes the answer. Over every start of
    /// subjects with such units, an attempt the code answers is the VM's.
    #[test]
    fn utf_code_bails_at_the_bail_class() {
        if !maps_bt() {
            return;
        }
        let cases: [(&[u8], &[u8], usize, Native); 18] = [
            // Narrow items (ASCII members only) fail at such a unit
            // instead (BT-narrow, #1936).
            (br"x|y", "\u{e9}".as_bytes(), 0, Native::NoMatch),
            (br"\W+", "\u{e9}".as_bytes(), 0, Native::Bail),
            // An ASCII-led program's skip steps over the character
            // (`btsim::ascii_led`): no attempt reads its units.
            (br"x", "\u{e9}".as_bytes(), 0, Native::NoMatch),
            (br"\w+", "\u{e9}".as_bytes(), 0, Native::NoMatch),
            (br"[^x]", "\u{e9}".as_bytes(), 0, Native::Bail),
            (b".", "\u{e9}".as_bytes(), 0, Native::Bail),
            (br"a\w+", "a\u{e9}".as_bytes(), 0, Native::Bail),
            (br"a\w+", "ab\u{e9}".as_bytes(), 0, Native::Bail),
            (b"a.", "a\u{20ac}b".as_bytes(), 0, Native::Bail),
            (br"\bab", "\u{e9}ab".as_bytes(), 2, Native::Bail),
            (b"(?m)ab$", "ab\u{e9}".as_bytes(), 0, Native::Bail),
            (br"a\w", "ab\u{e9}".as_bytes(), 0, Native::Match(0, 2)),
            (b"ab", "ab\u{e9}".as_bytes(), 0, Native::Match(0, 2)),
            // `.` reads the unit after the one it takes, the lead unit of
            // `€` here, and bails at it (#835, `btsim::peek_insns`).
            (b"a.", "ab\u{20ac}".as_bytes(), 0, Native::Bail),
            (b"ab", "ac\u{e9}".as_bytes(), 0, Native::NoMatch),
            (br"\bab", "x ab".as_bytes(), 2, Native::Match(2, 4)),
            // A start past a character of more than one unit: the code
            // reads none of its units, so the answer holds on a valid
            // subject (#835's spec bridge).
            (b"ab", "\u{e9}ab".as_bytes(), 2, Native::Match(2, 4)),
            (b"ab", "\u{e9}ac".as_bytes(), 2, Native::NoMatch),
        ];
        let n = cases.len();
        let mut ran = 0;
        for (p, s, at, want) in cases {
            let name = String::from_utf8_lossy(p).into_owned();
            // In a group, so layer 1 takes the program: a bare item's is
            // refused.
            let p = [&b"("[..], p, b")"].concat();
            let re = Regex::new_tiered_up(&p, &opts(UTF, true)).unwrap();
            if made(&re, &EXEC, &[b"ab".to_vec(), b"x ab".to_vec()]) != Some(true) {
                continue;
            }
            let (st, found) = re.bt_attempt_raw(s, at, u32::MAX).unwrap();
            let got = match (st, found) {
                (0, _) => Native::NoMatch,
                (1, Some(ov)) => Native::Match(ov[0], ov[1]),
                (3, _) => Native::Bail,
                (st, f) => panic!("/{name}/: status {st} {f:?}"),
            };
            assert_eq!(
                got,
                want,
                "/{name}/ on {:?} at {at}",
                String::from_utf8_lossy(s)
            );
            ran += 1;
        }
        // Where there is native code, every case ran: this module is built
        // for aarch64 and for x86-64 with the `x86-jit` feature (which
        // implies `jit`), and `maps_bt` held above.
        let native = cfg!(all(feature = "jit", not(miri)));
        assert_eq!(ran, if native { n } else { 0 }, "cases ran");
        // A search over several starts reads `B_AT` on a status 3: the first
        // start whose attempt reads a unit at or above 0x80, a start not yet
        // tried, with every start before it failing in the VM. A program with
        // no skip reads each next start's unit (`btsim::sread_insns`): under
        // `(?m)^` the attempt at 1 reads only unit 0, and the next start's
        // read of the `0xc3` at 2 bails there, so `B_AT` is 2.
        // The other programs have no skip (an ASCII-led one's steps over such
        // a unit, `btsim::ascii_led`).
        let mut searched = 0;
        for (p, s, hi, want_at) in [
            (&br"(x|ab)"[..], "yy\u{e9}ab".as_bytes(), 4, 2),
            (br"(a|\w+)=", "a \u{20ac}=".as_bytes(), 3, 2),
            (br"(?m)(^ab)", "xx\u{e9}ab".as_bytes(), 4, 2),
        ] {
            let re = Regex::new_tiered_up(p, &opts(UTF, true)).unwrap();
            if made(&re, &EXEC, &[b"ab".to_vec(), b"a=".to_vec()]) != Some(true) {
                continue;
            }
            let name = String::from_utf8_lossy(p);
            let (st, b_at, _) = re.bt_search_raw(s, 0, hi, u32::MAX).unwrap();
            assert_eq!((st, b_at), (3, want_at), "/{name}/ over 0..={hi}");
            let pairs = re.capture_count() as usize + 1;
            for q in 0..b_at {
                assert_eq!(vm_attempt(&re, s, q, pairs), None, "/{name}/ at {q}");
            }
            searched += 1;
        }
        assert_eq!(searched, if native { 3 } else { 0 }, "searches ran");
        // Every start of subjects with units at or above 0x80: an answer
        // is the VM's, and some attempts bail.
        let (mut answered, mut bailed) = (0, 0);
        for (p, subjects) in [
            (
                &br"(\w+)=(\d{2,4})"[..],
                &["k\u{e9}y=123", "key=1\u{20ac}3", "\u{e9}=12", "a=12\u{e9}"][..],
            ),
            (
                br"(a|ab)(c|bcd)(d*)",
                &["abcd\u{e9}", "\u{e9}acd", "ab\u{20ac}cd"],
            ),
            (br"(a.{0,3}?)b", &["a\u{e9}b", "axx\u{20ac}b", "ab\u{e9}"]),
            (
                br"(\w+) \1",
                &["\u{e9}t \u{e9}t", "ab ab\u{e9}", "x \u{20ac}"],
            ),
            (
                br"([^ ]+) \1",
                &["\u{e9}t \u{e9}t", "ab ab\u{e9}", "x \u{20ac}"],
            ),
        ] {
            let re = Regex::new_tiered_up(p, &opts(UTF, true)).unwrap();
            let subjects: Vec<Vec<u8>> = subjects.iter().map(|s| s.as_bytes().to_vec()).collect();
            if made(&re, &EXEC, &subjects) != Some(true) {
                continue;
            }
            let pairs = re.capture_count() as usize + 1;
            for s in &subjects {
                for at in (0..=s.len()).filter(|&at| at == s.len() || s[at] & 0xc0 != 0x80) {
                    let (st, found) = re.bt_attempt_raw(s, at, u32::MAX).unwrap();
                    match st {
                        0 | 1 => {
                            let got = found.map(|mut ov| {
                                ov.resize(2 * pairs, UNSET);
                                ov
                            });
                            assert_eq!(
                                got,
                                vm_attempt(&re, s, at, pairs),
                                "/{}/ on {:?} at {at}",
                                String::from_utf8_lossy(p),
                                String::from_utf8_lossy(s)
                            );
                            answered += 1;
                        }
                        3 => bailed += 1,
                        st => panic!("status {st}: credit to spare, so only the bail class bails"),
                    }
                }
            }
        }
        eprintln!("{ran} cases ran; answered {answered}, bailed {bailed}");
        if native {
            assert!(
                answered > 10 && bailed > 10,
                "answered {answered}, bailed {bailed}"
            );
        }
    }

    use super::Latin1;

    /// `\b` reads the pattern's own character tables (BT-WB): with tables
    /// `pcre2_maketables` builds for a Latin-1 locale where `-` is a letter
    /// too, every anchored attempt's native answer is the VM's, and every
    /// call from every start answers as with `PCRE2_NO_JIT`, as with the
    /// default tables.
    #[test]
    fn custom_tables_answer_as_the_vm() {
        if !maps_bt() {
            return;
        }
        let tables = std::sync::Arc::new(cg_pcre2::maketables::build(&Latin1));
        let subjects: Vec<Vec<u8>> = [
            &b"a-b _x"[..],
            b"x_y",
            b"\xe9a b",
            b"-\xd7-",
            b"__ ab",
            b"ab-cd_ef \xe9\xe9 \xe9",
            b"",
        ]
        .iter()
        .map(|s| s.to_vec())
        .collect();
        let (mut programs, mut answered, mut calls) = (0, 0, 0);
        for p in [
            &br"\b(\w+)\b"[..],
            br"(\w)\B",
            br"\B(.)\b",
            br"(\w+) \1\b",
            br"^(\w+)$",
        ] {
            for custom in [true, false] {
                let co = CompileOptions {
                    tables: custom.then(|| tables.clone()),
                    extra_options: cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
                    ..CompileOptions::default()
                };
                let re = Regex::new_tiered_up(p, &co).unwrap();
                assert_eq!(
                    made(&re, &EXEC, &subjects),
                    Some(true),
                    "{}",
                    String::from_utf8_lossy(p)
                );
                programs += 1;
                let plain = Regex::new_tiered_up(p, &co).unwrap();
                let pairs = re.capture_count() as usize + 1;
                let (mut st, mut st2) = (MatchState::default(), MatchState::default());
                for s in &subjects {
                    for at in 0..=s.len() {
                        let name = format!(
                            "{} (custom {custom}) on {s:?} at {at}",
                            String::from_utf8_lossy(p)
                        );
                        let want = vm_attempt(&re, s, at, pairs);
                        if let Some(got) = re.bt_attempt(s, at, u32::MAX) {
                            let got = got.map(|mut ov| {
                                ov.resize(2 * pairs, UNSET);
                                ov
                            });
                            assert_eq!(got, want, "{name}");
                            answered += 1;
                        }
                        let (mut a, mut b) = ([UNSET; 8], [UNSET; 8]);
                        let ra = re
                            .match_at(s, at, &MatchOptions::default(), &mut st, &mut a)
                            .map(|m| m.status);
                        let rb = plain
                            .match_at(s, at, &MatchOptions::with_options(NO_JIT), &mut st2, &mut b)
                            .map(|m| m.status);
                        assert_eq!((ra, a), (rb, b), "{name}");
                        calls += 1;
                    }
                }
            }
        }
        eprintln!(
            "custom tables: {programs} programs, {answered} attempts answered, {calls} calls"
        );
        assert!(
            answered > 100,
            "attempts answered: got = {answered}, wanted > 100"
        );
    }

    /// A mapper that refuses nothing but corrupts the backtracking code:
    /// each unit test's class compare names the next class (as a broken
    /// encoder might), which `check_bt_program` refuses.
    struct CorruptBt;

    impl cg_pcre2::linear::native::Mapper for CorruptBt {
        fn map(&self, code: &cg_pcre2::linear::native::Encoded) -> Option<super::NativeCode> {
            super::Mapper::map(&EXEC, code)
        }

        fn map_find(
            &self,
            code: &cg_pcre2::linear::native::EncodedFind,
        ) -> Option<super::NativeFindCode> {
            super::Mapper::map_find(&EXEC, code)
        }

        fn map_bt(
            &self,
            code: &cg_pcre2::linear::native::btcall::BtEncoded,
            prog: &cg_pcre2::vm::Program<u8>,
        ) -> Option<super::NativeBtCode> {
            let code = code.code();
            let mut bad = cg_pcre2::linear::native::btenc::BtCode {
                words: code.words.clone(),
                shape: code.shape,
                classes: code.classes.clone(),
                nclasses: code.nclasses,
                nsites: code.nsites,
                data: code.data.clone(),
                slots: code.slots,
                regs: code.regs,
                bail: code.bail,
                vlo: code.vlo,
                vspan: code.vspan,
                vlo2: code.vlo2,
                vspan2: code.vspan2,
                fold: code.fold.clone(),
            };
            let mut changed = false;
            for w in &mut bad.words {
                // `cmp w9, #imm` (class index or site id): the next one.
                if *w & 0xFFFC_03FF == 0x7100_013F {
                    *w = w.wrapping_add(1 << 10);
                    changed = true;
                }
            }
            if !changed {
                // `movz w0, #1` (the match exit) as `movz w0, #0`.
                for w in &mut bad.words {
                    if *w == 0x5280_0020 {
                        *w = 0x5280_0000;
                        changed = true;
                    }
                }
            }
            assert!(changed, "nothing to corrupt");
            Some(super::NativeBtCode::new(super::new_bt_map_checked(
                &bad, prog,
            )?))
        }
    }

    /// JS5 and JS8 for the backtracking code: code the checker refuses is
    /// never mapped (the pattern's code stays unmade), and the pattern
    /// answers every call as with no JIT. On x86-64 the corrupted words
    /// are aarch64 code, which `pages_new(.., false)` maps nowhere there,
    /// so the "never mapped" half holds whatever `check_bt_bytes` decides
    /// and only the JS8 fallback is evidence: x86-64 bytes have no
    /// checker to refuse them (their invariant is the verified emitter's,
    /// `btemit::encode_x64`), so there is no x86-64 refusal to test.
    #[test]
    fn refused_bt_code_falls_back() {
        if !maps_bt() {
            return;
        }
        let mut seed = 0x9E37_79B9_7F4A_7C15;
        let (mut refused, mut calls) = (0, 0);
        corpus(|p, o, subjects, name| {
            let co = opts(o, true);
            let Ok(probe) = Regex::new_tiered_up(p, &co) else {
                return;
            };
            if made(&probe, &EXEC, subjects) != Some(true) {
                return;
            }
            let re = Regex::new_tiered_up(p, &co).unwrap();
            let plain = Regex::new_tiered_up(p, &co).unwrap();
            assert_eq!(
                made(&re, &CorruptBt, subjects),
                Some(false),
                "{name}: corrupted code mapped"
            );
            refused += 1;
            let (mut st, mut st2) = (MatchState::default(), MatchState::default());
            for s in subjects {
                let at = (next(&mut seed) as usize) % (s.len() + 1);
                let (mut a, mut b) = ([UNSET; 32], [UNSET; 32]);
                let o = MatchOptions::default();
                let ra = re.match_at(s, at, &o, &mut st, &mut a).map(|m| m.status);
                let rb = plain
                    .match_at(s, at, &o, &mut st2, &mut b)
                    .map(|m| m.status);
                assert_eq!(
                    (ra, a),
                    (rb, b),
                    "{name} on {:?} at {at}",
                    String::from_utf8_lossy(s)
                );
                calls += 1;
            }
        });
        eprintln!("{refused} patterns refused, {calls} calls");
        assert!(
            refused >= 20,
            "patterns whose code was refused: got = {refused}, wanted >= 20"
        );
    }

    /// The corpus patterns that reach the VM as compiled (no
    /// `CG_PCRE2_EXTRA_NO_LINEAR`) and get native code (a list, not a test).
    #[test]
    #[ignore = "a list: run with --ignored --nocapture"]
    fn bt_patterns() {
        let mut k = 0;
        corpus(|p, o, subjects, name| {
            let Ok(re) = Regex::new_tiered_up(p, &opts(o, false)) else {
                return;
            };
            if made(&re, &EXEC, subjects) == Some(true) {
                eprintln!(
                    "BT\t{k}\t{name}\t{o:#x}\t{:?}\t{}",
                    String::from_utf8_lossy(p),
                    subjects.len()
                );
            }
            k += 1;
        });
        // The named bench rows (docs/jit.md section 3.11): none is a
        // program layer 1 encodes.
        let rows: [(&[u8], &[u8]); 7] = [
            (
                br"(?<=#include <)linux/[a-z_]+\.h>",
                b"#include <linux/module.h>",
            ),
            (br"(?<=status=)5\d\d\b", b"GET / status=503 ok"),
            (br"\b(\w+) \1\b", b"the the cat"),
            (br"\b(?:fail|failed|failure)\b", b"it failed here"),
            (
                br"^([a-zA-Z0-9._%+-]+)@([a-zA-Z0-9.-]+\.[a-zA-Z]{2,})$",
                b"a@b.co",
            ),
            (br"\*\*(.+?)\*\*", b"x **b** y"),
            (
                br"^/download/([\w.-]+)-(\d+\.\d+\.\d+)\.(tar\.gz|zip)$",
                b"/download/x-1.2.3.zip",
            ),
        ];
        for (p, s) in rows {
            let re = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
            eprintln!(
                "ROW\t{:?}\t{:?}",
                String::from_utf8_lossy(p),
                made(&re, &EXEC, &[s.to_vec()])
            );
        }
    }

    /// UTF patterns for [`bt_bench_utf`]: grep-style patterns under
    /// `PCRE2_UTF` over ASCII lines (native attempts) and over the same
    /// lines with a non-ASCII word (the VM runs every attempt).
    pub(crate) const BENCH_UTF: [(&str, &str); 6] = [
        (r"(\w+)=(\d+)", "level=info pid=4711 status=503 took=12ms"),
        (r"(linux/[a-z_]+\.h)>", "#include <linux/fs_dev.h> /* fs */"),
        (r"(\d++)(\w)", "2026-10-31 04:12:55 job 77 took 9s"),
        (r"(\S+)\s+(\S+)$", "GET /index.html HTTP/1.1 200"),
        (r"(err[a-z]*):", "kernel: usb 1-1: device error: retrying"),
        (r"([^,]*),([^,]*),", "alpha,beta,gamma,delta"),
    ];

    /// Instructions per call over [`BENCH_UTF`] pattern `BT_K` (a count, not
    /// a test): as [`bt_bench`], on its ASCII line, or with `BT_LINE=u` on
    /// the line with `caf\u{e9} ` in front; `BT_UTF=0` compiles without
    /// `PCRE2_UTF`. `BT_VM=1` adds `CG_PCRE2_EXTRA_NO_LINEAR` (every call
    /// reaches the VM).
    #[test]
    #[ignore = "a count: run with --release --ignored --nocapture"]
    fn bt_bench_utf() {
        let want: usize = std::env::var("BT_K").unwrap().parse().unwrap();
        let rounds: usize = std::env::var("BT_ROUNDS").map_or(20_000, |r| r.parse().unwrap());
        let jit = std::env::var("BT_ARM").is_ok_and(|a| a == "jit");
        let utf = !std::env::var("BT_UTF").is_ok_and(|u| u == "0");
        let (p, line) = BENCH_UTF[want];
        let s: Vec<u8> = if std::env::var("BT_LINE").is_ok_and(|l| l == "u") {
            format!("caf\u{e9} {line}").into_bytes()
        } else {
            line.as_bytes().to_vec()
        };
        let vm = std::env::var("BT_VM").is_ok_and(|v| v == "1");
        let re = Regex::new_tiered_up(p.as_bytes(), &opts(if utf { UTF } else { 0 }, vm)).unwrap();
        assert_eq!(
            made(&re, &EXEC, &[line.as_bytes().to_vec()]),
            Some(true),
            "{p}"
        );
        let mo = MatchOptions::with_options(if jit { 0 } else { NO_JIT });
        let mut st = MatchState::default();
        let mut ov = [UNSET; 32];
        let (mut calls, mut hits) = (0usize, 0usize);
        for _ in 0..rounds {
            for at in 0..=s.len() {
                if (0x80..0xc0).contains(&s.get(at).copied().unwrap_or(0)) {
                    continue;
                }
                let r = re.match_at(&s, at, &mo, &mut st, &mut ov);
                hits += usize::from(r.is_ok_and(|m| m.status == cg_pcre2::MatchStatus::Matched));
                calls += 1;
            }
        }
        eprintln!("BENCH\t{p}\tutf={utf}\tjit={jit}\tcalls={calls}\thits={hits}");
    }

    /// Backreference patterns for [`bt_bench_ref`] (BT3), each with a line:
    /// grep's log-row pattern without its `\b`s on a line with no doubled
    /// word and on one with `the the`, and `(a+)b\1`; with its `\b`s, the
    /// last row (BT-WB, which [`bt_bench_wb`] measures).
    pub(crate) const BENCH_REF: [(&str, u32, &str); 5] = [
        (
            r"(\w+) \1",
            0,
            "2026-10-31 04:12:55 kernel: usb 1-1: new device found ok",
        ),
        (r"(\w+) \1", 0, "error: retrying the the device now"),
        (r"(a+)b\1", 0, "xx aaab aaabaa aabaaa y"),
        (
            r"(\w+) \1",
            UTF,
            "2026-10-31 04:12:55 kernel: usb 1-1: new device found ok",
        ),
        (r"\b(\w+) \1\b", 0, "error: retrying the the device now"),
    ];

    /// Instructions per call over [`BENCH_REF`] pattern `BT_K` (a count, not a
    /// test): as [`bt_bench_utf`], a match call from every character start of
    /// its line, `BT_ROUNDS` times, with native attempts when `BT_ARM` is
    /// `jit` and `PCRE2_NO_JIT` otherwise.
    #[test]
    #[ignore = "a count: run with --release --ignored --nocapture"]
    fn bt_bench_ref() {
        let want: usize = std::env::var("BT_K").unwrap().parse().unwrap();
        let rounds: usize = std::env::var("BT_ROUNDS").map_or(20_000, |r| r.parse().unwrap());
        let jit = std::env::var("BT_ARM").is_ok_and(|a| a == "jit");
        let (p, o, line) = BENCH_REF[want];
        let s = line.as_bytes().to_vec();
        let re = Regex::new_tiered_up(p.as_bytes(), &opts(o, false)).unwrap();
        let native = made(&re, &EXEC, std::slice::from_ref(&s));
        let mo = MatchOptions::with_options(if jit { 0 } else { NO_JIT });
        let mut st = MatchState::default();
        let mut ov = [UNSET; 32];
        let (mut calls, mut hits) = (0usize, 0usize);
        for _ in 0..rounds {
            for at in 0..=s.len() {
                let r = re.match_at(&s, at, &mo, &mut st, &mut ov);
                hits += usize::from(r.is_ok_and(|m| m.status == cg_pcre2::MatchStatus::Matched));
                calls += 1;
            }
        }
        eprintln!("BENCH\t{p}\to={o:#x}\tcode={native:?}\tjit={jit}\tcalls={calls}\thits={hits}");
    }

    /// Anchor and word-boundary patterns for [`bt_bench_wb`] (BT-WB), each
    /// with its options, a line, and whether every call is forced onto the
    /// VM (`CG_PCRE2_EXTRA_NO_LINEAR`): grep's log row `\b(\w+) \1\b` on a
    /// line with no doubled word and on one with `the the`, `^\w+:` and
    /// `\bfoo\b` as compiled, an anchored router pattern, and the capturing
    /// forms of the two forced onto the VM.
    pub(crate) const BENCH_WB: [(&str, u32, &str, bool); 7] = [
        (
            r"\b(\w+) \1\b",
            0,
            "2026-10-31 04:12:55 kernel: usb 1-1: new device found ok",
            false,
        ),
        (
            r"\b(\w+) \1\b",
            0,
            "error: retrying the the device now",
            false,
        ),
        (r"^\w+:", 0, "kernel: usb 1-1: new device found ok", false),
        (r"\bfoo\b", 0, "a log line with foo in it, and food", false),
        (r"^/api/(\w+)/(\d+)$", 0, "/api/users/4711", false),
        (r"^(\w+):", 0, "kernel: usb 1-1: new device found ok", true),
        (r"\b(foo)\b", 0, "a log line with foo in it, and food", true),
    ];

    /// Instructions per call over [`BENCH_WB`] pattern `BT_K` (a count, not a
    /// test): as [`bt_bench_ref`], a match call from every start of its line,
    /// `BT_ROUNDS` times, with native attempts when `BT_ARM` is `jit` and
    /// `PCRE2_NO_JIT` otherwise. It prints whether the pattern got code.
    #[test]
    #[ignore = "a count: run with --release --ignored --nocapture"]
    fn bt_bench_wb() {
        let want: usize = std::env::var("BT_K").unwrap().parse().unwrap();
        let rounds: usize = std::env::var("BT_ROUNDS").map_or(20_000, |r| r.parse().unwrap());
        let jit = std::env::var("BT_ARM").is_ok_and(|a| a == "jit");
        let (p, o, line, vm) = BENCH_WB[want];
        let s = line.as_bytes().to_vec();
        let re = Regex::new_tiered_up(p.as_bytes(), &opts(o, vm)).unwrap();
        let native = made(&re, &EXEC, std::slice::from_ref(&s));
        let mo = MatchOptions::with_options(if jit { 0 } else { NO_JIT });
        let mut st = MatchState::default();
        let mut ov = [UNSET; 32];
        let (mut calls, mut hits) = (0usize, 0usize);
        for _ in 0..rounds {
            for at in 0..=s.len() {
                let r = re.match_at(&s, at, &mo, &mut st, &mut ov);
                hits += usize::from(r.is_ok_and(|m| m.status == cg_pcre2::MatchStatus::Matched));
                calls += 1;
            }
        }
        eprintln!("BENCH\t{p}\tvm={vm}\tcode={native:?}\tjit={jit}\tcalls={calls}\thits={hits}");
    }

    /// Instructions per call (a count, not a test): `BT_ROUNDS` rounds of
    /// match calls over pattern `BT_K`'s subjects (a [`bt_patterns`]
    /// index) from every start, with native attempts when `BT_ARM` is
    /// `jit` and with `PCRE2_NO_JIT` otherwise. Run each arm under
    /// `/usr/bin/time -l` and divide the instructions' difference by the
    /// calls printed.
    #[test]
    #[ignore = "a count: run with --release --ignored --nocapture"]
    fn bt_bench() {
        let want: usize = std::env::var("BT_K").unwrap().parse().unwrap();
        let rounds: usize = std::env::var("BT_ROUNDS").map_or(20_000, |r| r.parse().unwrap());
        let jit = std::env::var("BT_ARM").is_ok_and(|a| a == "jit");
        let mut k = 0;
        corpus(|p, o, subjects, name| {
            if k == want {
                let re = Regex::new_tiered_up(p, &opts(o, false)).unwrap();
                assert_eq!(made(&re, &EXEC, subjects), Some(true), "{name}");
                let mo = MatchOptions::with_options(if jit { 0 } else { NO_JIT });
                let mut st = MatchState::default();
                let mut ov = [UNSET; 32];
                let (mut calls, mut hits) = (0usize, 0usize);
                for _ in 0..rounds {
                    for s in subjects {
                        for at in 0..=s.len() {
                            let r = re.match_at(s, at, &mo, &mut st, &mut ov);
                            hits += usize::from(
                                r.is_ok_and(|m| m.status == cg_pcre2::MatchStatus::Matched),
                            );
                            calls += 1;
                        }
                    }
                }
                eprintln!("BENCH\t{name}\tjit={jit}\tcalls={calls}\thits={hits}");
            }
            k += 1;
        });
    }

    /// The words [`bench_line`] draws from.
    const BENCH_WORDS: [&str; 8] = [
        "alpha", "beta", "gamma", "delta", "request", "done", "value", "item",
    ];

    /// The patterns of [`bt_bench_lines`], each with the name of its lines.
    pub(crate) const BENCH_LINES: [(&str, &str); 10] = [
        ("kbar", r"(foo)\Kbar"),
        ("kalt", r"(foo)(\Kbar|baz)"),
        ("poss", r"(\d++)(\w)"),
        ("aposs", r"(a++)b"),
        ("kab", r"(a\Kb)"),
        ("wref", r"(\w+) \1"),
        ("abref", r"(a+)b\1"),
        ("bwref", r"\b(\w+) \1\b"),
        ("status", r"(?<=status=)5\d\d\b"),
        ("ufall", r"(foo)\Kbar"),
    ];

    /// A generated line of the kind `case` names: words around the text
    /// the pattern looks for, which some lines have and some do not.
    pub(crate) fn bench_line(case: &str, seed: &mut u64) -> String {
        let mut pick = |n: u64| (next(seed) % n) as usize;
        let words = |n: usize, pick: &mut dyn FnMut(u64) -> usize| {
            (0..n)
                .map(|_| BENCH_WORDS[pick(8)])
                .collect::<Vec<_>>()
                .join(" ")
        };
        match case {
            "kbar" => {
                let mid = if pick(4) == 0 {
                    " foobar "
                } else {
                    " foo bar "
                };
                format!("{}{mid}{}", words(4, &mut pick), words(3, &mut pick))
            }
            "kalt" => {
                let mid = [" foobar ", " foobaz ", " foo qux "][pick(3)];
                format!("{}{mid}{}", words(3, &mut pick), words(3, &mut pick))
            }
            "poss" => {
                let (n, tail) = (pick(100_000), ["x", "", "_k", " 42"][pick(4)]);
                let w = words(2, &mut pick);
                format!("id{n}{tail} {w} n={}", pick(1000))
            }
            "aposs" => {
                let w = words(2, &mut pick);
                let a = "a".repeat(1 + pick(12));
                let b = if pick(2) == 0 { "b" } else { "c" };
                format!("{w} {a}{b} banana {}", words(2, &mut pick))
            }
            "kab" => {
                let w = words(3, &mut pick);
                let tail = if pick(2) == 0 { " about" } else { "" };
                format!("{w} tab cab {}{tail}", words(2, &mut pick))
            }
            "wref" => {
                let x = BENCH_WORDS[pick(8)];
                let w = words(3, &mut pick);
                let mid = if pick(4) == 0 {
                    format!(" {x} {x} ")
                } else {
                    format!(" {x} ")
                };
                format!("{w}{mid}{}", words(3, &mut pick))
            }
            "bwref" => {
                let x = BENCH_WORDS[pick(8)];
                let w = words(3, &mut pick);
                let mid = if pick(4) == 0 {
                    format!(" {x} {x} ")
                } else {
                    format!(" {x} {x}s ")
                };
                format!("{w}{mid}{}", words(3, &mut pick))
            }
            "status" => {
                let w = words(2, &mut pick);
                let code = [200, 404, 500, 503, 302, 599][pick(6)];
                let z = if pick(2) == 0 { "" } else { "0" };
                format!(
                    "{w} status={code}{z} ms={} {}",
                    1 + pick(999),
                    words(2, &mut pick)
                )
            }
            _ => {
                let w = words(2, &mut pick);
                let (a, c) = ("a".repeat(1 + pick(6)), "a".repeat(pick(7)));
                format!("{w} {a}b{c} banana {}", words(2, &mut pick))
            }
        }
    }

    /// The 2000 lines of [`bt_bench_lines`] for `case`.
    pub(crate) fn bench_lines(case: &str) -> Vec<Vec<u8>> {
        let mut seed = 0x9e37_79b9_7f4a_7c15;
        (0..2000)
            .map(|_| bench_line(case, &mut seed).into_bytes())
            .collect()
    }

    /// Instructions per line (a count, not a test): [`BENCH_LINES`] case
    /// `BT_CASE` over 2000 generated lines, `BT_ROUNDS` times, each line
    /// matched once from its start and then from each match's end to the
    /// last match (as a caller's first match and its find-all loop do),
    /// with native attempts when `BT_ARM` is `jit` and `PCRE2_NO_JIT`
    /// otherwise.
    #[test]
    #[ignore = "a count: run with --release --ignored --nocapture"]
    fn bt_bench_lines() {
        let case = std::env::var("BT_CASE").unwrap();
        let rounds: usize = std::env::var("BT_ROUNDS").map_or(20, |r| r.parse().unwrap());
        let jit = std::env::var("BT_ARM").is_ok_and(|a| a == "jit");
        let p = BENCH_LINES.iter().find(|(c, _)| *c == case).unwrap().1;
        let lines = bench_lines(&case);
        let re = Regex::new_tiered_up(p.as_bytes(), &opts(0, false)).unwrap();
        let native = made(&re, &EXEC, &lines);
        let mo = MatchOptions::with_options(if jit { 0 } else { NO_JIT });
        let mut st = MatchState::default();
        let mut ov = [UNSET; 32];
        let (mut calls, mut hits) = (0usize, 0usize);
        for _ in 0..rounds {
            for s in &lines {
                let _ = re.match_at(s, 0, &mo, &mut st, &mut ov);
                calls += 1;
                let mut at = 0;
                while at <= s.len() {
                    let r = re.match_at(s, at, &mo, &mut st, &mut ov);
                    calls += 1;
                    if !r.is_ok_and(|m| m.status == cg_pcre2::MatchStatus::Matched) {
                        break;
                    }
                    hits += 1;
                    at = ov[1].max(at + 1);
                }
            }
        }
        eprintln!("BENCH\t{case}\t{p}\tcode={native:?}\tjit={jit}\tcalls={calls}\thits={hits}");
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
mod corpus_tests {
    use cg_pcre2::Regex;
    use cg_pcre2::options::{CASELESS, CompileOptions, DOTALL, EXTENDED, MULTILINE, UTF};

    use super::EXEC;

    /// S-jit-1, checked over upstream's testinput 1, 2, 4 and 5 (the
    /// options modelled): every one-pass pattern's native code answers as
    /// its table at every start of every subject.
    #[test]
    fn native_code_answers_as_the_table_on_testinput() {
        let mut checked = (0usize, 0usize);
        for file in [1, 2, 4, 5] {
            let tf = cg_pcre2_testdata::load(file).unwrap();
            for block in &tf.blocks {
                let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                    continue;
                };
                let mut options = 0;
                let mut modelled = true;
                for m in mods {
                    let bit = match m.name {
                        "caseless" => CASELESS,
                        "multiline" => MULTILINE,
                        "dotall" => DOTALL,
                        "extended" => EXTENDED,
                        "utf" => UTF,
                        _ => {
                            modelled = false;
                            0
                        }
                    };
                    if m.off {
                        options &= !bit;
                    } else {
                        options |= bit;
                    }
                }
                if !modelled {
                    continue;
                }
                let Ok(re) = Regex::new_tiered_up(pattern, &CompileOptions::with_options(options))
                else {
                    continue;
                };
                let utf = options & UTF != 0;
                let mut any = false;
                for s in block
                    .subjects
                    .iter()
                    .filter_map(|s| s.parsed.as_ref().ok()?.encode(utf).ok())
                {
                    match cg_pcre2::linear::native::check_native(&re, &EXEC, &s) {
                        Ok(Some(n)) => {
                            any = true;
                            checked.1 += n;
                        }
                        Ok(None) => break,
                        Err(e) => panic!("testinput{file}:{}: {e}", block.line),
                    }
                }
                checked.0 += usize::from(any);
            }
        }
        assert!(
            checked.0 > 100 && checked.1 > 2_000,
            "patterns and searches: {checked:?}"
        );
    }
}

/// JS3 and JF1 on x86-64, run: the x86-64 code of every corpus program
/// answers as the program (S-jit-2-x64 and the call's premises, checked).
#[cfg(all(test, not(miri), target_arch = "x86_64", target_os = "linux"))]
mod x64_tests {
    // Generated subject lengths and indexes are small.
    #![allow(clippy::cast_possible_truncation)]
    // The helpers below are test code.
    #![allow(clippy::unwrap_used)]

    use cg_pcre2::Regex;
    use cg_pcre2::linear::native::{
        Encoded, EncodedFind, Native, NativeFind, SLOTS, WIDE, check_x64, check_x64_find,
        x64_programs,
    };
    use cg_pcre2::options::{CASELESS, CompileOptions, DOTALL, EXTENDED, MULTILINE, UTF};

    use super::{new_xcode, new_xfind_code};

    /// `code`'s x86-64 bytes mapped at its program's width, as `Exec::map`
    /// maps them with the `x86-jit` feature.
    fn map_x64(code: &Encoded) -> Option<Box<dyn Native>> {
        if code.prog().width() <= SLOTS {
            Some(Box::new(new_xcode::<SLOTS>(code)?))
        } else {
            Some(Box::new(new_xcode::<WIDE>(code)?))
        }
    }

    /// [`map_x64`] for find code, as `Exec::map_find` maps it.
    fn map_find_x64(code: &EncodedFind) -> Option<Box<dyn NativeFind>> {
        if code.prog().width() <= SLOTS {
            Some(Box::new(new_xfind_code::<SLOTS>(code)?))
        } else {
            Some(Box::new(new_xfind_code::<WIDE>(code)?))
        }
    }

    /// `cg-pcre2`'s corpus PHP shapes (`linear::native::tests::PHP`), with a
    /// subject each.
    const PHP: [(&[u8], u32, &[u8]); 8] = [
        (
            br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
            MULTILINE,
            b"1.2.3.4 - - [01/Oct/2026:01:02:03 +0000] \"GET /a HTTP/1.1\" 200 512 \"-\"\nx\n5.6.7.8 - - [x] \"P /b c\" 404 1\n",
        ),
        (
            br"\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}",
            0,
            b"a {{ user|upper }} b {{x}} {{ y| }} {{z }}",
        ),
        (
            br"(\s+|[{}()\[\];,=>.$-])",
            0,
            b"function f($a, $b) {\n  $a = $b->c[1] + 2;\n}",
        ),
        (
            br"\[([^\]]+)\]\(([^)]+)\)",
            0,
            b"see [a link](http://x/y) and [b](c d) [e]f",
        ),
        (
            br"^## (.*)$",
            MULTILINE,
            b"# t\n## head one\n\n## two\nx ## no\n",
        ),
        (
            br"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$",
            0,
            b"https://www.example.org:8080/p/q?x=1",
        ),
        (
            br"^([0-9a-f]{8})-([0-9a-f]{4})-([0-9a-f]{4})-([0-9a-f]{4})-([0-9a-f]{12})$",
            CASELESS,
            b"123e4567-e89b-12d3-a456-426614174000",
        ),
        (br"\b(\w+)\B(x)", 0, b"a bx boxx b_x y"),
    ];

    /// `cg-pcre2`'s corpus (`linear::native::tests::corpus`): the PHP shapes
    /// and upstream's testinput 1, 2, 4 and 5 with the options modelled,
    /// each pattern with its subjects of at most 200 units.
    fn corpus(mut each: impl FnMut(&Regex, &[Vec<u8>], &str)) {
        for (p, o, s) in PHP {
            let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
            each(&re, &[s.to_vec()], &String::from_utf8_lossy(p));
        }
        for file in [1, 2, 4, 5] {
            let tf = cg_pcre2_testdata::load(file).unwrap();
            for block in &tf.blocks {
                let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                    continue;
                };
                let mut options = 0;
                let mut modelled = true;
                for m in mods {
                    let bit = match m.name {
                        "caseless" => CASELESS,
                        "multiline" => MULTILINE,
                        "dotall" => DOTALL,
                        "extended" => EXTENDED,
                        "utf" => UTF,
                        _ => {
                            modelled = false;
                            0
                        }
                    };
                    if m.off {
                        options &= !bit;
                    } else {
                        options |= bit;
                    }
                }
                if !modelled {
                    continue;
                }
                let Ok(re) = Regex::new_tiered_up(pattern, &CompileOptions::with_options(options))
                else {
                    continue;
                };
                let utf = options & UTF != 0;
                let subjects: Vec<Vec<u8>> = block
                    .subjects
                    .iter()
                    .filter_map(|s| s.parsed.as_ref().ok()?.encode(utf).ok())
                    .filter(|s| s.len() <= 200)
                    .collect();
                each(&re, &subjects, &format!("testinput{file}:{}", block.line));
            }
        }
    }

    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    /// The subjects a program is run on: the corpus's first three, cut to
    /// 64 units, then six of up to 48 units (three vector steps) made of a
    /// unit of each of the program's classes, the corpus subjects' units
    /// and a newline.
    fn subjects(classes: &[u8; 256], corpus: &[Vec<u8>], seed: &mut u64) -> Vec<Vec<u8>> {
        let mut reps: Vec<u8> = Vec::new();
        for b in 0..=255u8 {
            if !(0..b).any(|a| classes[usize::from(a)] == classes[usize::from(b)]) {
                reps.push(b);
            }
        }
        reps.extend(corpus.iter().flatten());
        reps.push(b'\n');
        let mut out: Vec<Vec<u8>> = corpus
            .iter()
            .take(3)
            .map(|s| s[..s.len().min(64)].to_vec())
            .collect();
        for _ in 0..6 {
            let n = (next(seed) as usize) % 49;
            out.push(
                (0..n)
                    .map(|_| reps[(next(seed) as usize) % reps.len()])
                    .collect(),
            );
        }
        out
    }

    /// Every corpus program's x86-64 code (`Encoded::x64_bytes`), mapped
    /// as the C API maps it, answers as the program at every start of
    /// each of its subjects, the end and the slots (`check_x64`), and its
    /// find code answers as the leftmost match by tries
    /// (`check_x64_find`). Without BMI1 nothing is mapped, and the search
    /// falls back to the VM.
    #[test]
    fn x64_code_answers_as_the_program_on_the_corpus() {
        let bmi1 = std::arch::is_x86_feature_detected!("bmi1");
        let mut seed = 0x2545_F491_4F6C_DD1D;
        let (mut progs, mut finds, mut starts, mut resumes) = (0usize, 0usize, 0usize, 0usize);
        corpus(|re, corpus, name| {
            for (kind, code, find) in x64_programs(re) {
                let ss = subjects(&code.prog().classes, corpus, &mut seed);
                let Some(native) = map_x64(&code) else {
                    assert!(!bmi1, "{name} {kind}: x86-64 code not mapped");
                    continue;
                };
                for s in &ss {
                    starts += check_x64(&code, &*native, s)
                        .unwrap_or_else(|e| panic!("{name} {kind}: {e}"));
                }
                progs += 1;
                let Some(find) = find else { continue };
                let native = map_find_x64(&find)
                    .unwrap_or_else(|| panic!("{name} {kind}: x86-64 find code not mapped"));
                for s in &ss {
                    let (n, r) = check_x64_find(&find, &*native, s)
                        .unwrap_or_else(|e| panic!("{name} {kind} find: {e}"));
                    starts += n;
                    resumes += r;
                }
                finds += 1;
            }
        });
        eprintln!(
            "x86-64 code: {progs} programs, {finds} find programs, {starts} starts, {resumes} resumes"
        );
        if bmi1 {
            assert!(
                progs > 200 && finds > 200,
                "programs and find programs: {progs}, {finds}"
            );
        } else {
            assert_eq!(progs, 0, "mapped without BMI1");
        }
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
mod dense_tests {
    // Generated subject lengths and indexes are small.
    #![allow(clippy::cast_possible_truncation)]

    use cg_pcre2::Regex;
    use cg_pcre2::options::{CASELESS, CompileOptions, MULTILINE};

    use super::EXEC;

    /// The dense DFA's native code (DN1): the code of its lowered forward
    /// tables answers as their walks and their programs at every start
    /// of random subjects, for Varnish's, HAProxy's and GNU grep's shapes and
    /// the looks the tables know.
    #[test]
    fn native_code_answers_as_the_dense_tables() {
        const PATTERNS: [(&[u8], u32); 12] = [
            (br"^/api/v1/users/[0-9]+$", 0),
            (br"^/api/v1/users/[0-9]+/[a-z]+/[0-9]+$", 0),
            (br"(?i)^/users/[a-z0-9-]+$", 0),
            (br"^/admin/users(/[0-9]+)?$", 0),
            (br"EXPORT_SYMBOL(_GPL)?\(\w+\)", 0),
            (br"(bot|crawler|spider)", CASELESS),
            (br"\.(css|js|png)", 0),
            (br"a\n?$", 0),
            (br"\bfoo\b", 0),
            (br"^line$", MULTILINE),
            (br"x*", 0),
            (br"[^\n]*\n", 0),
        ];
        let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut native = 0;
        for (p, o) in PATTERNS {
            let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
            let mut units: Vec<u8> = p.to_vec();
            units.extend_from_slice(b" \n_-aAxz09/.\0");
            let mut any = false;
            for _ in 0..300 {
                let n = (next() as usize) % 40;
                let s: Vec<u8> = (0..n)
                    .map(|_| units[(next() as usize) % units.len()])
                    .collect();
                match cg_pcre2::linear::native::check_native_dense(&re, &EXEC, &s) {
                    Ok(Some(_)) => any = true,
                    Ok(None) => break,
                    Err(e) => panic!("{}: {e}", String::from_utf8_lossy(p)),
                }
            }
            native += usize::from(any);
        }
        assert!(native >= 10, "patterns with native code: {native}");
    }
}

#[cfg(test)]
mod property_class_tests {
    // Generated subject indexes are small.
    #![allow(clippy::cast_possible_truncation)]

    use cg_pcre2::MatchState;
    use cg_pcre2::Regex;
    use cg_pcre2::options::{
        ANCHORED, CG_PCRE2_EXTRA_NO_LINEAR, CompileOptions, MatchOptions, UNSET, UTF,
    };

    use super::EXEC;

    /// Group 0 of a UTF search at `at`, anchored or not.
    fn group0(re: &Regex, s: &[u8], at: usize, options: u32) -> (bool, [usize; 2]) {
        let mut ov = [UNSET; 2];
        let r = re.match_at(
            s,
            at,
            &MatchOptions::with_options(options),
            &mut MatchState::new(),
            &mut ov,
        );
        (r.is_ok(), ov)
    }

    /// Unicode property classes and code point ranges, whose unanchored
    /// dense DFA no search can walk (DN1 statement 5) or can (anchored, or
    /// behind a run start), answer after `pcre2_jit_compile` as without it
    /// and as the VM (`CG_PCRE2_EXTRA_NO_LINEAR`), at every code point
    /// boundary of subjects from Latin, Greek, Cyrillic, Han, Hebrew,
    /// Devanagari and combining marks, anchored and not. Each pattern serves every search from one
    /// compile, as a PHP caller's does, so the searches past the first
    /// take the engine the first one chose.
    #[test]
    fn property_classes_answer_as_the_vm() {
        const PATTERNS: [&[u8]; 29] = [
            br"\p{Lu}+x",
            br"\p{M}+x",
            br"\p{Mn}+x",
            br"\p{Lo}+x",
            br"\p{Lu}+",
            br"\p{L}+",
            br"\p{N}+",
            br"\p{P}",
            br"[\p{Greek}\p{Han}]+x",
            br"\P{Lu}+x",
            br"\p{Lu}",
            br"^\p{Lu}+x",
            br"x\p{Greek}+",
            br"\p{Ll}\p{Lu}",
            br"(\p{Lu}+)x",
            br"(?i)\p{Lu}+x",
            br"\p{Lu}+x$",
            br"(?m)^\p{Lu}+",
            br"\b\p{Lu}+",
            br"\p{Lu}*",
            br"\p{Mn}+",
            br"\p{Lu}+X",
            br"[^\p{Lu}\s]+x",
            br"\p{Han}+",
            br"\p{Greek}+x|word",
            br"\p{Lu}{2,}x?",
            // Ranges whose dense DFAs fit the build's budget (#1325).
            br"^[\x{80}-\x{7ff}]+x",
            br"x[\x{370}-\x{3ff}]+",
            br"[A-Z\x{c0}-\x{7ff}]+x",
        ];
        const PIECES: [&str; 22] = [
            "e\u{301}",
            "a\u{308}\u{323}",
            "\u{393}\u{394}\u{39b}",
            "\u{410}\u{411}\u{416}",
            "\u{4e2d}\u{6587}\u{5b57}",
            "\u{3042}\u{3044}",
            "word",
            "x",
            "na\u{303}x",
            "\u{c9}COLE",
            "\u{5d0}\u{5d1}x",
            "\u{93a}\u{93c}x",
            "\u{1e9e}X",
            "plain text",
            " ",
            "\u{393}x",
            "\u{c9}x",
            "AB\nCx",
            "\u{1d400}x",
            "\u{416}\u{301}x",
            "1\u{663}x",
            "\u{4e2d}x",
        ];
        let mut subjects: Vec<String> = PIECES.iter().map(|p| (*p).to_string()).collect();
        for a in PIECES {
            for b in PIECES.iter().step_by(3) {
                subjects.push(format!("{a}{b}"));
            }
        }
        let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
        for _ in 0..100 {
            let mut s = String::new();
            for _ in 0..12 {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                s.push_str(PIECES[(seed % PIECES.len() as u64) as usize]);
                s.push(' ');
            }
            subjects.push(s);
        }
        let mut searches = 0;
        for p in PATTERNS {
            let name = String::from_utf8_lossy(p);
            let jit = Regex::new_tiered_up(p, &CompileOptions::with_options(UTF)).unwrap();
            jit.jit_compile(&EXEC);
            let plain = Regex::new_tiered_up(p, &CompileOptions::with_options(UTF)).unwrap();
            let vm = Regex::new_tiered_up(
                p,
                &CompileOptions {
                    options: UTF,
                    extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
                    ..CompileOptions::default()
                },
            )
            .unwrap();
            for s in &subjects {
                let starts = s.char_indices().map(|(i, _)| i).chain([s.len()]);
                for at in starts {
                    for o in [0, ANCHORED] {
                        let want = group0(&vm, s.as_bytes(), at, o);
                        assert_eq!(
                            group0(&plain, s.as_bytes(), at, o),
                            want,
                            "{name} on {s:?} at {at}, options {o:#x}: no JIT"
                        );
                        assert_eq!(
                            group0(&jit, s.as_bytes(), at, o),
                            want,
                            "{name} on {s:?} at {at}, options {o:#x}: JIT"
                        );
                        searches += 1;
                    }
                }
            }
        }
        assert!(
            searches > 100_000,
            "searches: got = {searches}, wanted > 100000"
        );
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
mod dense_jit_tests {
    // Generated subject lengths and indexes are small.
    #![allow(clippy::cast_possible_truncation)]

    use std::time::Instant;

    use cg_pcre2::MatchState;
    use cg_pcre2::Regex;
    use cg_pcre2::options::{ANCHORED, CASELESS, CompileOptions, MULTILINE, MatchOptions, UNSET};

    use super::EXEC;

    const PATTERNS: [(&[u8], u32); 10] = [
        (br"^/api/v1/users/[0-9]+$", 0),
        (br"^/api/v1/users/[0-9]+/[a-z]+/[0-9]+$", 0),
        (br"(?i)^/users/[a-z0-9-]+$", 0),
        (br"^/admin/users(/[0-9]+)?$", 0),
        (br"(bot|crawler|spider)", CASELESS),
        (br"\.(css|js|png)", 0),
        (br"a\n?$", 0),
        (br"^line$", MULTILINE),
        (br"^a+b", 0),
        (br"x*", 0),
    ];

    fn search(re: &Regex, s: &[u8], at: usize) -> (Option<cg_pcre2::MatchOutcome>, [usize; 2]) {
        search_with(re, s, at, 0)
    }

    /// [`search`] with the match option bits `options`.
    fn search_with(
        re: &Regex,
        s: &[u8],
        at: usize,
        options: u32,
    ) -> (Option<cg_pcre2::MatchOutcome>, [usize; 2]) {
        let mut ov = [UNSET; 2];
        let r = re
            .match_at(
                s,
                at,
                &MatchOptions::with_options(options),
                &mut MatchState::new(),
                &mut ov,
            )
            .ok();
        (r, ov)
    }

    /// Subjects a tail `$` matches before the final newline, and the same
    /// without it: the native code's slot 0 is what moves the end back
    /// (`Walk::of_native`).
    const TAILS: [&[u8]; 4] = [
        b"/api/v1/users/12\n",
        b"/api/v1/users/12",
        b"/users/a-1\n",
        b"/users/a-1",
    ];

    /// [`dense_native_code_answers_as_the_walk`] on subjects whose match takes
    /// a tail `$`'s newline, unanchored and anchored (`dense_native[1]`).
    #[test]
    fn dense_native_code_takes_the_tail() {
        // What the linear engine builds on the first calls, before TIER's window.
        cg_pcre2::linear::tier_off_for_tests();
        for (p, o) in PATTERNS {
            let co = CompileOptions::with_options(o);
            let jit = Regex::new_tiered_up(p, &co).unwrap();
            jit.jit_compile(&EXEC);
            cg_pcre2::linear::native::make_dense_next(&jit);
            let walk = Regex::new_tiered_up(p, &co).unwrap();
            for s in TAILS {
                for at in 0..=s.len() {
                    assert_eq!(
                        search(&jit, s, at),
                        search(&walk, s, at),
                        "{} on {:?} at {at}",
                        String::from_utf8_lossy(p),
                        String::from_utf8_lossy(s)
                    );
                }
            }
        }
        // The search that makes the code answers by its walk (`run_dense`),
        // so each case below makes the code with a first search, checks it
        // was made, and reads the answer from the second, the native code's.
        let native = |p: &[u8], s: &[u8], options: u32| {
            let jit = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
            jit.jit_compile(&EXEC);
            cg_pcre2::linear::native::make_dense_next(&jit);
            let walked = search_with(&jit, s, 0, options);
            let k = usize::from(options & ANCHORED != 0);
            assert!(
                cg_pcre2::linear::native::dense_made(&jit)[k],
                "{}: no code for program {k}",
                String::from_utf8_lossy(p)
            );
            let r = search_with(&jit, s, 0, options);
            let walk = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
            assert_eq!(r, search_with(&walk, s, 0, options));
            assert_eq!(r, walked);
            r.1
        };
        assert_eq!(
            native(br"^/api/v1/users/[0-9]+$", b"/api/v1/users/12\n", 0),
            [0, 16]
        );
        assert_eq!(
            native(br"(?i)^/users/[a-z0-9-]+$", b"/users/a-1\n", 0),
            [0, 10]
        );
        // An anchored call runs the anchored program (`dense_native[1]`)
        // through `run_dense`, and its match takes the tail.
        assert_eq!(native(br"a\n?$", b"a\n", ANCHORED), [0, 2]);
        assert_eq!(native(br"a\n?$", b"ab\n", ANCHORED), [UNSET, UNSET]);
        assert_eq!(native(br"a$", b"a\n", ANCHORED), [0, 1]);
    }

    /// A search for group 0 after `pcre2_jit_compile` (the dense DFA's native
    /// code from 0, DN1) answers as one without it, at every start of random
    /// subjects.
    #[test]
    fn dense_native_code_answers_as_the_walk() {
        // What the linear engine builds on the first calls, before TIER's window.
        cg_pcre2::linear::tier_off_for_tests();
        let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut made = 0;
        for (p, o) in PATTERNS {
            let co = CompileOptions::with_options(o);
            let jit = Regex::new_tiered_up(p, &co).unwrap();
            jit.jit_compile(&EXEC);
            cg_pcre2::linear::native::make_dense_next(&jit);
            let walk = Regex::new_tiered_up(p, &co).unwrap();
            let mut units: Vec<u8> = p.to_vec();
            units.extend_from_slice(b" \n_-aAxz09/.\0");
            for _ in 0..300 {
                let n = (next() as usize) % 40;
                let s: Vec<u8> = (0..n)
                    .map(|_| units[(next() as usize) % units.len()])
                    .collect();
                for at in 0..=s.len() {
                    assert_eq!(
                        search(&jit, &s, at),
                        search(&walk, &s, at),
                        "{} on {:?} at {at}",
                        String::from_utf8_lossy(p),
                        String::from_utf8_lossy(&s)
                    );
                }
            }
            made += cg_pcre2::linear::native::dense_made(&jit)
                .iter()
                .filter(|&&m| m)
                .count();
        }
        // The programs these searches made, as many as when the first search
        // made them: `^a+b`'s unanchored one.
        assert_eq!(made, 1);
    }

    /// [`dense_native_code_answers_as_the_walk`] for anchored searches
    /// (`dense_native[1]`) from every start, which run the anchored code
    /// wherever their walk starts in the entry it was lowered from, a search
    /// from 0's (`Dense::native_start`, #1337): from any start for a
    /// pattern whose anchored entries do not depend on the unit before the
    /// start, only from 0 for one whose do (`^`, `\b`, a multiline `^`).
    #[test]
    fn anchored_dense_code_answers_as_the_walk_from_every_start() {
        cg_pcre2::linear::tier_off_for_tests();
        let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut made = Vec::new();
        for (p, o) in PATTERNS {
            let co = CompileOptions::with_options(o);
            let jit = Regex::new_tiered_up(p, &co).unwrap();
            jit.jit_compile(&EXEC);
            cg_pcre2::linear::native::make_dense_next(&jit);
            let walk = Regex::new_tiered_up(p, &co).unwrap();
            let mut units: Vec<u8> = p.to_vec();
            units.extend_from_slice(b" \n_-aAxz09/.\0");
            for _ in 0..300 {
                let n = (next() as usize) % 40;
                let s: Vec<u8> = (0..n)
                    .map(|_| units[(next() as usize) % units.len()])
                    .collect();
                for at in 0..=s.len() {
                    assert_eq!(
                        search_with(&jit, &s, at, ANCHORED),
                        search_with(&walk, &s, at, ANCHORED),
                        "{} on {:?} at {at}, anchored",
                        String::from_utf8_lossy(p),
                        String::from_utf8_lossy(&s)
                    );
                }
            }
            if cg_pcre2::linear::native::dense_made(&jit)[1] {
                made.push(String::from_utf8_lossy(p).into_owned());
            }
        }
        // Each pattern's anchored code: `^a+b`'s serves only searches from
        // 0, the others' searches from every start.
        assert_eq!(
            made,
            [
                r"(bot|crawler|spider)",
                r"\.(css|js|png)",
                r"a\n?$",
                r"^a+b",
                r"x*"
            ]
        );
    }

    /// Time per group-0 call with and without `pcre2_jit_compile` (`cargo test
    /// --release -p cg-pcre2-capi -- --ignored dense_jit_speed --nocapture`).
    #[test]
    #[ignore = "a measurement: run with --release --ignored --nocapture"]
    fn dense_jit_speed() {
        let cases: [(&[u8], &[u8]); 4] = [
            (br"^/api/v1/orders/[0-9]+$", b"/api/v1/orders/12345"),
            (br"^/api/v1/orders/[0-9]+$", b"/api/v1/users/12345"),
            (br"(?i)^/users/[a-z0-9-]+$", b"/users/some-user-name-123"),
            (
                br"^/api/v1/orders/[0-9]+/[a-z]+/[0-9]+$",
                b"/api/v1/orders/12345/items/678",
            ),
        ];
        for (p, s) in cases {
            let co = CompileOptions::default();
            let jit = Regex::new_tiered_up(p, &co).unwrap();
            assert!(jit.jit_compile(&EXEC) || true);
            cg_pcre2::linear::native::make_dense_next(&jit);
            let walk = Regex::new_tiered_up(p, &co).unwrap();
            let mut t = [0f64; 2];
            let n = 500_000;
            for round in 0..3 {
                for (i, re) in [&jit, &walk].into_iter().enumerate() {
                    let start = Instant::now();
                    for _ in 0..n {
                        std::hint::black_box(search(re, std::hint::black_box(s), 0));
                    }
                    if round > 0 {
                        t[i] += start.elapsed().as_nanos() as f64 / n as f64 / 2.0;
                    }
                }
            }
            eprintln!(
                "{:>44} {:>3}B jit {:6.1} ns  walk {:6.1} ns  {:.3}x",
                String::from_utf8_lossy(p),
                s.len(),
                t[0],
                t[1],
                t[1] / t[0]
            );
        }
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
mod bench {
    use std::time::Instant;

    use cg_pcre2::Regex;
    use cg_pcre2::options::{CompileOptions, MULTILINE, MatchOptions, UNSET};
    use cg_pcre2::{MatchState, MatchStatus};

    use super::EXEC;

    /// Every match of `re` in `s`, from the start: the calls made.
    fn all(re: &Regex, s: &[u8], st: &mut MatchState, ov: &mut [usize]) -> usize {
        let o = MatchOptions::default();
        let (mut at, mut n) = (0, 0);
        while at <= s.len() {
            n += 1;
            ov.fill(UNSET);
            match re.match_at(s, at, &o, st, ov) {
                Ok(m) if m.status == MatchStatus::Matched => {
                    at = if ov[1] > ov[0] { ov[1] } else { ov[0] + 1 }
                }
                _ => break,
            }
        }
        n
    }

    /// Nanoseconds per call, the table's and the native code's, for the PHP
    /// shapes (logparse anchored per line; the others over their subject).
    #[test]
    #[ignore = "a benchmark: run with --release --ignored --nocapture"]
    fn bench_native() {
        let line = b"1.2.3.4 - - [01/Oct/2026:01:02:03 +0000] \"GET /some/longer/path?x=1 HTTP/1.1\" 200 51234 \"-\"\n";
        let cases: [(&str, &[u8], u32, Vec<u8>); 6] = [
            ("logparse", br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#, MULTILINE, line.repeat(200)),
            ("template", br"\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}", 0, b"Dear {{ user|upper }}, your order {{order}} of {{ count }} items ships {{when|date}}. ".repeat(100)),
            ("markdown", br"\[([^\]]+)\]\(([^)]+)\)", 0, b"see [a link](http://x/y/z) and [another one](https://example.org/a/b?c=d) then text ".repeat(100)),
            ("url", br"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$", 0, b"https://www.example.org:8080/some/long/path/to/a/resource?x=1&y=2".to_vec()),
            ("tokenize", br"(\s+|[{}()\[\];,=>.$-])", 0, b"function f($a, $b) {\n  $a = $b->c[1] + 2;\n  return $a;\n}\n".repeat(50)),
            // The fixed cost of a call: an anchored pattern whose first unit fails.
            ("url-miss", br"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$", 0, b"https:/x".to_vec()),
        ];
        let only = std::env::var("BENCH_ONLY").ok();
        let iters: Option<usize> = std::env::var("BENCH_ITERS")
            .ok()
            .and_then(|v| v.parse().ok());
        let use_jit = std::env::var("BENCH_JIT").is_ok_and(|v| v == "1");
        for (name, p, o, s) in cases {
            if only.as_deref().is_some_and(|o| o != name) {
                continue;
            }
            if let Some(iters) = iters {
                // For instruction counts (`/usr/bin/time -l`, `perf stat`) against a run with 0.
                let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
                if use_jit {
                    assert!(re.jit_compile(&EXEC));
                }
                let mut st = MatchState::new();
                let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
                let mut n = 0;
                for _ in 0..iters {
                    n += all(&re, &s, &mut st, &mut ov);
                }
                println!("{name} calls {n}");
                continue;
            }
            let table = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
            let native = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
            let jit = native.jit_compile(&EXEC);
            let mut st = MatchState::new();
            let mut ov = vec![UNSET; 2 * (table.capture_count() as usize + 1)];
            assert_eq!(
                all(&table, &s, &mut st, &mut ov),
                all(&native, &s, &mut st, &mut ov)
            );
            let mut best = [f64::MAX; 2];
            for _ in 0..30 {
                for (b, re) in best.iter_mut().zip([&table, &native]) {
                    let t = Instant::now();
                    let mut n = 0;
                    while t.elapsed().as_micros() < 5000 {
                        n += all(re, &s, &mut st, &mut ov);
                    }
                    *b = b.min(t.elapsed().as_nanos() as f64 / n as f64);
                }
            }
            println!(
                "{name:<10} jit={jit:<5} table {:>8.1} ns/call  native {:>8.1} ns/call  {:.2}x",
                best[0],
                best[1],
                best[0] / best[1]
            );
        }
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
mod cosim_tests {
    //! Co-simulation of S-jit-2's vector-scan model (`cg_pcre2::linear::native::lanes`):
    //! each form the encoder's vector scan emits, run on this machine over
    //! random lanes, against the model's computed function.

    // Lanes are bytes, and the counts are small.
    #![allow(clippy::cast_possible_truncation)]

    use core::arch::asm;

    use cg_pcre2::linear::native::CODE_DATA;
    use cg_pcre2::linear::native::check::{Cond, Insn, decode, enc_exec};
    use cg_pcre2::linear::native::lanes::{
        clz, cmh16, le64_16, lew16, logic16, rbit, shrn16, sub16, umaxv16,
    };
    use cg_pcre2::linear::native::scalar::step_x;

    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    /// Random lanes, often 0 or all ones (a mask's values) or near each
    /// other (a range's edges).
    fn lanes(seed: &mut u64) -> [u8; 16] {
        let mut v = [0u8; 16];
        let base = next(seed) as u8;
        for l in &mut v {
            let r = next(seed);
            *l = match r % 4 {
                0 => (r >> 8) as u8,
                1 => 0,
                2 => 0xFF,
                _ => base.wrapping_add((r >> 8) as u8 % 3),
            };
        }
        v
    }

    fn hw_sub(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
        let mut r = [0u8; 16];
        // SAFETY: reads `a` and `b` and writes `r` (16 bytes each), and
        // writes only the vector registers it names.
        unsafe {
            asm!(
                "ldr q0, [{a}]", "ldr q22, [{b}]", "sub v1.16b, v0.16b, v22.16b", "str q1, [{r}]",
                a = in(reg) a.as_ptr(), b = in(reg) b.as_ptr(), r = in(reg) r.as_mut_ptr(),
                out("v0") _, out("v1") _, out("v22") _, options(nostack),
            );
        }
        r
    }

    fn hw_cmhs(x: &[u8; 16], y: &[u8; 16]) -> [u8; 16] {
        let mut r = [0u8; 16];
        // SAFETY: as `hw_sub`.
        unsafe {
            asm!(
                "ldr q17, [{x}]", "ldr q1, [{y}]", "cmhs v4.16b, v17.16b, v1.16b", "str q4, [{r}]",
                x = in(reg) x.as_ptr(), y = in(reg) y.as_ptr(), r = in(reg) r.as_mut_ptr(),
                out("v1") _, out("v4") _, out("v17") _, options(nostack),
            );
        }
        r
    }

    fn hw_cmhi(x: &[u8; 16], y: &[u8; 16]) -> [u8; 16] {
        let mut r = [0u8; 16];
        // SAFETY: as `hw_sub`.
        unsafe {
            asm!(
                "ldr q1, [{x}]", "ldr q23, [{y}]", "cmhi v1.16b, v1.16b, v23.16b", "str q1, [{r}]",
                x = in(reg) x.as_ptr(), y = in(reg) y.as_ptr(), r = in(reg) r.as_mut_ptr(),
                out("v1") _, out("v23") _, options(nostack),
            );
        }
        r
    }

    fn hw_logic(a: &[u8; 16], b: &[u8; 16], and: bool) -> [u8; 16] {
        let mut r = [0u8; 16];
        if and {
            // SAFETY: as `hw_sub`.
            unsafe {
                asm!(
                    "ldr q4, [{a}]", "ldr q1, [{b}]", "and v4.16b, v4.16b, v1.16b", "str q4, [{r}]",
                    a = in(reg) a.as_ptr(), b = in(reg) b.as_ptr(), r = in(reg) r.as_mut_ptr(),
                    out("v1") _, out("v4") _, options(nostack),
                );
            }
        } else {
            // SAFETY: as `hw_sub`.
            unsafe {
                asm!(
                    "ldr q4, [{a}]", "ldr q1, [{b}]", "orr v4.16b, v4.16b, v1.16b", "str q4, [{r}]",
                    a = in(reg) a.as_ptr(), b = in(reg) b.as_ptr(), r = in(reg) r.as_mut_ptr(),
                    out("v1") _, out("v4") _, options(nostack),
                );
            }
        }
        r
    }

    /// `umaxv b5` over v5 holding `junk` first (the model zeroes the rest).
    fn hw_umaxv(s: &[u8; 16], junk: &[u8; 16]) -> [u8; 16] {
        let mut r = [0u8; 16];
        // SAFETY: as `hw_sub`.
        unsafe {
            asm!(
                "ldr q4, [{s}]", "ldr q5, [{j}]", "umaxv b5, v4.16b", "str q5, [{r}]",
                s = in(reg) s.as_ptr(), j = in(reg) junk.as_ptr(), r = in(reg) r.as_mut_ptr(),
                out("v4") _, out("v5") _, options(nostack),
            );
        }
        r
    }

    /// `shrn v5.8b` over v5 holding `junk` first.
    fn hw_shrn(s: &[u8; 16], junk: &[u8; 16]) -> [u8; 16] {
        let mut r = [0u8; 16];
        // SAFETY: as `hw_sub`.
        unsafe {
            asm!(
                "ldr q4, [{s}]", "ldr q5, [{j}]", "shrn v5.8b, v4.8h, #4", "str q5, [{r}]",
                s = in(reg) s.as_ptr(), j = in(reg) junk.as_ptr(), r = in(reg) r.as_mut_ptr(),
                out("v4") _, out("v5") _, options(nostack),
            );
        }
        r
    }

    fn hw_fmov_w(s: &[u8; 16]) -> u64 {
        let o: u64;
        // SAFETY: reads `s`; writes only v5, x10 and `o`.
        unsafe {
            asm!(
                "mov x10, #-1", "ldr q5, [{s}]", "fmov w10, s5", "mov {o}, x10",
                s = in(reg) s.as_ptr(), o = out(reg) o, out("v5") _, out("x10") _, options(nostack),
            );
        }
        o
    }

    fn hw_fmov_x(s: &[u8; 16]) -> u64 {
        let o: u64;
        // SAFETY: as `hw_fmov_w`.
        unsafe {
            asm!(
                "ldr q5, [{s}]", "fmov x10, d5", "mov {o}, x10",
                s = in(reg) s.as_ptr(), o = out(reg) o, out("v5") _, out("x10") _, options(nostack),
            );
        }
        o
    }

    fn hw_rbit(x: u64) -> u64 {
        let o: u64;
        // SAFETY: registers only.
        unsafe {
            asm!("mov x10, {i}", "rbit x10, x10", "mov {o}, x10", i = in(reg) x, o = out(reg) o, out("x10") _, options(nomem, nostack));
        }
        o
    }

    fn hw_clz(x: u64) -> u64 {
        let o: u64;
        // SAFETY: registers only.
        unsafe {
            asm!("mov x10, {i}", "clz x10, x10", "mov {o}, x10", i = in(reg) x, o = out(reg) o, out("x10") _, options(nomem, nostack));
        }
        o
    }

    /// `ldr q0, [x0, x2]` and `ldr q16, [x7, #16 * (16 + u)]`: the 16 bytes
    /// at the address (the model's loads).
    fn hw_loads(s: &[u8], at: usize) -> ([u8; 16], [u8; 16]) {
        let (mut a, mut b) = ([0u8; 16], [0u8; 16]);
        assert!(at + 16 <= s.len());
        // SAFETY: reads 16 bytes of `s` at `at` (in bounds, asserted) and 16
        // bytes of the word table at 256 + 16 * 37 (in bounds); writes `a`
        // and `b`.
        unsafe {
            asm!(
                "ldr q0, [x0, x2]", "ldr q16, [x7, #848]", "str q0, [{a}]", "str q16, [{b}]",
                in("x0") s.as_ptr(), in("x2") at, in("x7") CODE_DATA.0.as_ptr(),
                a = in(reg) a.as_mut_ptr(), b = in(reg) b.as_mut_ptr(),
                out("v0") _, out("v16") _, options(nostack),
            );
        }
        (a, b)
    }

    /// The backtracking profile's `ldp q16, q17, [x5, #256]` and `ldp q18, q19,
    /// [x5, #288]` (`btsim::vregs_b`): v16 to v19 are the 64 bytes past the
    /// class map's first 256, in order.
    #[test]
    fn the_model_s_vk_load_is_the_hardware_s() {
        let mut seed = 0x3C6E_F372_FE94_F82Bu64;
        for _ in 0..1000 {
            let mut cls = [0u8; 512];
            for b in cls.iter_mut() {
                *b = next(&mut seed) as u8;
            }
            let (mut a, mut b) = ([0u8; 16], [0u8; 16]);
            // SAFETY: reads 32 bytes of `cls` at 256 (in bounds); writes `a`
            // and `b`.
            unsafe {
                asm!(
                    "ldp q16, q17, [x5, #256]", "str q16, [{a}]", "str q17, [{b}]",
                    in("x5") cls.as_ptr(), a = in(reg) a.as_mut_ptr(), b = in(reg) b.as_mut_ptr(),
                    out("v16") _, out("v17") _, options(nostack),
                );
            }
            assert_eq!(a[..], cls[256..272]);
            assert_eq!(b[..], cls[272..288]);
            let (mut c, mut d) = ([0u8; 16], [0u8; 16]);
            // SAFETY: reads 32 bytes of `cls` at 288 (in bounds); writes `c`
            // and `d`.
            unsafe {
                asm!(
                    "ldp q18, q19, [x5, #288]", "str q18, [{c}]", "str q19, [{d}]",
                    in("x5") cls.as_ptr(), c = in(reg) c.as_mut_ptr(), d = in(reg) d.as_mut_ptr(),
                    out("v18") _, out("v19") _, options(nostack),
                );
            }
            assert_eq!(c[..], cls[288..304]);
            assert_eq!(d[..], cls[304..320]);
        }
    }

    /// S-jit-2's vector-scan forms: the hardware's results are the model's
    /// over 20000 random lane states each.
    #[test]
    fn the_model_s_lanes_are_the_hardware_s() {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..20000 {
            let (a, b, j) = (lanes(&mut seed), lanes(&mut seed), lanes(&mut seed));
            assert_eq!(hw_sub(&a, &b).to_vec(), sub16(&a, &b), "sub {a:?} {b:?}");
            assert_eq!(
                hw_cmhs(&a, &b).to_vec(),
                cmh16(&a, &b, false),
                "cmhs {a:?} {b:?}"
            );
            assert_eq!(
                hw_cmhi(&a, &b).to_vec(),
                cmh16(&a, &b, true),
                "cmhi {a:?} {b:?}"
            );
            assert_eq!(
                hw_logic(&a, &b, false).to_vec(),
                logic16(&a, &b, false),
                "orr"
            );
            assert_eq!(
                hw_logic(&a, &b, true).to_vec(),
                logic16(&a, &b, true),
                "and"
            );
            assert_eq!(hw_umaxv(&a, &j).to_vec(), umaxv16(&a), "umaxv {a:?}");
            assert_eq!(hw_shrn(&a, &j).to_vec(), shrn16(&a), "shrn {a:?}");
            assert_eq!(hw_fmov_w(&a), u64::from(lew16(&a)), "fmov w {a:?}");
            assert_eq!(hw_fmov_x(&a), le64_16(&a), "fmov x {a:?}");
            let x = match next(&mut seed) % 4 {
                0 => 0,
                1 => next(&mut seed) >> (next(&mut seed) % 64),
                2 => next(&mut seed) << (next(&mut seed) % 64),
                _ => next(&mut seed),
            };
            assert_eq!(hw_rbit(x), rbit(x), "rbit {x:#x}");
            assert_eq!(hw_clz(x), u64::from(clz(x)), "clz {x:#x}");
        }
        let s: Vec<u8> = (0..64u8).map(|b| b.wrapping_mul(37)).collect();
        for at in 0..48 {
            let (a, b) = hw_loads(&s, at);
            assert_eq!(a[..], s[at..at + 16], "ldr q0 at {at}");
            assert_eq!(b, [37u8; 16], "ldr q16, the word table's unit 37");
        }
    }
    /// Runs `$ins` with x0 to x13 loaded from `regs` and stored back.
    macro_rules! hw {
        ($regs:expr, $($ins:expr),+) => {{
            let regs: &mut [u64; 14] = $regs;
            // SAFETY: x0 to x13 are loaded from and stored back to `regs`
            // (112 bytes); the forms run read memory only where the caller
            // points x0, x3, x4, x5 and x7 (its own buffers, indexes in
            // bounds) and write only the 8-byte slots x3 and x4 point at.
            unsafe {
                asm!(
                    "ldp x0, x1, [{p}]", "ldp x2, x3, [{p}, #16]", "ldp x4, x5, [{p}, #32]",
                    "ldp x6, x7, [{p}, #48]", "ldp x8, x9, [{p}, #64]", "ldp x10, x11, [{p}, #80]", "ldp x12, x13, [{p}, #96]",
                    $($ins),+,
                    "stp x0, x1, [{p}]", "stp x2, x3, [{p}, #16]", "stp x4, x5, [{p}, #32]",
                    "stp x6, x7, [{p}, #48]", "stp x8, x9, [{p}, #64]", "stp x10, x11, [{p}, #80]", "stp x12, x13, [{p}, #96]",
                    p = in(reg) regs.as_mut_ptr(),
                    out("x0") _, out("x1") _, out("x2") _, out("x3") _, out("x4") _, out("x5") _,
                    out("x6") _, out("x7") _, out("x8") _, out("x9") _, out("x10") _, out("x11") _,
                    out("x12") _, out("x13") _,
                    options(nostack),
                );
            }
        }};
    }

    /// Runs `$ins`, then a `$br` to a label: x8 is 1 when it is taken.
    macro_rules! hw_taken {
        ($regs:expr, $ins:expr, $br:literal) => {{
            hw!(
                $regs,
                $ins,
                $br,
                "mov x8, #0",
                "b 2f",
                "1:",
                "mov x8, #1",
                "2:"
            );
            $regs[8] == 1
        }};
    }

    /// Every condition `b.cond` tests, in [`taken_all`]'s order.
    const CONDS: [Cond; 6] = [Cond::Eq, Cond::Ne, Cond::Hs, Cond::Lo, Cond::Hi, Cond::Ls];

    /// Runs `$ins` from `$regs` once for each of [`CONDS`], then that
    /// condition's `b.cond`: whether each is taken.
    macro_rules! taken_all {
        ($regs:expr, $ins:expr) => {{
            let r: [u64; 14] = $regs;
            let (mut eq, mut ne, mut hs, mut lo, mut hi, mut ls) = (r, r, r, r, r, r);
            [
                hw_taken!(&mut eq, $ins, "b.eq 1f"),
                hw_taken!(&mut ne, $ins, "b.ne 1f"),
                hw_taken!(&mut hs, $ins, "b.hs 1f"),
                hw_taken!(&mut lo, $ins, "b.lo 1f"),
                hw_taken!(&mut hi, $ins, "b.hi 1f"),
                hw_taken!(&mut ls, $ins, "b.ls 1f"),
            ]
        }};
    }

    /// The `b` word with the offset field `$field`, run on the hardware
    /// as that word (`.inst`), not as a label the assembler resolves: the
    /// word, and how many words on it lands, over a forward field of `$k`
    /// words (`$km1` is `$k - 1`). Every word from the one after the `b` to
    /// 4 past its target adds 1 to x9, so landing `j` words on leaves
    /// `k + 4 - j` in x9.
    macro_rules! hw_b_fwd {
        ($k:literal, $km1:literal) => {{
            const W: u32 = 0x1400_0000 | $k;
            let n: u64;
            // SAFETY: writes only x9; every word the `b` can land on is a
            // word of this block.
            unsafe {
                asm!(
                    "mov x9, #0", ".inst {w}",
                    concat!(".rept ", $km1), "add x9, x9, #1", ".endr",
                    ".rept 4", "add x9, x9, #1", ".endr",
                    w = const W, out("x9") n, options(nostack, nomem),
                );
            }
            (W, $k + 4 - n)
        }};
    }

    /// As [`hw_b_fwd`] for a backward field of `$k` words (the 26-bit
    /// field `2^26 - k`): the word, and how many words back it lands. From
    /// 4 words before its target to the word before the `b`, every word
    /// adds 1 to x9 but the last, a `b` past the block, so landing `j`
    /// words back leaves `j - 1` in x9.
    macro_rules! hw_b_back {
        ($k:literal, $km1:literal) => {{
            const W: u32 = 0x1400_0000 | (0x400_0000 - $k);
            let n: u64;
            // SAFETY: writes only x9; every word the `b` can land on is a
            // word of this block, and each leaves it.
            unsafe {
                asm!(
                    "mov x9, #0", "b 2f",
                    ".rept 4", "add x9, x9, #1", ".endr",
                    concat!(".rept ", $km1), "add x9, x9, #1", ".endr",
                    "b 3f",
                    "2:", ".inst {w}",
                    "3:",
                    w = const W, out("x9") n, options(nostack, nomem),
                );
            }
            (W, n + 1)
        }};
    }

    /// The model's next word after `b` with the offset field `imm`, from
    /// word 100.
    fn model_b(imm: u32) -> Option<i64> {
        let x = vec![0u64; 32];
        step_x(Insn::B { imm }, &x, 0, 0, 100, 0).map(|s| s.3 - 100)
    }

    /// S-jit-2's `b` and `ret`. A `b` word the hardware runs lands where
    /// the model says for that word's own offset field (`decode`d from it,
    /// the field two's complement), forward and back; a `ret` goes to x30
    /// and moves no register, where the model's run stops with the
    /// registers as they are (x0 the answer).
    #[test]
    fn the_model_s_b_and_ret_are_the_hardware_s() {
        for (fwd, (word, hw)) in [
            (true, hw_b_fwd!(1, 0)),
            (true, hw_b_fwd!(2, 1)),
            (true, hw_b_fwd!(3, 2)),
            (true, hw_b_fwd!(7, 6)),
            (true, hw_b_fwd!(64, 63)),
            (true, hw_b_fwd!(1000, 999)),
            (false, hw_b_back!(1, 0)),
            (false, hw_b_back!(2, 1)),
            (false, hw_b_back!(5, 4)),
            (false, hw_b_back!(64, 63)),
            (false, hw_b_back!(1000, 999)),
        ] {
            let Some(Insn::B { imm }) = decode(word) else {
                panic!("{word:#010x} is not a b");
            };
            assert_eq!(enc_exec(Insn::B { imm }), word, "b's encoding");
            let model = model_b(imm);
            assert_eq!(
                model.map(i64::unsigned_abs),
                Some(hw),
                "{word:#010x}: the model's distance against the hardware's"
            );
            assert_eq!(
                model.is_some_and(|d| d > 0),
                fwd,
                "{word:#010x}: the model's direction"
            );
        }
        let mut seed = 0x6A09_E667_F3BC_C908u64;
        for _ in 0..1000 {
            let r0 = regs(&mut seed);
            let mut r = r0;
            // SAFETY: x0 to x13 are loaded from and stored back to `r`
            // (112 bytes); the `ret` goes to the label `adr` put in x30,
            // which is declared clobbered, and the words it skips would
            // write x0.
            unsafe {
                asm!(
                    "ldp x0, x1, [{p}]", "ldp x2, x3, [{p}, #16]", "ldp x4, x5, [{p}, #32]",
                    "ldp x6, x7, [{p}, #48]", "ldp x8, x9, [{p}, #64]", "ldp x10, x11, [{p}, #80]", "ldp x12, x13, [{p}, #96]",
                    "adr x30, 1f", "ret", "mvn x0, x0", "mvn x0, x0", "mvn x0, x0",
                    "1:",
                    "stp x0, x1, [{p}]", "stp x2, x3, [{p}, #16]", "stp x4, x5, [{p}, #32]",
                    "stp x6, x7, [{p}, #48]", "stp x8, x9, [{p}, #64]", "stp x10, x11, [{p}, #80]", "stp x12, x13, [{p}, #96]",
                    p = in(reg) r.as_mut_ptr(),
                    out("x0") _, out("x1") _, out("x2") _, out("x3") _, out("x4") _, out("x5") _,
                    out("x6") _, out("x7") _, out("x8") _, out("x9") _, out("x10") _, out("x11") _,
                    out("x12") _, out("x13") _, out("x30") _,
                    options(nostack),
                );
            }
            assert_eq!(r, r0, "ret moves no register");
            let mut x = vec![0u64; 32];
            x[..14].copy_from_slice(&r0);
            assert!(
                step_x(Insn::Ret, &x, 0, 0, 100, 0).is_none(),
                "the model's run stops at ret"
            );
        }
    }

    /// The model's step of `i` from `regs` (a load reading `v`): the
    /// registers after, and whether a branch two words on is taken.
    fn model(i: Insn, regs: &[u64; 14], fa: u64, fb: u64, v: u64) -> ([u64; 14], u64, u64, bool) {
        let mut x = vec![0u64; 32];
        x[..14].copy_from_slice(regs);
        let Some((y, a, b, next)) = step_x(i, &x, fa, fb, 100, v) else {
            // `ret`: no step (no form here is one).
            return (*regs, fa, fb, false);
        };
        let mut r = [0u64; 14];
        r.copy_from_slice(&y[..14]);
        (r, a, b, next == 102)
    }

    /// The model's verdict on `cmp` (`c` the compare), then `b.cond`.
    fn model_taken(c: Insn, cond: Cond, regs: &[u64; 14]) -> bool {
        let (r, a, b, _) = model(c, regs, 0, 0, 0);
        model(Insn::BCond { cond, imm: 2 }, &r, a, b, 0).3
    }

    /// Random registers: x1 a length and x2 a position near it, the rest
    /// any 64 bits (w registers' upper halves included).
    fn regs(seed: &mut u64) -> [u64; 14] {
        let mut r = [0u64; 14];
        for v in &mut r {
            *v = next(seed);
        }
        if next(seed) & 1 == 0 {
            r[1] = next(seed) % 1000;
            r[2] = (r[1] + next(seed) % 5).saturating_sub(2);
        }
        if next(seed) & 3 == 0 {
            r[10] = next(seed) % 32;
        }
        r
    }

    /// S-jit-2's scalar forms: the hardware's registers and branches are
    /// the model's ([`step_x`]) over 20000 random register states each.
    #[test]
    fn the_model_s_scalar_forms_are_the_hardware_s() {
        let mut seed = 0x2545_F491_4F6C_DD1Du64;
        let subj: Vec<u8> = (0..1024u32)
            .map(|b| (b.wrapping_mul(2_654_435_761) >> 13) as u8)
            .collect();
        let table: Vec<u8> = (0..256u32).map(|b| (b * 7 + 3) as u8).collect();
        let wtab: Vec<u8> = (0..256u32).map(|b| (b * 13 + 5) as u8).collect();
        for _ in 0..20000 {
            let r0 = regs(&mut seed);
            macro_rules! same {
                ($i:expr, $v:expr, $($ins:literal),+) => {{
                    let mut r = r0;
                    hw!(&mut r, $($ins),+);
                    let (m, _, _, _) = model($i, &r0, 0, 0, $v);
                    assert_eq!(r, m, "{:?} from {r0:x?}", $i);
                }};
            }
            same!(Insn::AddX2, 0, "add x2, x2, #1");
            same!(Insn::AddX2By16, 0, "add x2, x2, #16");
            same!(Insn::AddX2Lsr, 0, "add x2, x2, x10, lsr #2");
            same!(Insn::SubX2 { t: 10 }, 0, "sub x10, x2, #1");
            same!(Insn::SubX2 { t: 11 }, 0, "sub x11, x2, #1");
            same!(Insn::SubLen, 0, "sub x10, x1, x2");
            same!(Insn::Movz { t: 8, imm: 1 }, 0, "movz w8, #1");
            same!(Insn::Movz { t: 10, imm: 0 }, 0, "movz w10, #0");
            same!(Insn::Movz { t: 11, imm: 1 }, 0, "movz w11, #1");
            same!(Insn::MovX0X6, 0, "mov x0, x6");
            same!(Insn::MovX6X2, 0, "mov x6, x2");
            same!(Insn::Bti, 0, "bti c");
            // The find program's forms (JF1).
            same!(Insn::MovX12X2, 0, "mov x12, x2");
            same!(Insn::MovX2X12, 0, "mov x2, x12");
            same!(Insn::MovzW13 { imm: 4 }, 0, "movz w13, #4");
            same!(Insn::MovzW13 { imm: 15 }, 0, "movz w13, #15");
            {
                // `sub w13, w13, #1` from x13 small, zero in its low half, or
                // any 64 bits.
                let mut r1 = r0;
                match next(&mut seed) % 3 {
                    0 => r1[13] = next(&mut seed) % 16,
                    1 => r1[13] &= !0xFFFF_FFFF,
                    _ => {}
                }
                let mut r = r1;
                hw!(&mut r, "sub w13, w13, #1");
                let (m, _, _, _) = model(Insn::SubW13, &r1, 0, 0, 0);
                assert_eq!(r, m, "sub w13 from {r1:x?}");
            }
            for cond in [Cond::Eq, Cond::Ne, Cond::Hs, Cond::Lo, Cond::Hi, Cond::Ls] {
                // `cmn x6, #1`, x6 all ones half the time.
                let mut r = r0;
                if next(&mut seed) & 1 == 0 {
                    r[6] = u64::MAX;
                }
                let r1 = r;
                let hw = match cond {
                    Cond::Eq => hw_taken!(&mut r, "cmn x6, #1", "b.eq 1f"),
                    Cond::Ne => hw_taken!(&mut r, "cmn x6, #1", "b.ne 1f"),
                    Cond::Hs => hw_taken!(&mut r, "cmn x6, #1", "b.hs 1f"),
                    Cond::Lo => hw_taken!(&mut r, "cmn x6, #1", "b.lo 1f"),
                    Cond::Hi => hw_taken!(&mut r, "cmn x6, #1", "b.hi 1f"),
                    Cond::Ls => hw_taken!(&mut r, "cmn x6, #1", "b.ls 1f"),
                };
                assert_eq!(
                    hw,
                    model_taken(Insn::CmnX6, cond, &r1),
                    "cmn x6, #1; b.{cond:?} from {r1:x?}"
                );
            }
            for nz in [false, true] {
                let mut r = r0;
                if next(&mut seed) & 1 == 0 {
                    r[13] &= !0xFFFF_FFFF;
                }
                let r1 = r;
                let hw = if nz {
                    hw_taken!(&mut r, "mov x9, x9", "cbnz w13, 1f")
                } else {
                    hw_taken!(&mut r, "mov x9, x9", "cbz w13, 1f")
                };
                assert_eq!(
                    hw,
                    model(Insn::CbW { r: 13, nz, imm: 2 }, &r1, 0, 0, 0).3,
                    "cb{nz} w13"
                );
            }
            // Each compare under every condition, w10 equal to w11 in the
            // low 32 bits half the time.
            let mut r1 = r0;
            if next(&mut seed) & 1 == 0 {
                r1[10] = (r1[10] & !0xFFFF_FFFF) | (r1[11] & 0xFFFF_FFFF);
            }
            for (c, hw) in [
                (Insn::CmpX2X1, taken_all!(r1, "cmp x2, x1")),
                (Insn::CmpW10W11, taken_all!(r1, "cmp w10, w11")),
                (Insn::CmpX10_16, taken_all!(r1, "cmp x10, #16")),
            ] {
                for (cond, hw) in CONDS.into_iter().zip(hw) {
                    assert_eq!(
                        hw,
                        model_taken(c, cond, &r1),
                        "{c:?}; b.{cond:?} from {r1:x?}"
                    );
                }
            }
            // The compare with an immediate: w9 against class numbers and range
            // bounds, w10 against the newline; half the time equal in the low
            // 32 bits, the upper ones random.
            macro_rules! cmp_imm {
                ($n:literal, $($imm:literal),+) => {$({
                    let mut r = r0;
                    if next(&mut seed) & 1 == 0 {
                        r[$n] = (r[$n] & !0xFFFF_FFFF) | $imm;
                    }
                    let hw = taken_all!(r, concat!("cmp w", $n, ", #", $imm));
                    for (cond, hw) in CONDS.into_iter().zip(hw) {
                        assert_eq!(
                            hw,
                            model_taken(Insn::CmpImm { n: $n, imm: $imm }, cond, &r),
                            "{}; b.{cond:?}",
                            concat!("cmp w", $n, ", #", $imm)
                        );
                    }
                })+};
            }
            cmp_imm!(9, 0, 1, 2, 7, 13, 64, 127, 128, 200, 255);
            cmp_imm!(10, 10, 13, 0, 255);
            for (nz, r_) in [(false, 8u32), (true, 8), (false, 10), (true, 10)] {
                let mut r = r0;
                if next(&mut seed) & 1 == 0 {
                    r[r_ as usize] &= !0xFFFF_FFFF;
                }
                let r1 = r;
                let hw = match (nz, r_) {
                    (false, 8) => hw_taken!(&mut r, "mov x9, x9", "cbz w8, 1f"),
                    (true, 8) => hw_taken!(&mut r, "mov x9, x9", "cbnz w8, 1f"),
                    (false, _) => hw_taken!(&mut r, "mov x9, x9", "cbz w10, 1f"),
                    (true, _) => hw_taken!(&mut r, "mov x9, x9", "cbnz w10, 1f"),
                };
                assert_eq!(
                    hw,
                    model(Insn::CbW { r: r_, nz, imm: 2 }, &r1, 0, 0, 0).3,
                    "cb{nz} w{r_}"
                );
            }
            for nz in [false, true] {
                let mut r = r0;
                if next(&mut seed) & 1 == 0 {
                    r[2] = 0;
                }
                let r1 = r;
                let hw = if nz {
                    hw_taken!(&mut r, "mov x9, x9", "cbnz x2, 1f")
                } else {
                    hw_taken!(&mut r, "mov x9, x9", "cbz x2, 1f")
                };
                assert_eq!(
                    hw,
                    model(Insn::CbX2 { nz, imm: 2 }, &r1, 0, 0, 0).3,
                    "cb{nz} x2"
                );
            }
            // The vector scan's any test on the packed mask: x10 zero, zero
            // in its low 32 bits only (where `cbnz w10` would differ), or
            // as drawn.
            for nz in [false, true] {
                let mut r = r0;
                match next(&mut seed) % 3 {
                    0 => r[10] = 0,
                    1 => r[10] &= !0xFFFF_FFFF,
                    _ => {}
                }
                let r1 = r;
                let hw = if nz {
                    hw_taken!(&mut r, "mov x9, x9", "cbnz x10, 1f")
                } else {
                    hw_taken!(&mut r, "mov x9, x9", "cbz x10, 1f")
                };
                assert_eq!(
                    hw,
                    model(Insn::CbX { r: 10, nz, imm: 2 }, &r1, 0, 0, 0).3,
                    "cb{nz} x10"
                );
            }
            // Loads: the unit, the table entries, the path slots.
            let mut r = r0;
            r[0] = subj.as_ptr() as u64;
            r[2] %= 1024;
            r[10] %= 1024;
            r[11] %= 1024;
            let base = r;
            for (i, v) in [
                (Insn::LdrbSubject { t: 9, m: 2 }, subj[base[2] as usize]),
                (Insn::LdrbSubject { t: 10, m: 10 }, subj[base[10] as usize]),
                (Insn::LdrbSubject { t: 11, m: 11 }, subj[base[11] as usize]),
            ] {
                let mut r = base;
                match i {
                    Insn::LdrbSubject { t: 9, .. } => hw!(&mut r, "ldrb w9, [x0, x2]"),
                    Insn::LdrbSubject { t: 10, .. } => hw!(&mut r, "ldrb w10, [x0, x10]"),
                    _ => hw!(&mut r, "ldrb w11, [x0, x11]"),
                }
                assert_eq!(r, model(i, &base, 0, 0, u64::from(v)).0, "{i:?}");
            }
            // Table loads: every register `wf` admits, from the class table
            // (x5) and the word table (x7), two different tables.
            let mut r = r0;
            r[5] = table.as_ptr() as u64;
            r[7] = wtab.as_ptr() as u64;
            for t in [9, 10, 11] {
                r[t] %= 256;
            }
            let base = r;
            for (i, v) in [
                (Insn::LdrbTable { t: 9, b: 5 }, table[base[9] as usize]),
                (Insn::LdrbTable { t: 10, b: 5 }, table[base[10] as usize]),
                (Insn::LdrbTable { t: 11, b: 5 }, table[base[11] as usize]),
                (Insn::LdrbTable { t: 9, b: 7 }, wtab[base[9] as usize]),
                (Insn::LdrbTable { t: 10, b: 7 }, wtab[base[10] as usize]),
                (Insn::LdrbTable { t: 11, b: 7 }, wtab[base[11] as usize]),
            ] {
                let mut r = base;
                match i {
                    Insn::LdrbTable { t: 9, b: 5 } => hw!(&mut r, "ldrb w9, [x5, x9]"),
                    Insn::LdrbTable { t: 10, b: 5 } => hw!(&mut r, "ldrb w10, [x5, x10]"),
                    Insn::LdrbTable { t: 11, b: 5 } => hw!(&mut r, "ldrb w11, [x5, x11]"),
                    Insn::LdrbTable { t: 9, .. } => hw!(&mut r, "ldrb w9, [x7, x9]"),
                    Insn::LdrbTable { t: 10, .. } => hw!(&mut r, "ldrb w10, [x7, x10]"),
                    _ => hw!(&mut r, "ldrb w11, [x7, x11]"),
                }
                assert_eq!(r, model(i, &base, 0, 0, u64::from(v)).0, "{i:?}");
            }
            let mut slots = [0u64; 16];
            for s in &mut slots {
                *s = next(&mut seed);
            }
            let mut out = [0u64; 16];
            let mut r = r0;
            r[3] = out.as_mut_ptr() as u64;
            r[4] = slots.as_mut_ptr() as u64;
            let base = r;
            hw!(&mut r, "ldr x11, [x4, #40]");
            assert_eq!(
                r,
                model(Insn::LdrSlot { t: 11, k: 5 }, &base, 0, 0, slots[5]).0,
                "ldr x11"
            );
            let mut r = base;
            hw!(&mut r, "ldr x9, [x4, #120]");
            assert_eq!(
                r,
                model(Insn::LdrSlot { t: 9, k: 15 }, &base, 0, 0, slots[15]).0,
                "ldr x9"
            );
            // Stores: the slot gets the register (sim's step_c), nothing
            // else moves.
            let mut r = base;
            hw!(
                &mut r,
                "str x2, [x3, #8]",
                "str x9, [x3, #16]",
                "str x11, [x3, #120]"
            );
            let mut want = [0u64; 16];
            want[1] = base[2];
            want[2] = base[9];
            want[15] = base[11];
            assert_eq!(out, want, "str x2, x9, x11 into out");
            assert_eq!(r, base, "a store moves no register");
            let before = slots;
            let mut r = base;
            hw!(&mut r, "str x2, [x4, #64]");
            let mut want = before;
            want[8] = base[2];
            assert_eq!(slots, want, "str x2 into path");
            // The find program's path stores: x6 (a reset) and x12 (a start).
            let before = slots;
            let mut r = base;
            hw!(&mut r, "str x6, [x4, #8]", "str x12, [x4, #120]");
            let mut want = before;
            want[1] = base[6];
            want[15] = base[12];
            assert_eq!(slots, want, "str x6, x12 into path");
            assert_eq!(r, base, "a store moves no register");
        }
    }

    /// Runs `$ins` with x0 to x17 loaded from `regs` and stored back: the
    /// backtracking profile's registers (x18, the platform register, and
    /// above are never named).
    macro_rules! hw18 {
        ($regs:expr, $($ins:expr),+) => {{
            let regs: &mut [u64; 18] = $regs;
            // SAFETY: x0 to x17 are loaded from and stored back to `regs`
            // (144 bytes); the forms run read memory only where the caller
            // points x0, x3, x6 and x16 (its own buffers, offsets in bounds)
            // and write only the words x3 and x6 point at.
            unsafe {
                asm!(
                    "ldp x0, x1, [{p}]", "ldp x2, x3, [{p}, #16]", "ldp x4, x5, [{p}, #32]",
                    "ldp x6, x7, [{p}, #48]", "ldp x8, x9, [{p}, #64]", "ldp x10, x11, [{p}, #80]",
                    "ldp x12, x13, [{p}, #96]", "ldp x14, x15, [{p}, #112]", "ldp x16, x17, [{p}, #128]",
                    $($ins),+,
                    "stp x0, x1, [{p}]", "stp x2, x3, [{p}, #16]", "stp x4, x5, [{p}, #32]",
                    "stp x6, x7, [{p}, #48]", "stp x8, x9, [{p}, #64]", "stp x10, x11, [{p}, #80]",
                    "stp x12, x13, [{p}, #96]", "stp x14, x15, [{p}, #112]", "stp x16, x17, [{p}, #128]",
                    p = in(reg) regs.as_mut_ptr(),
                    out("x0") _, out("x1") _, out("x2") _, out("x3") _, out("x4") _, out("x5") _,
                    out("x6") _, out("x7") _, out("x8") _, out("x9") _, out("x10") _, out("x11") _,
                    out("x12") _, out("x13") _, out("x14") _, out("x15") _, out("x16") _, out("x17") _,
                    options(nostack),
                );
            }
        }};
    }

    /// Runs `$ins`, then a `$br` to a label: x9 is 1 when it is taken.
    macro_rules! hw18_taken {
        ($regs:expr, $ins:expr, $br:literal) => {{
            hw18!(
                $regs,
                $ins,
                $br,
                "mov x9, #0",
                "b 2f",
                "1:",
                "mov x9, #1",
                "2:"
            );
            $regs[9] == 1
        }};
    }

    /// The model's step of `i` from `regs` (a load reading `v`): the
    /// registers after, the compare's operands, and whether a branch two
    /// words on is taken.
    fn model18(i: Insn, regs: &[u64; 18], fa: u64, fb: u64, v: u64) -> ([u64; 18], u64, u64, bool) {
        let mut x = vec![0u64; 32];
        x[..18].copy_from_slice(regs);
        let Some((y, a, b, next)) = step_x(i, &x, fa, fb, 100, v) else {
            // `ret`: no step (no form here is one).
            return (*regs, fa, fb, false);
        };
        let mut r = [0u64; 18];
        r.copy_from_slice(&y[..18]);
        (r, a, b, next == 102)
    }

    /// The model's verdict on the compare `c`, then `b.cond`.
    fn model18_taken(c: Insn, cond: Cond, regs: &[u64; 18]) -> bool {
        let (r, a, b, _) = model18(c, regs, 0, 0, 0);
        model18(Insn::BCond { cond, imm: 2 }, &r, a, b, 0).3
    }

    /// Random registers: x2 near x14 or x11 (or 0) and x16 near x7 or x4 half the
    /// time (the compares' edges), w8 small, x13 near a charge, the rest any
    /// 64 bits.
    fn regs18(seed: &mut u64) -> [u64; 18] {
        let mut r = [0u64; 18];
        for v in &mut r {
            *v = next(seed);
        }
        let d = |s: &mut u64| (next(s) % 3).wrapping_sub(1);
        match next(seed) % 4 {
            0 => r[2] = r[14].wrapping_add(d(seed)),
            1 => r[2] = r[11].wrapping_add(d(seed)),
            2 => r[11] = r[15].wrapping_add(d(seed)),
            _ => {}
        }
        match next(seed) % 4 {
            0 => r[16] = r[7].wrapping_add(d(seed)),
            1 => r[16] = r[4].wrapping_add(d(seed)),
            2 => r[6] = r[4].wrapping_add(d(seed)),
            _ => {}
        }
        if next(seed) & 1 == 0 {
            r[8] = (r[8] & !0xFFFF_FFFF) | (next(seed) % 3);
        }
        if next(seed) & 1 == 0 {
            r[13] = next(seed) % 200;
        }
        if next(seed) & 3 == 0 {
            r[14] = next(seed) % 2;
            r[15] = next(seed) % 2;
        }
        // A backreference's span: an unset slot (`u64::MAX`), its end near
        // the length and its cursor near the end or the length, and units
        // that agree.
        match next(seed) % 8 {
            0 => r[15] = u64::MAX,
            1 => r[14] = u64::MAX,
            2 => r[14] = r[1].wrapping_add(d(seed)),
            3 => r[15] = r[14].wrapping_add(d(seed)),
            4 => r[15] = r[1].wrapping_add(d(seed)),
            5 => r[11] = r[10].wrapping_add(d(seed) << 32),
            _ => {}
        }
        // An anchor's position at 0 (BT-WB: `cbz x2`, `sub x15, x2, #1`).
        if next(seed).is_multiple_of(8) {
            r[2] = 0;
        }
        r
    }

    /// S-jit-2's backtracking-profile forms (`check::decode_bt`): the
    /// hardware's registers, branches and memory are the model's
    /// (`step_x`) over 20000 random register states each, the loads and
    /// stores on a sandbox block and frame region whose words are compared
    /// after each run.
    #[test]
    fn the_model_s_bt_forms_are_the_hardware_s() {
        let mut seed = 0x6A09_E667_F3BC_C908u64;
        for _ in 0..20000 {
            // Half the time a small count in w8 (the upper bits random), so
            // a charge borrows as often as not.
            let mut r0 = regs18(&mut seed);
            if next(&mut seed) & 1 == 0 {
                r0[8] = (r0[8] & !0xFFFF_FFFF) | (next(&mut seed) & 0xF);
            }
            let r0 = r0;
            macro_rules! same {
                ($i:expr, $($ins:literal),+) => {{
                    let mut r = r0;
                    hw18!(&mut r, $($ins),+);
                    assert_eq!(r, model18($i, &r0, 0, 0, 0).0, "{:?} from {r0:x?}", $i);
                }};
            }
            same!(
                Insn::AddImm {
                    d: 16,
                    n: 6,
                    imm: 160
                },
                "add x16, x6, #160"
            );
            same!(
                Insn::AddImm {
                    d: 16,
                    n: 6,
                    imm: 32
                },
                "add x16, x6, #32"
            );
            same!(
                Insn::AddImm {
                    d: 11,
                    n: 11,
                    imm: 1
                },
                "add x11, x11, #1"
            );
            same!(
                Insn::SubImm {
                    d: 16,
                    n: 6,
                    imm: 160
                },
                "sub x16, x6, #160"
            );
            same!(
                Insn::SubImm {
                    d: 15,
                    n: 15,
                    imm: 1
                },
                "sub x15, x15, #1"
            );
            same!(
                Insn::SubImm {
                    d: 14,
                    n: 14,
                    imm: 1
                },
                "sub x14, x14, #1"
            );
            // A backreference's cursor and its unset tests (BT3).
            same!(
                Insn::AddImm {
                    d: 15,
                    n: 15,
                    imm: 1
                },
                "add x15, x15, #1"
            );
            same!(
                Insn::AddImm {
                    d: 11,
                    n: 15,
                    imm: 1
                },
                "add x11, x15, #1"
            );
            same!(
                Insn::AddImm {
                    d: 11,
                    n: 14,
                    imm: 1
                },
                "add x11, x14, #1"
            );
            // An anchor's or `\b`'s index of the unit before, or after, the
            // position (BT-WB), at x2 == 0 and `u64::MAX` too.
            same!(
                Insn::SubImm {
                    d: 15,
                    n: 2,
                    imm: 1
                },
                "sub x15, x2, #1"
            );
            same!(
                Insn::AddImm {
                    d: 15,
                    n: 2,
                    imm: 1
                },
                "add x15, x2, #1"
            );
            {
                let mut z = r0;
                z[2] = if next(&mut seed) & 1 == 0 {
                    0
                } else {
                    u64::MAX
                };
                for (i, ins) in [
                    (
                        Insn::SubImm {
                            d: 15,
                            n: 2,
                            imm: 1,
                        },
                        0,
                    ),
                    (
                        Insn::AddImm {
                            d: 15,
                            n: 2,
                            imm: 1,
                        },
                        1,
                    ),
                ] {
                    let mut r = z;
                    if ins == 0 {
                        hw18!(&mut r, "sub x15, x2, #1");
                    } else {
                        hw18!(&mut r, "add x15, x2, #1");
                    }
                    assert_eq!(r, model18(i, &z, 0, 0, 0).0, "{i:?} from {z:x?}");
                }
            }
            same!(Insn::Mov { d: 6, s: 16 }, "mov x6, x16");
            same!(Insn::Mov { d: 17, s: 2 }, "mov x17, x2");
            same!(
                Insn::AddReg {
                    d: 14,
                    n: 17,
                    m: 15
                },
                "add x14, x17, x15"
            );
            same!(Insn::AddReg { d: 11, n: 14, m: 2 }, "add x11, x14, x2");
            same!(Insn::AddReg { d: 10, n: 1, m: 15 }, "add x10, x1, x15");
            same!(Insn::SubsW8 { imm: 1 }, "subs w8, w8, #1");
            same!(Insn::SubsW8 { imm: 7 }, "subs w8, w8, #7");
            same!(Insn::SubsW8 { imm: 4095 }, "subs w8, w8, #4095");
            same!(Insn::SubX2 { t: 2 }, "sub x2, x2, #1");
            same!(Insn::Movz { t: 0, imm: 2 }, "movz w0, #2");
            same!(Insn::Movz { t: 11, imm: 200 }, "movz w11, #200");
            same!(Insn::SubsX13 { imm: 64 }, "subs x13, x13, #64");
            // Every condition after each compare the profile has.
            macro_rules! conds {
                ($c:expr, $cmp:literal) => {{
                    for cond in [Cond::Eq, Cond::Ne, Cond::Hs, Cond::Lo, Cond::Hi, Cond::Ls] {
                        let mut r = r0;
                        let hw = match cond {
                            Cond::Eq => hw18_taken!(&mut r, $cmp, "b.eq 1f"),
                            Cond::Ne => hw18_taken!(&mut r, $cmp, "b.ne 1f"),
                            Cond::Hs => hw18_taken!(&mut r, $cmp, "b.hs 1f"),
                            Cond::Lo => hw18_taken!(&mut r, $cmp, "b.lo 1f"),
                            Cond::Hi => hw18_taken!(&mut r, $cmp, "b.hi 1f"),
                            Cond::Ls => hw18_taken!(&mut r, $cmp, "b.ls 1f"),
                        };
                        assert_eq!(
                            hw,
                            model18_taken($c, cond, &r0),
                            "{} b.{cond:?} from {r0:x?}",
                            $cmp
                        );
                    }
                }};
            }
            conds!(Insn::CmpReg { n: 16, m: 7 }, "cmp x16, x7");
            conds!(Insn::CmpReg { n: 16, m: 4 }, "cmp x16, x4");
            conds!(Insn::CmpReg { n: 6, m: 4 }, "cmp x6, x4");
            conds!(Insn::CmpReg { n: 2, m: 14 }, "cmp x2, x14");
            conds!(Insn::CmpReg { n: 2, m: 11 }, "cmp x2, x11");
            conds!(Insn::CmpReg { n: 11, m: 15 }, "cmp x11, x15");
            conds!(Insn::CmpReg { n: 14, m: 1 }, "cmp x14, x1");
            conds!(Insn::CmpReg { n: 15, m: 14 }, "cmp x15, x14");
            conds!(Insn::CmpReg { n: 15, m: 1 }, "cmp x15, x1");
            conds!(Insn::CmpReg { n: 11, m: 10 }, "cmp x11, x10");
            conds!(Insn::CmpW10W11, "cmp w10, w11");
            conds!(Insn::SubsX13 { imm: 64 }, "subs x13, x13, #64");
            conds!(Insn::SubsW8 { imm: 7 }, "subs w8, w8, #7");
            conds!(Insn::CmpImm { n: 9, imm: 200 }, "cmp w9, #200");
            macro_rules! cb {
                ($i:expr, $ins:literal) => {{
                    let mut r = r0;
                    let hw = hw18_taken!(&mut r, "mov x10, x10", $ins);
                    assert_eq!(hw, model18($i, &r0, 0, 0, 0).3, "{} from {r0:x?}", $ins);
                }};
            }
            cb!(
                Insn::CbX {
                    r: 14,
                    nz: false,
                    imm: 2
                },
                "cbz x14, 1f"
            );
            cb!(
                Insn::CbX {
                    r: 14,
                    nz: true,
                    imm: 2
                },
                "cbnz x14, 1f"
            );
            cb!(
                Insn::CbX {
                    r: 15,
                    nz: false,
                    imm: 2
                },
                "cbz x15, 1f"
            );
            cb!(
                Insn::CbX {
                    r: 15,
                    nz: true,
                    imm: 2
                },
                "cbnz x15, 1f"
            );
            cb!(
                Insn::CbW {
                    r: 11,
                    nz: false,
                    imm: 2
                },
                "cbz w11, 1f"
            );
            cb!(
                Insn::CbW {
                    r: 11,
                    nz: true,
                    imm: 2
                },
                "cbnz w11, 1f"
            );
            cb!(
                Insn::CbW {
                    r: 8,
                    nz: false,
                    imm: 2
                },
                "cbz w8, 1f"
            );
            cb!(
                Insn::CbX {
                    r: 11,
                    nz: false,
                    imm: 2
                },
                "cbz x11, 1f"
            );
            cb!(
                Insn::CbX {
                    r: 11,
                    nz: true,
                    imm: 2
                },
                "cbnz x11, 1f"
            );
            // An anchor's `cbz x2` and `cbnz x2` (BT-WB).
            cb!(
                Insn::CbX {
                    r: 2,
                    nz: false,
                    imm: 2
                },
                "cbz x2, 1f"
            );
            cb!(
                Insn::CbX {
                    r: 2,
                    nz: true,
                    imm: 2
                },
                "cbnz x2, 1f"
            );
            // The call link's alignment test (BT-link S0, #2185): `and x9,
            // x16, #7` from r0's x16 (unaligned but one time in eight) and
            // from it aligned, then `cbz`/`cbnz x9` from x9 zero and not.
            same!(Insn::AndX9X16, "and x9, x16, #7");
            {
                let mut z = r0;
                z[16] &= !7;
                let mut r = z;
                hw18!(&mut r, "and x9, x16, #7");
                assert_eq!(r, model18(Insn::AndX9X16, &z, 0, 0, 0).0, "and from {z:x?}");
                for x9 in [0, r0[9] | 1, r0[16] & 7] {
                    let mut a = r0;
                    a[9] = x9;
                    let mut r = a;
                    let hw = hw18_taken!(&mut r, "mov x10, x10", "cbz x9, 1f");
                    let i = Insn::CbX {
                        r: 9,
                        nz: false,
                        imm: 2,
                    };
                    assert_eq!(hw, model18(i, &a, 0, 0, 0).3, "cbz x9 from {a:x?}");
                    let mut r = a;
                    let hw = hw18_taken!(&mut r, "mov x10, x10", "cbnz x9, 1f");
                    let i = Insn::CbX {
                        r: 9,
                        nz: true,
                        imm: 2,
                    };
                    assert_eq!(hw, model18(i, &a, 0, 0, 0).3, "cbnz x9 from {a:x?}");
                }
            }
            // A backreference's unit loads (BT3), on a sandbox subject at x0:
            // the unit at x2 into w10 and the one at x15 into w11.
            let mut subj = [0u8; 64];
            for u in &mut subj {
                *u = next(&mut seed) as u8;
            }
            let mut sr = r0;
            sr[0] = subj.as_ptr() as u64;
            sr[2] = next(&mut seed) % 64;
            sr[15] = next(&mut seed) % 64;
            let mut r = sr;
            hw18!(&mut r, "ldrb w10, [x0, x2]");
            assert_eq!(
                r,
                model18(
                    Insn::LdrbSubject { t: 10, m: 2 },
                    &sr,
                    0,
                    0,
                    u64::from(subj[sr[2] as usize])
                )
                .0,
                "ldrb w10, [x0, x2]"
            );
            let mut r = sr;
            hw18!(&mut r, "ldrb w11, [x0, x15]");
            assert_eq!(
                r,
                model18(
                    Insn::LdrbSubject { t: 11, m: 15 },
                    &sr,
                    0,
                    0,
                    u64::from(subj[sr[15] as usize])
                )
                .0,
                "ldrb w11, [x0, x15]"
            );
            // The unit before the position (BT-WB): `ldrb w9, [x0, x15]`.
            let mut r = sr;
            hw18!(&mut r, "ldrb w9, [x0, x15]");
            assert_eq!(
                r,
                model18(
                    Insn::LdrbSubject { t: 9, m: 15 },
                    &sr,
                    0,
                    0,
                    u64::from(subj[sr[15] as usize])
                )
                .0,
                "ldrb w9, [x0, x15]"
            );
            // The memory forms, on a sandbox: the block at x3 and two frames
            // at x6 and x16.
            let mut block = [0u64; 16];
            let mut frames = [0u64; 32];
            for w in block.iter_mut().chain(frames.iter_mut()) {
                *w = next(&mut seed);
            }
            let mut base = r0;
            base[3] = block.as_mut_ptr() as u64;
            base[6] = frames.as_mut_ptr() as u64;
            base[16] = frames[16..].as_mut_ptr() as u64;
            macro_rules! load {
                ($i:expr, $v:expr, $ins:literal) => {{
                    let (b0, f0) = (block, frames);
                    let mut r = base;
                    hw18!(&mut r, $ins);
                    assert_eq!(r, model18($i, &base, 0, 0, $v).0, "{}", $ins);
                    assert_eq!((block, frames), (b0, f0), "{} stores nothing", $ins);
                }};
            }
            load!(Insn::LdrBlk { t: 8, k: 0 }, block[0], "ldr x8, [x3]");
            load!(Insn::LdrBlk { t: 13, k: 1 }, block[1], "ldr x13, [x3, #8]");
            load!(Insn::LdrBlk { t: 11, k: 7 }, block[7], "ldr x11, [x3, #56]");
            load!(Insn::LdrBlk { t: 2, k: 10 }, block[10], "ldr x2, [x3, #80]");
            load!(Insn::LdrBlk { t: 15, k: 6 }, block[6], "ldr x15, [x3, #48]");
            load!(
                Insn::LdrBlk { t: 14, k: 13 },
                block[13],
                "ldr x14, [x3, #104]"
            );
            load!(
                Insn::LdrBlk { t: 15, k: 15 },
                block[15],
                "ldr x15, [x3, #120]"
            );
            load!(Insn::FrLdr { t: 2, k: 1 }, frames[17], "ldr x2, [x16, #8]");
            load!(Insn::FrLdr { t: 9, k: 0 }, frames[16], "ldr x9, [x16]");
            load!(
                Insn::FrLdr { t: 13, k: 3 },
                frames[19],
                "ldr x13, [x16, #24]"
            );
            load!(
                Insn::FrLdr { t: 14, k: 2 },
                frames[18],
                "ldr x14, [x16, #16]"
            );
            load!(
                Insn::FrLdr { t: 11, k: 15 },
                frames[31],
                "ldr x11, [x16, #120]"
            );
            macro_rules! store {
                ($i:expr, $blk:expr, $at:expr, $v:expr, $ins:literal) => {{
                    let (mut b1, mut f1) = (block, frames);
                    if $blk {
                        b1[$at] = $v
                    } else {
                        f1[$at] = $v
                    }
                    let mut r = base;
                    hw18!(&mut r, $ins);
                    assert_eq!(
                        r,
                        model18($i, &base, 0, 0, 0).0,
                        "{} moves no register",
                        $ins
                    );
                    assert_eq!((block, frames), (b1, f1), "{}", $ins);
                }};
            }
            store!(
                Insn::StrBlk { t: 2, k: 6 },
                true,
                6,
                base[2],
                "str x2, [x3, #48]"
            );
            store!(
                Insn::StrBlk { t: 11, k: 15 },
                true,
                15,
                base[11],
                "str x11, [x3, #120]"
            );
            store!(
                Insn::FrStr { t: 13, k: 3 },
                false,
                3,
                base[13],
                "str x13, [x6, #24]"
            );
            store!(
                Insn::FrStr { t: 11, k: 0 },
                false,
                0,
                base[11],
                "str x11, [x6]"
            );
            store!(
                Insn::FrStr { t: 2, k: 1 },
                false,
                1,
                base[2],
                "str x2, [x6, #8]"
            );
            store!(
                Insn::FrStr { t: 14, k: 2 },
                false,
                2,
                base[14],
                "str x14, [x6, #16]"
            );
            store!(
                Insn::FrStr { t: 11, k: 15 },
                false,
                15,
                base[11],
                "str x11, [x6, #120]"
            );
        }
    }
}

/// S-jit-2-x64's model co-simulated: each form of the x86-64 subset,
/// encoded by the model's encoder and run on this machine from random
/// registers, flags, xmm lanes and memory, against
/// `cg_pcre2::linear::native::op::x64::xexec::step`, the model's meaning
/// (`xstep`) computed and proved equal to it.
///
/// Each case maps a code page and three data pages after it. The code is
/// an entry, the instruction and two exits. The entry saves the
/// callee-saved registers and rsp, then loads the xmm registers, the flags
/// and the general registers from the data, rsp among them, so that the
/// instruction runs with rsp in the data's memory (`push`, `pop` and `ret`
/// use it). Each exit notes which it is, stores the general registers, CF,
/// ZF and the xmm registers into the data by rip-relative stores, none of
/// which changes a flag (SDM Vol. 2B, MOV, SETcc, MOVDQU), restores rsp
/// and the saved registers and returns. A branch's rel32 is the first
/// exit's length, so a taken branch lands on the second.
#[cfg(all(test, not(miri), target_arch = "x86_64", target_os = "linux"))]
mod xcosim_tests {
    // Offsets, registers and lanes are small, and a disp32 is read as
    // signed, as the processor reads it.
    #![allow(
        clippy::cast_possible_truncation,
        clippy::cast_possible_wrap,
        clippy::cast_sign_loss
    )]
    // The helpers below are test code.
    #![allow(clippy::unwrap_used)]

    use core::ffi::c_void;

    use cg_pcre2::linear::native::op::x64::xexec::{Xs, encode, step};
    use cg_pcre2::linear::native::op::x64::{Bits, Cc, Sse, X64};

    use super::{
        MAP_ANONYMOUS, MAP_PRIVATE, PROT_EXEC, PROT_READ, PROT_WRITE, mmap, mprotect, munmap,
    };

    const PAGE: usize = 4096;
    /// The data's layout, by offset from its first byte: the registers,
    /// lanes and flags word the entry loads, the rsp it saves, and what
    /// the exits store.
    const IN_R: usize = 0;
    const IN_XMM: usize = 0x80;
    const IN_FLAGS: usize = 0x180;
    const SAVED_SP: usize = 0x188;
    const OUT_R: usize = 0x200;
    const OUT_XMM: usize = 0x280;
    const OUT_CF: usize = 0x380;
    const OUT_ZF: usize = 0x381;
    const OUT_EXIT: usize = 0x382;
    /// The memory, from `MEM` to the data's end.
    const MEM: usize = 0x400;
    const DATA: usize = 3 * PAGE;
    /// rsp while the instruction runs, with 9 KiB of the memory below it
    /// for a signal frame.
    const SP: usize = 0x2800;
    /// The bytes the loads and stores reach, above rsp.
    const AT: usize = 0x2900;
    const AT_END: usize = 0x2F00;
    /// The forms [`form`] makes.
    const FORMS: u64 = 39;

    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    /// Code laid out from the code page's first byte, the data a page on.
    struct Asm(Vec<u8>);

    impl Asm {
        fn x(&mut self, i: X64) {
            self.0.extend(encode(i).unwrap());
        }

        /// `head`, then the disp32 from the end of the instruction to the
        /// data's byte `off`, then `tail`.
        fn rip(&mut self, head: &[u8], off: usize, tail: &[u8]) {
            let end = self.0.len() + head.len() + 4 + tail.len();
            let disp = i32::try_from(PAGE + off).unwrap() - i32::try_from(end).unwrap();
            self.0.extend_from_slice(head);
            self.0.extend_from_slice(&disp.to_le_bytes());
            self.0.extend_from_slice(tail);
        }

        /// The entry, rdi the data.
        fn entry(&mut self) {
            self.x(X64::Endbr64);
            for s in [3, 5, 12, 13, 14, 15] {
                self.x(X64::Push { s });
            }
            self.x(X64::MovStore {
                b: 7,
                disp: SAVED_SP as u32,
                s: 4,
            });
            for d in 0..16u8 {
                self.x(X64::Sse {
                    i: Sse::MovdquBD {
                        d,
                        b: 7,
                        disp: (IN_XMM + 16 * usize::from(d)) as u32,
                    },
                });
            }
            // PUSH r/m64: FF /6, ModRM 10 110 111 ([rdi + disp32]); POPFQ:
            // 9D (SDM Vol. 2B).
            self.0.extend_from_slice(&[0xFF, 0xB7]);
            self.0.extend_from_slice(&(IN_FLAGS as u32).to_le_bytes());
            self.0.push(0x9D);
            for d in (0..16u8).filter(|&d| d != 7) {
                self.x(X64::MovLoad {
                    d,
                    b: 7,
                    disp: 8 * u32::from(d),
                });
            }
            self.x(X64::MovLoad {
                d: 7,
                b: 7,
                disp: 56,
            });
        }

        /// An exit, noting `id`.
        fn exit(&mut self, id: u8) {
            // MOV r/m8, imm8: C6 /0 ib, ModRM 00 000 101 (rip + disp32).
            self.rip(&[0xC6, 0x05], OUT_EXIT, &[id]);
            for k in 0..16u8 {
                // MOV r/m64, r64: REX.W + 89 /r, ModRM 00 reg 101.
                self.rip(
                    &[0x48 | ((k >> 3) << 2), 0x89, 0x05 | ((k & 7) << 3)],
                    OUT_R + 8 * usize::from(k),
                    &[],
                );
            }
            // SETB r/m8: 0F 92 /0; SETE r/m8: 0F 94 /0.
            self.rip(&[0x0F, 0x92, 0x05], OUT_CF, &[]);
            self.rip(&[0x0F, 0x94, 0x05], OUT_ZF, &[]);
            for k in 0..16u8 {
                // MOVDQU xmm2/m128, xmm1: F3 0F 7F /r, the F3 before the REX.
                self.rip(
                    &[
                        0xF3,
                        0x40 | ((k >> 3) << 2),
                        0x0F,
                        0x7F,
                        0x05 | ((k & 7) << 3),
                    ],
                    OUT_XMM + 16 * usize::from(k),
                    &[],
                );
            }
            // MOV r64, r/m64: REX.W + 8B /r, ModRM 00 100 101: rsp as saved.
            self.rip(&[0x48, 0x8B, 0x25], SAVED_SP, &[]);
            for d in [15, 14, 13, 12, 5, 3] {
                self.x(X64::Pop { d });
            }
            self.x(X64::Ret);
        }
    }

    /// A code page and the data pages after it, mapped.
    struct Pages(*mut u8);

    impl Pages {
        fn new() -> Pages {
            // SAFETY: a fresh anonymous private mapping; no existing memory
            // is named.
            let p = unsafe {
                mmap(
                    core::ptr::null_mut(),
                    PAGE + DATA,
                    PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS,
                    -1,
                    0,
                )
            };
            assert!(p as isize != -1 && !p.is_null(), "mmap");
            Pages(p.cast())
        }

        /// The data pages.
        fn data(&mut self) -> &mut [u8] {
            // SAFETY: the `DATA` bytes after the code page, mapped read-write
            // by `new` and borrowed through `self`.
            unsafe { core::slice::from_raw_parts_mut(self.0.wrapping_add(PAGE), DATA) }
        }

        /// The data's first byte's address.
        fn base(&self) -> u64 {
            self.0.wrapping_add(PAGE) as u64
        }

        /// The code's first byte's address.
        fn code(&self) -> u64 {
            self.0 as u64
        }

        /// Runs `code` from its first byte, rdi the data.
        fn run(&mut self, code: &[u8]) {
            assert!(code.len() <= PAGE);
            let c = self.0.cast::<c_void>();
            // SAFETY: the code page, mapped by `new`.
            assert_eq!(unsafe { mprotect(c, PAGE, PROT_READ | PROT_WRITE) }, 0);
            // SAFETY: `code.len()` bytes of the writable code page, apart
            // from `code`.
            unsafe { core::ptr::copy_nonoverlapping(code.as_ptr(), self.0, code.len()) };
            // SAFETY: the code page; it is never writable and executable at
            // once.
            assert_eq!(unsafe { mprotect(c, PAGE, PROT_READ | PROT_EXEC) }, 0);
            // SAFETY: the code page holds `code`, an entry that takes one
            // pointer argument as a System V call.
            let f =
                unsafe { core::mem::transmute::<*mut u8, unsafe extern "C" fn(*mut u8)>(self.0) };
            let d = self.0.wrapping_add(PAGE);
            // SAFETY: the entry saves rbx, rbp, r12-r15 and rsp and the exits
            // restore them before their `ret`; between, the code writes only
            // registers, the flags and the data pages (rsp within them),
            // which nothing borrows during the call.
            unsafe { f(d) };
        }
    }

    impl Drop for Pages {
        fn drop(&mut self) {
            // SAFETY: the mapping `new` made, unmapped once.
            unsafe { munmap(self.0.cast(), PAGE + DATA) };
        }
    }

    fn reg(seed: &mut u64) -> u8 {
        (next(seed) % 16) as u8
    }

    /// A register other than rsp: a destination, so that rsp stays in the
    /// memory.
    fn dst(seed: &mut u64) -> u8 {
        loop {
            let r = reg(seed);
            if r != 4 {
                return r;
            }
        }
    }

    /// A base and an index for a load through a SIB: the index neither
    /// rsp nor the base, the base for `movdqu` (`vector`) not rbp or r13.
    fn base_index(seed: &mut u64, vector: bool) -> (u8, u8) {
        loop {
            let (b, x) = (reg(seed), reg(seed));
            if x != 4 && x != b && !(vector && b % 8 == 5) {
                return (b, x);
            }
        }
    }

    /// An instance of form `k` (its operands random within the model's
    /// `xwf`), a branch's rel32 `rel`.
    fn form(k: u64, seed: &mut u64, rel: u32) -> X64 {
        let imm8 = match next(seed) % 4 {
            0 => [0, 1, 0x7F, 0x80, 0xFF, 63, 64][(next(seed) % 7) as usize],
            _ => next(seed) as u8,
        };
        let imm32 = match next(seed) % 4 {
            0 => (next(seed) % 256) as u32,
            _ => next(seed) as u32,
        };
        // A disp32 within 256 bytes either way.
        let disp = ((next(seed) % 512) as u32).wrapping_sub(256);
        let (b, x) = base_index(seed, k == 30);
        let cc = [Cc::B, Cc::Ae, Cc::E, Cc::Ne, Cc::Be, Cc::A][(next(seed) % 6) as usize];
        let (d, s, v, u) = (dst(seed), reg(seed), reg(seed), reg(seed));
        let sse = |i: Sse| X64::Sse { i };
        match k {
            0 => X64::Endbr64,
            1 => X64::Ret,
            2 => X64::Jmp { rel },
            3 => X64::Jcc { cc, rel },
            4 => X64::MovRR { d, s },
            5 => X64::MovImm32 { d, imm: imm32 },
            6 => X64::MovzxLoad { d, b, x },
            7 => X64::AddImm8 { d, imm: imm8 },
            8 => X64::SubImm8 { d, imm: imm8 },
            9 => X64::SubImm8W { d, imm: imm8 },
            10 => X64::SubRR { d, s },
            11 => X64::CmpRR { a: s, b: v },
            12 => X64::CmpRRW { a: s, b: v },
            13 => X64::CmpImm8 { a: s, imm: imm8 },
            14 => X64::CmpImm32W { a: s, imm: imm32 },
            15 => X64::TestR { a: s },
            16 => X64::TestRW { a: s },
            17 => X64::Push { s: d },
            18 => X64::Pop { d },
            // An rsp base stores at or above rsp, within the memory compared.
            19 => X64::MovStore {
                b: s,
                disp: if s == 4 {
                    (next(seed) % 256) as u32
                } else {
                    disp
                },
                s: v,
            },
            20 => X64::MovLoad { d, b: s, disp },
            21 => X64::Bits {
                i: Bits::Tzcnt { d, s },
            },
            22 => X64::Bits {
                i: Bits::ShrImm8 { d, imm: imm8 },
            },
            23 => X64::Bits {
                i: Bits::AddRR { d, s },
            },
            24 => sse(Sse::Movdqa { d: v, s: u }),
            25 => sse(Sse::Psrlw {
                d: v,
                imm: imm8 % 20,
            }),
            26 => sse(Sse::Pand { d: v, s: u }),
            27 => sse(Sse::Packuswb { d: v, s: u }),
            28 => sse(Sse::Pcmpeqb { d: v, s: u }),
            29 => sse(Sse::MovqRX { d, s: u }),
            30 => sse(Sse::MovdquBX { d: v, b, x }),
            31 => sse(Sse::MovdquBD {
                d: v,
                b: if s % 8 == 4 { s + 1 } else { s },
                disp,
            }),
            32 => sse(Sse::Psubb { d: v, s: u }),
            33 => sse(Sse::Pmaxub { d: v, s: u }),
            34 => sse(Sse::Por { d: v, s: u }),
            35 => X64::AddImm32 { d, imm: imm32 },
            36 => X64::SubImm32 { d, imm: imm32 },
            37 => X64::SubImm32W { d, imm: imm32 },
            // The call link's alignment test's `and rbx, 7` half the time
            // (BT-link S0), else any register and imm8 (sign-extended).
            _ => X64::Bits {
                i: if next(seed) & 1 == 0 {
                    Bits::AndImm8 { d: 3, imm: 7 }
                } else {
                    Bits::AndImm8 { d, imm: imm8 }
                },
            },
        }
    }

    /// Random registers: often small, all ones or another register's, so
    /// that compares meet equality and the carries and borrows their
    /// edges; rsp at [`SP`].
    fn regs(seed: &mut u64, base: u64) -> [u64; 16] {
        let mut r: [u64; 16] = core::array::from_fn(|_| match next(seed) % 7 {
            0 => next(seed) % 4,
            1 => u64::MAX - next(seed) % 2,
            2 => next(seed) & 0xFFFF_FFFF,
            _ => next(seed),
        });
        for _ in 0..4 {
            let (to, from) = ((next(seed) % 16) as usize, (next(seed) % 16) as usize);
            r[to] = r[from];
        }
        r[4] = base + SP as u64;
        r
    }

    /// Random lanes, often 0, all ones or near each other.
    fn lanes(seed: &mut u64) -> [u8; 256] {
        let mut v = [0u8; 256];
        let near = next(seed) as u8;
        for l in &mut v {
            let r = next(seed);
            *l = match r % 5 {
                0 => 0,
                1 => 0xFF,
                2 => near.wrapping_add((r >> 8) as u8 % 3),
                3 => [0x7F, 0x80, 0x01][((r >> 8) % 3) as usize],
                _ => (r >> 8) as u8,
            };
        }
        v
    }

    /// Points `i`'s memory operand into the bytes from [`AT`] to
    /// [`AT_END`], at a random one, by its base or index register (rsp
    /// stays at [`SP`]: an rsp base's load reads within 256 bytes of it).
    fn aim(i: X64, r: &mut [u64; 16], base: u64, seed: &mut u64) {
        let at = base + (AT + (next(seed) as usize) % (AT_END - AT - 16)) as u64;
        match i {
            X64::MovzxLoad { b, x, .. }
            | X64::Sse {
                i: Sse::MovdquBX { b, x, .. },
            } => {
                if b == 4 {
                    r[usize::from(x)] = at.wrapping_sub(r[4]);
                } else {
                    r[usize::from(b)] = at.wrapping_sub(r[usize::from(x)]);
                }
            }
            X64::MovStore { b, disp, .. }
            | X64::MovLoad { b, disp, .. }
            | X64::Sse {
                i: Sse::MovdquBD { b, disp, .. },
            } if b != 4 => {
                r[usize::from(b)] = at.wrapping_sub(i64::from(disp as i32) as u64);
            }
            _ => {}
        }
    }

    /// The `len` bytes of the data at address `a`, little-endian.
    fn read(data: &[u8], base: u64, a: u64, len: usize) -> u128 {
        let o = usize::try_from(a - base).unwrap();
        data[o..o + len]
            .iter()
            .rev()
            .fold(0, |v, &b| (v << 8) | u128::from(b))
    }

    /// The value a byte or `movdqu` load of `i` reads (`v`) and the word a
    /// `mov` from memory or `pop` reads (`w`), from the data.
    fn loaded(i: X64, r: &[u64; 16], data: &[u8], base: u64) -> (u128, u64) {
        let ix = |b: u8, x: u8| r[usize::from(b)].wrapping_add(r[usize::from(x)]);
        let dp = |b: u8, disp: u32| r[usize::from(b)].wrapping_add(i64::from(disp as i32) as u64);
        match i {
            X64::MovzxLoad { b, x, .. } => (read(data, base, ix(b, x), 1), 0),
            X64::Sse {
                i: Sse::MovdquBX { b, x, .. },
            } => (read(data, base, ix(b, x), 16), 0),
            X64::Sse {
                i: Sse::MovdquBD { b, disp, .. },
            } => (read(data, base, dp(b, disp), 16), 0),
            X64::MovLoad { b, disp, .. } => (0, read(data, base, dp(b, disp), 8) as u64),
            X64::Pop { .. } => (0, read(data, base, r[4], 8) as u64),
            _ => (0, 0),
        }
    }

    /// S-jit-2-x64's model: every form of the subset, run on this machine
    /// from 400 random states each (registers, CF and ZF, the xmm lanes
    /// and the memory), ends where the model's step says (the exit after
    /// the instruction, or for a taken branch the one its rel32 reaches,
    /// and for `ret` the address at rsp, where the model's run stops), with
    /// the general registers, CF, ZF, the xmm registers and the memory the
    /// model's (the word it stores, if any, stored, and no other byte
    /// changed). The model's step is `xexec::step`, proved to compute
    /// `xstep`; the bytes are `enc`'s. Without BMI1, `tzcnt` runs as `bsf`
    /// and is not compared (no x86-64 code is mapped there).
    #[test]
    fn the_model_s_forms_are_the_hardware_s() {
        let bmi1 = std::arch::is_x86_feature_detected!("bmi1");
        let mut pages = Pages::new();
        let (base, code) = (pages.base(), pages.code());
        let mut first = Asm(Vec::new());
        first.exit(1);
        let rel = first.0.len();
        let mut seed = 0xBB67_AE85_84CA_A73Bu64;
        let mut checked = [0u32; FORMS as usize];
        for k in 0..FORMS {
            if k == 21 && !bmi1 {
                continue;
            }
            for _ in 0..400 {
                let i = form(k, &mut seed, rel as u32);
                let mut r = regs(&mut seed, base);
                aim(i, &mut r, base, &mut seed);
                let (cf, zf) = (next(&mut seed) & 1 == 1, next(&mut seed) & 1 == 1);
                let xmm = lanes(&mut seed);
                let mut a = Asm(Vec::new());
                a.entry();
                a.x(i);
                let len = encode(i).unwrap().len();
                a.exit(1);
                let second = a.0.len() as u64;
                a.exit(2);
                let data = pages.data();
                for b in &mut data[MEM..] {
                    *b = next(&mut seed) as u8;
                }
                // `ret` returns to the second exit.
                data[SP..SP + 8].copy_from_slice(&(code + second).to_le_bytes());
                for (k, v) in r.iter().enumerate() {
                    data[IN_R + 8 * k..IN_R + 8 * k + 8].copy_from_slice(&v.to_le_bytes());
                }
                data[IN_XMM..IN_XMM + 256].copy_from_slice(&xmm);
                let flags = 0x202 | u64::from(cf) | (u64::from(zf) << 6);
                data[IN_FLAGS..IN_FLAGS + 8].copy_from_slice(&flags.to_le_bytes());
                let mem = data[MEM..].to_vec();
                let (v, w) = loaded(i, &r, data, base);
                let s = Xs {
                    r: r.to_vec(),
                    cf,
                    zf,
                    xmm: xmm.to_vec(),
                };
                pages.run(&a.0);
                let data = pages.data();
                let out: Vec<u64> = (0..16)
                    .map(|k| read(data, base, base + (OUT_R + 8 * k) as u64, 8) as u64)
                    .collect();
                let (hcf, hzf, exit) = (data[OUT_CF] == 1, data[OUT_ZF] == 1, data[OUT_EXIT]);
                let hxmm = &data[OUT_XMM..OUT_XMM + 256];
                let mut want = mem.clone();
                let what = format!("{i:?} from {r:x?}, cf {cf}, zf {zf}");
                match step(&s, i, v, w) {
                    None => {
                        assert_eq!(i, X64::Ret, "{what}: the model stops only at ret");
                        let mut r8 = r;
                        r8[4] += 8;
                        assert_eq!(exit, 2, "{what}: ret goes to the address at rsp");
                        assert_eq!(out, r8, "{what}: ret pops rsp only");
                        assert_eq!((hcf, hzf), (cf, zf), "{what}: flags");
                        assert_eq!(hxmm, &xmm[..], "{what}: xmm");
                    }
                    Some((t, d, st)) => {
                        let (len, rel) = (len as i64, rel as i64);
                        let want_exit = if d == len {
                            1
                        } else {
                            assert_eq!(d, len + rel, "{what}: the model's pc");
                            2
                        };
                        assert_eq!(exit, want_exit, "{what}: where it went");
                        assert_eq!(out, t.r, "{what}: registers");
                        assert_eq!((hcf, hzf), (t.cf, t.zf), "{what}: CF and ZF");
                        assert_eq!(hxmm, &t.xmm[..], "{what}: xmm");
                        if let Some((a, sv)) = st {
                            let o = a.wrapping_sub(base) as usize;
                            assert!(
                                (SP - 8..=DATA - 8).contains(&o),
                                "{what}: the store's address"
                            );
                            want[o - MEM..o - MEM + 8].copy_from_slice(&sv.to_le_bytes());
                        }
                    }
                }
                // The memory from the word below rsp up: what the forms
                // reach (below it a signal frame may land).
                let from = SP - 8 - MEM;
                assert_eq!(data[SP - 8..], want[from..], "{what}: memory");
                checked[k as usize] += 1;
            }
        }
        println!("cases by form: {checked:?}");
        assert!(checked.iter().filter(|&&c| c == 400).count() >= FORMS as usize - 1);
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
mod wide_tests {
    // Generated group counts, lengths and indexes are small.
    #![allow(clippy::cast_possible_truncation)]

    use cg_pcre2::options::{
        ANCHORED, CASELESS, CG_PCRE2_EXTRA_NO_LINEAR, CompileOptions, DOTALL, MULTILINE,
        MatchOptions, UNSET,
    };
    use cg_pcre2::{MatchState, Regex};

    use super::{EXEC, Found, SLOTS};

    /// A deterministic generator (xorshift), for subjects.
    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    /// Patterns of 9 to 16 groups, whose one-pass tables search with 32
    /// slots, each with the subject units it is searched over: rebar's
    /// UnicodeData fields (multiline), single-unit groups, a dot per
    /// group, and digit groups with literal separators.
    fn patterns() -> Vec<(String, Vec<u8>)> {
        let mut v = Vec::new();
        for k in 9..=16usize {
            v.push((
                format!("^([0-9A-F]+){}$", ";([^;]*)".repeat(k - 1)),
                b"0A;;;bF\n\n".to_vec(),
            ));
            let units: String = (0..k)
                .map(|i| format!("([{}x])", char::from(b'a' + i as u8)))
                .collect();
            let letters: Vec<u8> = (0..k)
                .map(|i| b'a' + i as u8)
                .chain(b"ABx \n".iter().copied())
                .collect();
            v.push((format!("^{units}"), letters));
            v.push(("(.)".repeat(k), b"ab\ncd ".to_vec()));
            v.push((
                format!("^{}", vec![r"(\d+)"; k].join("-")),
                b"12-3-\n".to_vec(),
            ));
        }
        v
    }

    /// The 32-slot native code (9 to 16 groups) answers as the VM: the
    /// status and every group of each call, anchored and not, from every
    /// start of random subjects, under each modelled option set; the
    /// table's code and the unanchored search's code each match the table
    /// at every start (`check_native`, `check_native_find`).
    #[test]
    fn wide_native_code_answers_as_the_vm() {
        let mut seed = 0x6A09_E667_F3BC_C908;
        let (mut calls, mut matched, mut coded, mut checked) = (0usize, 0usize, 0usize, 0usize);
        for (p, units) in patterns() {
            for o in [
                0,
                CASELESS,
                MULTILINE,
                DOTALL,
                MULTILINE | CASELESS | DOTALL,
            ] {
                let re =
                    Regex::new_tiered_up(p.as_bytes(), &CompileOptions::with_options(o)).unwrap();
                let vm = Regex::new_tiered_up(
                    p.as_bytes(),
                    &CompileOptions {
                        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
                        ..CompileOptions::with_options(o)
                    },
                )
                .unwrap();
                assert!(re.jit_compile(&EXEC), "{p}: jit_compile");
                let (mut st, mut st2) = (MatchState::default(), MatchState::default());
                for k in 0..120 {
                    let n = (next(&mut seed) as usize) % 48;
                    let s: Vec<u8> = (0..n)
                        .map(|_| units[(next(&mut seed) as usize) % units.len()])
                        .collect();
                    let mo = MatchOptions::with_options(if k % 3 == 0 { ANCHORED } else { 0 });
                    let at = if s.is_empty() {
                        0
                    } else {
                        (next(&mut seed) as usize) % (s.len() + 1)
                    };
                    let mut a = [UNSET; 34];
                    let mut b = [UNSET; 34];
                    let ra = re.match_at(&s, at, &mo, &mut st, &mut a).map(|m| m.status);
                    let rb = vm.match_at(&s, at, &mo, &mut st2, &mut b).map(|m| m.status);
                    assert_eq!(
                        (ra, a),
                        (rb, b),
                        "{p} ({o:#x}) on {:?} at {at}",
                        String::from_utf8_lossy(&s)
                    );
                    calls += 1;
                    matched += usize::from(a[0] != UNSET);
                    if k % 20 == 0 {
                        if let Ok(Some(c)) = cg_pcre2::linear::native::check_native(&re, &EXEC, &s)
                        {
                            checked += c;
                        }
                        match cg_pcre2::linear::native::check_native_find(&re, &EXEC, &s) {
                            Ok(Some((c, _))) => checked += c,
                            Ok(None) => {}
                            Err(e) => panic!("{p} ({o:#x}): find code: {e}"),
                        }
                    }
                }
                coded += usize::from(cg_pcre2::linear::native::onepass_native(&re) == Some(true));
            }
        }
        assert!(
            coded >= 100 && matched > 500 && calls > 15_000 && checked > 10_000,
            "patterns with code, matches, calls and native starts checked: {coded}, {matched}, {calls}, {checked}"
        );
    }

    /// A 32-slot program's code (`Code<WIDE>`) declines the 16-slot calls:
    /// `Native::search` answers `None` and `NativeFind::find` answers
    /// `Found::Resume(at)`, each leaving the slots unset, at every start of
    /// subjects where the pattern matches there (the VM's anchored search),
    /// so neither call is read as no match where there is one.
    #[test]
    fn wide_code_declines_the_narrow_calls() {
        let (mut searched, mut found, mut matched) = (0usize, 0usize, 0usize);
        for (p, units) in patterns() {
            let re =
                Regex::new_tiered_up(p.as_bytes(), &CompileOptions::with_options(DOTALL)).unwrap();
            assert!(re.jit_compile(&EXEC), "{p}: jit_compile");
            let mut st = MatchState::default();
            let s: Vec<u8> = units
                .iter()
                .cycle()
                .take(3 * units.len())
                .copied()
                .collect();
            for at in 0..=s.len() {
                let mut ov = [UNSET; 34];
                let anchored = MatchOptions::with_options(ANCHORED);
                matched += usize::from(
                    re.match_at(&s, at, &anchored, &mut st, &mut ov)
                        .is_ok_and(|m| m.status == cg_pcre2::MatchStatus::Matched),
                );
                let mut out = [UNSET; SLOTS];
                if let Some(r) =
                    cg_pcre2::linear::native::native_search_once(&re, &EXEC, &s, at, &mut out)
                {
                    assert_eq!((r, out), (None, [UNSET; SLOTS]), "{p}: search at {at}");
                    searched += 1;
                }
                let mut out = [UNSET; SLOTS];
                if let Some(f) =
                    cg_pcre2::linear::native::native_find_once(&re, &EXEC, &s, at, &mut out)
                {
                    assert!(
                        matches!(f, Found::Resume(q) if q == at) && out == [UNSET; SLOTS],
                        "{p}: find at {at}: got = {f:?}, wanted = Resume({at})"
                    );
                    found += 1;
                }
            }
        }
        assert!(
            searched > 300 && found > 100 && matched > 50,
            "narrow searches, narrow finds and anchored matches: {searched}, {found}, {matched}"
        );
    }
}
