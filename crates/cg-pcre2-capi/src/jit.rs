//! JIT emulation (design 4.7): cg-pcre2 reports JIT available so consumers
//! stay on their common path, and emits machine code only for one-pass
//! tables, the dense DFA's forward tables and VM programs layer 1 of the
//! backtracking JIT encodes (JIT1.md statement 14). Every width (design
//! 4.9 rule 7) has the same emulation.
//!
//! - `pcre2_jit_compile` checks the option bits as upstream and records the
//!   requested modes in the code object. For the complete mode on an 8-bit
//!   pattern it also records the mapper (`make_native`): a one-pass table
//!   gets checked native code, and the native code's entry opens, from the
//!   eighth match call after it (`Regex::native_ask`, which may instead
//!   wait for a call past the gate) or the eighth search that runs the
//!   table (JIT1.md JS5), and a dense DFA's forward table once its walks
//!   have paid for it (DN1.md), and a VM program's once the match calls
//!   after it that reach the VM have done `MAKE_WORK` units of work
//!   (`vm::bt::bt_ask`, #2347; in test builds, by default, the second
//!   such call); nothing else is
//!   compiled, and nothing at all here.
//! - `pcre2_jit_match` checks that the mode it needs was recorded (as
//!   upstream: `PCRE2_ERROR_JIT_BADOPTION` otherwise), drops the option
//!   bits upstream's JIT ignores, adds `PCRE2_NO_UTF_CHECK` (upstream's
//!   JIT checks no UTF, #1253), and runs the normal match path
//!   ([`match_entry`]), so its results are `pcre2_match`'s with that
//!   option.
//! - JIT stacks are small magic-word objects that nothing reads.
//!   `pcre2_jit_stack_assign` stores its callback in the match context,
//!   and a JIT match calls it once, as upstream's does
//!   (`matching::jit_stack_call`); `pcre2_jit_free_unused_memory` does
//!   nothing.
//! - `pcre2_jit_compile` with `PCRE2_JIT_INVALID_UTF` sets
//!   `PCRE2_MATCH_INVALID_UTF` on a pattern compiled without it, as
//!   upstream does ([`record`]).
//! - `pcre2_jit_compile` records no mode for a `(*NO_JIT)` pattern, as
//!   upstream compiles none ([`record`]).

use core::ffi::{c_int, c_void};
use core::marker::PhantomData;
use core::ptr;
use core::sync::atomic::Ordering;

use cg_pcre2::codes;
use cg_pcre2::options::{
    DISABLE_RECURSELOOP_CHECK, MATCH_INVALID_UTF, NO_UTF_CHECK, PUBLIC_JIT_MATCH_OPTIONS,
};
use vstd::prelude::*;

use crate::code::{CCode, Code, CodeRef, header_in, header_modes, resolve_in};
use crate::context::{self, GeneralContext, MatchContext};
use crate::matching::{MatchData, match_entry, match_entry_checked};
use crate::object::{self, CObj, Memctl, Object};
use crate::width::{self, Unit};
use crate::{Pcre2Size, guard, guard_unprepared};

verus! {

// pcre2_jit_compile option bits (pcre2.h).
pub(crate) const JIT_COMPLETE: u32 = 0x0000_0001;
pub(crate) const JIT_PARTIAL_SOFT: u32 = 0x0000_0002;
pub(crate) const JIT_PARTIAL_HARD: u32 = 0x0000_0004;
/// Also the header's record that `pcre2_jit_compile` set
/// `PCRE2_MATCH_INVALID_UTF` on a pattern compiled without it ([`record`]).
pub(crate) const JIT_INVALID_UTF: u32 = 0x0000_0100;
const JIT_TEST_ALLOC: u32 = 0x0000_0200;

/// cg-pcre2's own bit in the header's mode word, beside
/// [`JIT_INVALID_UTF`]'s record: the pattern's `ARGOPTIONS` had no
/// `PCRE2_UTF` (a `(*UTF)` pattern), so the pattern compiled again with
/// `PCRE2_MATCH_INVALID_UTF`, whose argument options gain `PCRE2_UTF` too,
/// reports it without either. No caller's bit: `PUBLIC_JIT_COMPILE_OPTIONS`
/// refuses it.
pub(crate) const ARG_NO_UTF: u32 = 0x8000_0000;

/// The three matching modes a pattern can be JIT-compiled for.
const JIT_MODES: u32 = JIT_COMPLETE | JIT_PARTIAL_SOFT | JIT_PARTIAL_HARD;

/// The match options `pcre2_jit_match` passes on: upstream's
/// `PUBLIC_JIT_MATCH_OPTIONS`, and `PCRE2_DISABLE_RECURSELOOP_CHECK`.
/// Upstream's mask drops that bit too, but its JIT has no recursion-loop
/// check to disable: a loop runs into the match limit, or a branch after
/// it matches. The interpreter does have the check, so it keeps the bit
/// the caller gave.
const JIT_MATCH_OPTIONS: u32 = PUBLIC_JIT_MATCH_OPTIONS | DISABLE_RECURSELOOP_CHECK;

/// Upstream's `PUBLIC_JIT_COMPILE_OPTIONS`.
const PUBLIC_JIT_COMPILE_OPTIONS: u32 = JIT_MODES | JIT_INVALID_UTF;

// cg-pcre2's match option bits, outside `verus!`; their values are not
// stated (S-cc2).
#[verifier::external_body]
pub(crate) const PARTIAL_HARD: u32 = cg_pcre2::options::PARTIAL_HARD;
#[verifier::external_body]
pub(crate) const PARTIAL_SOFT: u32 = cg_pcre2::options::PARTIAL_SOFT;

} // verus!

verus! {

/// Upstream's `STACK_GROWTH_RATE`: `pcre2_jit_stack_create` refuses a
/// `maxsize` it could not round up to a multiple of this.
const STACK_GROWTH_RATE: usize = 8192;

/// The bytes cg-pcre2 keeps for a JIT-compiled pattern: the recorded mode
/// word, a `u32`. `PCRE2_INFO_JITSIZE` reports this once any mode is recorded and
/// 0 before (PHP takes its `pcre2_jit_match` path only on a non-zero size).
pub(crate) const JIT_STATE_SIZE: usize = 4;

/// The modes recorded on `code`: its header's mode word.
#[inline(always)]
fn recorded_modes<U: Unit>(code: &CodeRef<'_, U>) -> u32 {
    header_modes(code.header())
}

/// Records `options` on `code` (`code.jit_modes().fetch_or(options,
/// Relaxed)`).
///
/// Trusted (S-cr5): an atomic read-modify-write, outside verus!.
#[verifier::external_body]
#[inline(always)]
fn add_modes<U: Unit>(code: &CodeRef<'_, U>, options: u32) {
    code.jit_modes().fetch_or(options, Ordering::Relaxed);
}

/// The pattern's compile options (`code.regex().info().all_options`).
#[inline(always)]
fn all_options<U: Unit>(code: &CodeRef<'_, U>) -> u32 {
    code.regex().info_current().all_options
}

/// `PCRE2_INFO_JITSIZE` for `code`: 0 until `pcre2_jit_compile` recorded a
/// mode, then cg-pcre2's own non-zero size (design 2: sizes may differ).
pub(crate) fn jit_size<U: Unit>(code: &CodeRef<'_, U>) -> (r: Pcre2Size)
    ensures
        r == 0 || r == JIT_STATE_SIZE,
{
    if recorded_modes(code) & JIT_MODES == 0 {
        0
    } else {
        JIT_STATE_SIZE
    }
}

/// Records the mapper for `code`'s native code where cg-pcre2 has it (a
/// one-pass table on aarch64, made by the eighth call or the first search
/// that runs it; `exec`), for the complete mode. Results never depend
/// on it, so a pattern without it, a host that refuses executable
/// memory, or a run under Miri (which cannot run machine code) matches as
/// before.
///
/// Trusted (S-jit-1 to S-jit-4): the native code answers as the table.
#[verifier::external_body]
fn make_native<U: Unit>(code: &CodeRef<'_, U>) {
    #[cfg(all(feature = "jit", not(miri)))]
    let _ = code.regex().jit_compile(&crate::exec::EXEC);
    #[cfg(not(all(feature = "jit", not(miri))))]
    let _ = code;
}

/// Records `options` (already checked against
/// `PUBLIC_JIT_COMPILE_OPTIONS`) on the code object at `p`, resolved as
/// `code`.
///
/// `PCRE2_JIT_INVALID_UTF` sets `PCRE2_MATCH_INVALID_UTF` on a pattern
/// compiled without it, as upstream's does: the pattern is compiled again
/// with it where that changes a match ([`crate::code::add_invalid_utf`]), and
/// the header records it in the `PCRE2_JIT_INVALID_UTF` bit, which is set
/// only then, with [`ARG_NO_UTF`] for a pattern whose argument options
/// had no `PCRE2_UTF`. With the option already set, the bit is not
/// recorded.
/// Upstream's one stateful rule: `PCRE2_JIT_INVALID_UTF` on a pattern
/// without the option, after a mode was already compiled without it, is
/// `PCRE2_ERROR_JIT_BADOPTION`, and changes nothing. A failed compile
/// (`PCRE2_ERROR_NOMEMORY`) records nothing.
///
/// A `(*NO_JIT)` pattern gets no mode, as upstream compiles none for it
/// after the `PCRE2_JIT_INVALID_UTF` step: `PCRE2_INFO_JITSIZE` stays 0
/// and `pcre2_jit_match` is `PCRE2_ERROR_JIT_BADOPTION`.
fn record<U: Unit>(p: *const Code<U>, code: &CodeRef<'_, U>, options: u32) -> (r: c_int)
    ensures
        r == 0 || r == codes::ERROR_JIT_BADOPTION || r == codes::ERROR_NOMEMORY || r == codes::ERROR_INTERNAL,
        options & JIT_INVALID_UTF == 0 ==> r == 0,
{
    let modes = if code.regex().info_current().no_jit {
        0
    } else {
        JIT_MODES
    };
    let recorded = recorded_modes(code);
    let invalid = all_options(code) & MATCH_INVALID_UTF != 0 || recorded & JIT_INVALID_UTF != 0;
    if options & JIT_INVALID_UTF == 0 || invalid {
        add_modes(code, options & modes);
        return 0;
    }
    if recorded & JIT_MODES != 0 {
        return codes::ERROR_JIT_BADOPTION;
    }
    let no_utf = if code.regex().info_current().arg_options & cg_pcre2::options::UTF == 0 {
        ARG_NO_UTF
    } else {
        0
    };
    let rc = crate::code::add_invalid_utf(p, code);
    if rc != 0 {
        return rc;
    }
    add_modes(code, options & (modes | JIT_INVALID_UTF) | no_utf);
    0
}

/// `pcre2_jit_compile`'s body, in upstream's order: `PCRE2_JIT_TEST_ALLOC`
/// alone succeeds whatever `code` is, and with other bits is
/// `PCRE2_ERROR_JIT_BADOPTION`; then NULL code is `PCRE2_ERROR_NULL`,
/// unknown bits `PCRE2_ERROR_JIT_BADOPTION`, and a foreign code
/// `PCRE2_ERROR_BADMAGIC`.
fn jit_compile_in<U: Unit>(code: *const Code<U>, options: u32, Tracked(c): Tracked<&CCode<U>>) -> (r: c_int)
    requires
        c.ptr() == code,
    ensures
        options & JIT_TEST_ALLOC != 0 ==> r == (if options == JIT_TEST_ALLOC { 0 } else { codes::ERROR_JIT_BADOPTION }),
        options & JIT_TEST_ALLOC == 0 && code@.addr == 0 ==> r == codes::ERROR_NULL,
        options & JIT_TEST_ALLOC == 0 && code@.addr != 0 && options & !PUBLIC_JIT_COMPILE_OPTIONS != 0 ==> r
            == codes::ERROR_JIT_BADOPTION,
        options & JIT_TEST_ALLOC == 0 && code@.addr != 0 && options & !PUBLIC_JIT_COMPILE_OPTIONS == 0 && !c.is_live()
            ==> r == codes::ERROR_BADMAGIC,
{
    if options & JIT_TEST_ALLOC != 0 {
        return if options == JIT_TEST_ALLOC {
            0
        } else {
            codes::ERROR_JIT_BADOPTION
        };
    }
    if code.is_null() {
        return codes::ERROR_NULL;
    }
    if options & !PUBLIC_JIT_COMPILE_OPTIONS != 0 {
        return codes::ERROR_JIT_BADOPTION;
    }
    // The mode word is atomic, so a shared borrow is enough even while
    // other threads match.
    match resolve_in(code, Tracked(c)) {
        Ok(cr) => {
            let r = record(code, &cr, options);
            if r == 0 && options & JIT_COMPLETE != 0 && !cr.regex().info_current().no_jit {
                if options & JIT_INVALID_UTF == 0 {
                    make_native(&cr);
                } else if let Ok(now) = resolve_in(code, Tracked(c)) {
                    // `record` may have given the code object a pattern
                    // compiled again, which is the one to map.
                    make_native(&now);
                }
            }
            r
        },
        Err(rc) => rc,
    }
}

/// The body of `pcre2_jit_compile`.
///
/// # Safety
///
/// As the exports below.
unsafe fn jit_compile<U: Unit>(code: *mut Code<U>, options: u32) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        let p = code.cast_const();
        // SAFETY: the caller contract is c_code's.
        jit_compile_in(p, options, unsafe { crate::code::c_code(p) })
    })
}

} // verus!

// JIT_STATE_SIZE is the mode word's size.
const _: () = assert!(JIT_STATE_SIZE == size_of::<u32>());

verus! {

/// The `PCRE2_JIT_*` mode a match with `options` needs, as upstream picks
/// it: hard partial over soft over complete.
pub(crate) fn mode_for(options: u32) -> (r: u32)
    ensures
        r == JIT_PARTIAL_HARD <==> options & PARTIAL_HARD != 0,
        r == JIT_PARTIAL_SOFT <==> options & PARTIAL_HARD == 0 && options & PARTIAL_SOFT != 0,
        r == JIT_COMPLETE <==> options & PARTIAL_HARD == 0 && options & PARTIAL_SOFT == 0,
{
    // The complete mode first: one test on the common path.
    if options & PARTIAL_HARD == 0 && options & PARTIAL_SOFT == 0 {
        JIT_COMPLETE
    } else if options & PARTIAL_HARD != 0 {
        JIT_PARTIAL_HARD
    } else {
        JIT_PARTIAL_SOFT
    }
}

} // verus!

verus! {

/// The body of `pcre2_jit_match`.
///
/// # Safety
///
/// As the exports below.
unsafe fn jit_match<U: Unit>(
    code: *const Code<U>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    match_data: *mut MatchData<U>,
    mcontext: *mut MatchContext<U>,
) -> c_int {
    guard_unprepared(codes::ERROR_INTERNAL, || {
        let options = options & JIT_MATCH_OPTIONS;
        proof {
            assert(JIT_MATCH_OPTIONS & crate::matching::BY_DFA == 0) by (compute);
            assert(JIT_MATCH_OPTIONS & !cg_pcre2::options::PUBLIC_MATCH_OPTIONS == 0) by (compute);
        }
        // SAFETY: the caller contract is c_code's.
        let c = unsafe { crate::code::c_code(code) };
        // The modes live in the header, so a recorded mode needs no
        // registry lookup, and the match goes on from the checked header.
        // An unrecorded one is refused only for a code object that
        // resolves; for one that does not, match_entry reports why. The
        // lookup may make a RandomState (guard_unprepared).
        if let Ok(header) = header_in(code, c) {
            let modes = header_modes(header);
            if modes & mode_for(options) != 0 {
                // No UTF check, as upstream's JIT (pcre2jit(3)). Under
                // `PCRE2_MATCH_INVALID_UTF` the option changes nothing.
                let options = options | NO_UTF_CHECK;
                // SAFETY: caller contract; `header` is `c`'s, checked.
                return unsafe {
                    match_entry_checked(
                        code,
                        header,
                        subject,
                        length,
                        start_offset,
                        options,
                        JIT_MATCH_OPTIONS,
                        match_data,
                        mcontext.cast_const(),
                        c,
                    )
                };
            }
            crate::prepare_cancel();
            if resolve_in(code, c).is_ok() {
                // SAFETY: the caller contract is c_object_mut's; as for the code.
                let m = unsafe { object::c_object_mut(match_data) };
                if let Ok(md) = object::get_mut_in(match_data, m) {
                    md.rc = codes::ERROR_JIT_BADOPTION;
                    return codes::ERROR_JIT_BADOPTION;
                }
            }
        }
        // SAFETY: caller contract.
        unsafe {
            match_entry(
                code,
                subject,
                length,
                start_offset,
                options,
                JIT_MATCH_OPTIONS,
                match_data,
                mcontext.cast_const(),
            )
        }
    })
}

} // verus!

verus! {

/// `pcre2_jit_stack` of the width of `U`: opaque to C, and never read; it
/// exists so that consumers that create, assign and free one work
/// unchanged.
#[repr(C)]
#[derive(Debug)]
pub struct JitStack<U = u8> {
    magic: u64,
    memctl: Memctl,
    unit: PhantomData<U>,
}

/// `pcre2_jit_stack_create`'s body: NULL for a zero size, a `maxsize`
/// that cannot be rounded up to `STACK_GROWTH_RATE`, or a foreign general
/// context; otherwise a stack from the context's allocator.
fn jit_stack_create_in<U: Unit>(
    startsize: usize,
    maxsize: usize,
    gcontext: *const GeneralContext<U>,
    Tracked(g): Tracked<&CObj<GeneralContext<U>>>,
) -> (r: *mut JitStack<U>)
    where JitStack<U>: Object, GeneralContext<U>: Object,
    requires
        g.ptr() == gcontext as *mut GeneralContext<U>,
    ensures
        startsize == 0 || maxsize == 0 || maxsize > usize::MAX - STACK_GROWTH_RATE ==> r@.addr == 0,
        gcontext@.addr != 0 && !g.is_live() ==> r@.addr == 0,
{
    if startsize == 0 || maxsize == 0 || maxsize > usize::MAX - STACK_GROWTH_RATE {
        return ptr::null_mut();
    }
    match context::memctl_of_in(gcontext, Tracked(g)) {
        Ok(memctl) => object::into_raw(JitStack::<U> { magic: JitStack::<U>::MAGIC, memctl, unit: PhantomData }),
        Err(_) => ptr::null_mut(),
    }
}

} // verus!

verus! {

// SAFETY: #[repr(C)], and the first field is the u64 magic word, set to
// MAGIC on creation and only ever changed by object::free.
unsafe impl<U: Unit> Object for JitStack<U> {
    // Its value is the bytes below; verified code only compares it
    // (verus/theorems/SH1.md, S-cr20).
    #[verifier::external_body]
    const MAGIC: u64 = width::magic(*b"pcre3js", U::TAG);

    closed spec fn spec_memctl(&self) -> Memctl {
        self.memctl
    }

    fn memctl(&self) -> Memctl {
        self.memctl
    }
}

} // verus!

/// `pcre2_jit_callback`: `pcre2_jit_stack *(*)(void *)`.
pub type JitCallback<U = u8> = unsafe extern "C" fn(*mut c_void) -> *mut JitStack<U>;

width::fn_ptr! {
    /// A [`JitCallback`] of code units `U` as a value verified code can
    /// move (`ExJitCallbackPtr`); [`crate::callout::call_jit_stack`]
    /// calls it.
    pub struct JitCallbackPtr<U>(JitCallback<U>);
}

verus! {

// A C function pointer, which Verus does not model: verified code moves
// it as an opaque value (S-rf3). Ordinary builds never construct this.
// Verus asks a proxy to be as visible as its type, which is `pub` as the
// exports name it.
#[doc(hidden)]
#[allow(dead_code, missing_debug_implementations)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(U)]
pub struct ExJitCallbackPtr<U>(JitCallbackPtr<U>);

/// The body of `pcre2_jit_stack_create`.
///
/// # Safety
///
/// As the exports below.
unsafe fn jit_stack_create<U: Unit>(
    startsize: usize,
    maxsize: usize,
    gcontext: *mut GeneralContext<U>,
) -> *mut JitStack<U> {
    guard(ptr::null_mut(), || {
        let g = gcontext.cast_const();
        // SAFETY: the caller contract is c_object's.
        jit_stack_create_in(startsize, maxsize, g, unsafe { object::c_object(g) })
    })
}

/// The body of `pcre2_jit_stack_assign`: the match context keeps the
/// callback and its data ([`context::set_jit_stack`]).
///
/// # Safety
///
/// As the exports below.
unsafe fn jit_stack_assign<U: Unit>(
    mcontext: *mut MatchContext<U>,
    callback: Option<JitCallbackPtr<U>>,
    callback_data: *mut c_void,
) {
    // SAFETY: caller contract.
    unsafe { context::set_jit_stack(mcontext, callback, callback_data) }
}

/// The body of `pcre2_jit_stack_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn jit_stack_free<U: Unit>(jit_stack: *mut JitStack<U>) {
    guard((), || {
        // SAFETY: the caller contract is c_object_owned's.
        object::free_in(jit_stack, unsafe { object::c_object_owned(jit_stack) })
    })
}

/// The body of `pcre2_jit_free_unused_memory`: nothing.
///
/// # Safety
///
/// None: the argument is not read.
unsafe fn jit_free_unused_memory<U: Unit>(_gcontext: *mut GeneralContext<U>) {}

} // verus!

width::exports! {
    /// `int pcre2_jit_compile(pcre2_code *code, uint32_t options)`
    ///
    /// Upstream's checks, in its order: `PCRE2_JIT_TEST_ALLOC` alone
    /// succeeds (the code is ignored and may be NULL) and with other bits
    /// is `PCRE2_ERROR_JIT_BADOPTION`; NULL `code` is `PCRE2_ERROR_NULL`;
    /// bits outside `PUBLIC_JIT_COMPILE_OPTIONS` are
    /// `PCRE2_ERROR_JIT_BADOPTION`. cg-pcre2 also refuses a pointer without
    /// the code magic word of the width (`PCRE2_ERROR_BADMAGIC`). Then the
    /// modes are recorded and 0 returned.
    ///
    /// # Safety
    ///
    /// `code` is NULL or a live code object from this library.
    fn jit_compile [pcre2_jit_compile_8, pcre2_jit_compile_16, pcre2_jit_compile_32]
        (code: *mut Code<U>, options: u32) -> c_int;

    /// `int pcre2_jit_match(const pcre2_code *code, PCRE2_SPTR subject, PCRE2_SIZE length,
    ///   PCRE2_SIZE startoffset, uint32_t options, pcre2_match_data *match_data,
    ///   pcre2_match_context *mcontext)`
    ///
    /// As upstream, option bits outside `PUBLIC_JIT_MATCH_OPTIONS` (for
    /// example `PCRE2_ANCHORED` and `PCRE2_NO_JIT`) are ignored, and a mode
    /// `pcre2_jit_compile` did not record is `PCRE2_ERROR_JIT_BADOPTION`
    /// (also stored in the match data). Then the match runs through
    /// `pcre2_match`'s path with all of its argument checks, which
    /// upstream's fast path skips: NULL match data or code is
    /// `PCRE2_ERROR_NULL` rather than a crash, a code object of another
    /// width is `PCRE2_ERROR_BADMODE` (as `pcre2_match`) and other objects
    /// of another width `PCRE2_ERROR_BADMAGIC`, and `PCRE2_ZERO_TERMINATED`
    /// is measured.
    ///
    /// # Safety
    ///
    /// As `pcre2_match`: `code` and `match_data` are NULL or live objects
    /// from this library, `match_data` not in use by another thread;
    /// `subject` points to `length` code units, or to a string ending in
    /// a zero unit when `length` is `PCRE2_ZERO_TERMINATED`; `mcontext` is
    /// NULL or a live match context from this library.
    fn jit_match [pcre2_jit_match_8, pcre2_jit_match_16, pcre2_jit_match_32] (
        code: *const Code<U>,
        subject: *const U,
        length: Pcre2Size,
        start_offset: Pcre2Size,
        options: u32,
        match_data: *mut MatchData<U>,
        mcontext: *mut MatchContext<U>,
    ) -> c_int;

    /// `pcre2_jit_stack *pcre2_jit_stack_create(size_t startsize, size_t maxsize,
    ///   pcre2_general_context *gcontext)`
    ///
    /// NULL for the sizes upstream refuses (either 0, or `maxsize` too
    /// large to round up), for a general context without its magic word
    /// (or of another width), and when the allocator fails. The block
    /// comes from the general context's allocator, as upstream's does; no
    /// stack memory is reserved.
    ///
    /// # Safety
    ///
    /// `gcontext` is NULL or a live general context from this library.
    fn jit_stack_create [
        pcre2_jit_stack_create_8,
        pcre2_jit_stack_create_16,
        pcre2_jit_stack_create_32
    ] (startsize: usize, maxsize: usize, gcontext: *mut GeneralContext<U>) -> *mut JitStack<U>;

    /// `void pcre2_jit_stack_assign(pcre2_match_context *mcontext,
    ///   pcre2_jit_callback callback, void *callback_data)`
    ///
    /// Stores the callback and its data in the match context (NULL is
    /// ignored). A JIT match calls the callback once, as upstream's does,
    /// and uses no stack it returns: the native code keeps its own frames
    /// (design 4.7).
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library.
    fn jit_stack_assign [
        pcre2_jit_stack_assign_8,
        pcre2_jit_stack_assign_16,
        pcre2_jit_stack_assign_32
    ] (
        mcontext: *mut MatchContext<U>,
        callback: Option<JitCallbackPtr<U>>,
        callback_data: *mut c_void,
    );

    /// `void pcre2_jit_stack_free(pcre2_jit_stack *jit_stack)`
    ///
    /// NULL is accepted, as upstream; a pointer without the JIT stack magic
    /// word of the width (foreign, already freed, or of another width) is
    /// ignored rather than freed.
    ///
    /// # Safety
    ///
    /// `jit_stack` is NULL or a JIT stack from this library that is not
    /// used again.
    fn jit_stack_free [pcre2_jit_stack_free_8, pcre2_jit_stack_free_16, pcre2_jit_stack_free_32]
        (jit_stack: *mut JitStack<U>);

    /// `void pcre2_jit_free_unused_memory(pcre2_general_context *gcontext)`
    ///
    /// Does nothing: there is no executable memory to release.
    ///
    /// # Safety
    ///
    /// None: the argument is not read.
    fn jit_free_unused_memory [
        pcre2_jit_free_unused_memory_8,
        pcre2_jit_free_unused_memory_16,
        pcre2_jit_free_unused_memory_32
    ] (gcontext: *mut GeneralContext<U>);
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests {
    use super::*;
    use crate::code::{pcre2_code_copy_8, pcre2_code_free_8};
    use crate::context::{
        pcre2_general_context_create_8, pcre2_general_context_free_8, pcre2_match_context_create_8,
        pcre2_match_context_free_8, pcre2_set_match_limit_8,
    };
    use crate::matching::{
        pcre2_get_ovector_pointer_8, pcre2_match_8, pcre2_match_data_create_8,
        pcre2_match_data_free_8,
    };
    use crate::object::tests::{Counts, counting_free, counting_malloc};
    use crate::object::{DEAD_MAGIC, FreePtr, MallocPtr};
    use cg_pcre2::options::{ANCHORED, MULTILINE, NO_UTF_CHECK, NOTEMPTY_ATSTART};
    use cg_pcre2::{CompileOptions, Regex};

    fn compile_with(pattern: &[u8], options: u32) -> *mut Code {
        compile_extra(pattern, options, 0)
    }

    /// [`compile_with`] with `PCRE2_EXTRA_*` options `extra`.
    fn compile_extra(pattern: &[u8], options: u32, extra: u32) -> *mut Code {
        let opts = CompileOptions {
            options,
            extra_options: extra,
            ..CompileOptions::default()
        };
        let re = Regex::new_tiered_up(pattern, &opts).expect("pattern compiles");
        Code::raw_for_tests(re)
    }

    fn compile(pattern: &[u8]) -> *mut Code {
        compile_with(pattern, 0)
    }

    /// A program whose native code is per attempt only (`Bt::looks`)
    /// takes native attempts on the plain route (#1902), and answers as
    /// without the JIT at every start: no call leaves the plain route
    /// (`engine::full_routes`), and the native code runs.
    #[cfg(not(miri))]
    #[test]
    fn a_per_attempt_program_takes_native_attempts_on_the_plain_route() {
        use cg_pcre2::options::NO_JIT;
        let subs: [&[u8]; 4] = [b"abc 123;x", b";;ab;", b"aabb ab b", b""];
        for p in [
            &br"(*sr:\d)"[..],
            br"(*sr:\d+)",
            br"(?>\d+)",
            br"\w+(?=;)",
            br"(a(?1)?b)",
            br"(a)(?<=b(?1))",
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for s in subs {
                    let _ = run(pcre2_match_8, code, s, 0, 0);
                }
                let mut want = Vec::new();
                let f0 = Regex::full_routes();
                for s in subs {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                assert_eq!(Regex::full_routes(), f0, "{pat}: no JIT, the plain route");
                let (r0, f1) = (Regex::bt_runs(), Regex::full_routes());
                let mut got = Vec::new();
                for s in subs {
                    for start in 0..=s.len() {
                        got.push(run(pcre2_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(Regex::full_routes(), f1, "{pat}: JIT, the plain route");
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// The VM program's code (`vm::bt::bt_ask`) of a pattern and the
    /// thread's native runs.
    fn bt_state(code: *mut Code) -> (Option<bool>, u32) {
        // SAFETY: tests pass live code objects.
        let native = unsafe { crate::code::resolve(code.cast_const()) }
            .unwrap()
            .regex()
            .bt_native();
        (native, Regex::bt_runs())
    }

    /// With the make gate on (#2347), the code is made only on the call
    /// whose VM work, counted from the second call that asks, reaches the
    /// threshold: no call before it makes code or runs native code, and
    /// the calls after it run it. A call's work is the subject past its
    /// start offset, so a nonzero offset moves the make call later. Every
    /// call answers as without the JIT.
    #[cfg(not(miri))]
    #[test]
    fn the_code_is_made_once_the_vm_work_reaches_the_threshold() {
        use cg_pcre2::options::NO_JIT;
        let at = Regex::bt_make_gate_for_tests(true);
        for (p, s, start) in [
            (&br"(\w+) \1"[..], &b"the quick brown fox fox"[..], 0),
            (&br"(\w+) \1"[..], &b"the quick brown fox fox"[..], 4),
            (br"(foo|bar)\d+\1", b"xx foo12bar bar34foo", 0),
            (br"(foo|bar)\d+\1", b"xx foo12bar bar34foo", 3),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
            let per = (s.len() - start) as u64 + 6;
            // The first call asks and counts nothing; the make call is the
            // one whose work brings the sum to the threshold.
            let make = 1 + at.div_ceil(per);
            for call in 1..=make + 3 {
                let want = run(pcre2_match_8, code, s, start, NO_JIT);
                let (_, r0) = bt_state(code);
                assert_eq!(
                    run(pcre2_jit_match_8, code, s, start, 0),
                    want,
                    "{pat} from {start}: call {call}"
                );
                let (native, r1) = bt_state(code);
                if call < make {
                    assert_eq!(
                        native, None,
                        "{pat}: no code before call {make} (call {call})"
                    );
                    assert_eq!(r1, r0, "{pat}: no native run before the code (call {call})");
                } else if maps_linear() {
                    assert_eq!(
                        native,
                        Some(true),
                        "{pat}: code from call {make} (call {call})"
                    );
                    if call > make {
                        assert!(r1 > r0, "{pat}: native runs after the make (call {call})");
                    }
                }
            }
            // SAFETY: live code.
            unsafe { pcre2_code_free_8(code) };
        }
        Regex::bt_make_gate_for_tests(false);
    }

    /// With the make gate on (#2347), a call that cannot run native code
    /// (`PCRE2_NO_JIT`, partial matching) neither makes the code nor
    /// counts toward it, however much work it does: after many such
    /// calls, the code is made on the same call of the others as for a
    /// fresh pattern.
    #[cfg(not(miri))]
    #[test]
    fn a_call_that_cannot_run_native_code_neither_makes_nor_counts() {
        use cg_pcre2::options::{NO_JIT, PARTIAL_HARD, PARTIAL_SOFT};
        let at = Regex::bt_make_gate_for_tests(true);
        let p = br"(\w+) \1";
        let s: &[u8] = b"the quick brown fox fox";
        let code = compile(p);
        // SAFETY: live code until the free below.
        unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
        let per = s.len() as u64 + 6;
        let r0 = Regex::bt_runs();
        for call in 0..4 * at.div_ceil(per) {
            for opt in [NO_JIT, PARTIAL_SOFT, PARTIAL_HARD] {
                let _ = run(pcre2_match_8, code, s, 0, opt);
                assert_eq!(bt_state(code), (None, r0), "no code (call {call})");
            }
        }
        let make = 1 + at.div_ceil(per);
        for call in 1..=make {
            let want = run(pcre2_match_8, code, s, 0, NO_JIT);
            assert_eq!(run(pcre2_jit_match_8, code, s, 0, 0), want, "call {call}");
            let native = bt_state(code).0;
            if call < make {
                assert_eq!(native, None, "no code before call {make} (call {call})");
            } else if maps_linear() {
                assert_eq!(native, Some(true), "code on call {make}");
            }
        }
        // SAFETY: live code.
        unsafe { pcre2_code_free_8(code) };
        Regex::bt_make_gate_for_tests(false);
    }

    /// With the make gate on (#2347), a call with a callout handler on a
    /// pattern with callout points (`engine::run_vm`'s `calls_out`) neither
    /// makes the code nor counts toward it: after many such calls, the
    /// calls without a handler make the code on the same call as for a
    /// fresh pattern. Every call answers as without the JIT.
    #[cfg(not(miri))]
    #[test]
    fn a_call_with_a_callout_handler_neither_makes_nor_counts() {
        use crate::context::pcre2_set_callout_8;
        use cg_pcre2::options::NO_JIT;
        /// Counts the callouts in the `u32` the data points at.
        unsafe extern "C-unwind" fn counts(_block: *mut c_void, data: *mut c_void) -> c_int {
            // SAFETY: the test passes a live `u32`.
            unsafe { *data.cast::<u32>() += 1 };
            0
        }
        let at = Regex::bt_make_gate_for_tests(true);
        let p = br"(?C1)(\w+) \1";
        let s: &[u8] = b"the quick brown fox fox";
        let code = compile(p);
        let per = s.len() as u64 + 6;
        // SAFETY: live code, context and count until freed below; `count`
        // outlives every call that may call back.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            let count: *mut u32 = Box::into_raw(Box::new(0u32));
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            assert_eq!(
                pcre2_set_callout_8(mc, Some(crate::context::CalloutPtr(counts)), count.cast()),
                0
            );
            let r0 = Regex::bt_runs();
            for call in 0..4 * at.div_ceil(per) {
                let want = run_in(pcre2_match_8, code, s, 0, NO_JIT, mc);
                assert_eq!(
                    run_in(pcre2_match_8, code, s, 0, 0, mc),
                    want,
                    "call {call}"
                );
                assert_eq!(bt_state(code), (None, r0), "no code (call {call})");
            }
            assert!(count.read() > 0, "the handler was called");
            let make = 1 + at.div_ceil(per);
            for call in 1..=make {
                let want = run(pcre2_match_8, code, s, 0, NO_JIT);
                assert_eq!(run(pcre2_jit_match_8, code, s, 0, 0), want, "call {call}");
                let native = bt_state(code).0;
                if call < make {
                    assert_eq!(native, None, "no code before call {make} (call {call})");
                } else if maps_linear() {
                    assert_eq!(native, Some(true), "code on call {make}");
                }
            }
            pcre2_match_context_free_8(mc);
            drop(Box::from_raw(count));
            pcre2_code_free_8(code);
        }
        Regex::bt_make_gate_for_tests(false);
    }

    /// A UTF program with a counted backreference over a wide caseless
    /// group, and after it a lone `.` (BT-wany, #1971), gets code from its
    /// wide view's copy (BT-refu-wide-cv, #1924),
    /// which decodes wide characters: it runs at starts on a unit at or
    /// above 0x80 (`vm::bt::attempt_in`), and answers as without the JIT
    /// at every start.
    #[cfg(not(miri))]
    #[test]
    fn wide_view_counted_programs_run_native_code_at_wide_starts() {
        use cg_pcre2::options::{CASELESS, NO_JIT, UTF};
        let subs: [&str; 4] = [
            "\u{b5}\u{39c}\u{3bc}",
            "ΣΆΜΟΣ σάμος σάμοσ.",
            "\u{23a}\u{2c65}\u{23a}x y",
            "",
        ];
        for p in [
            &br"^(\x{00b5})\1{2}$"[..],
            "(ΣΆΜΟΣ) \\1*".as_bytes(),
            br"(\x{23a})\1{0,3}x",
            // BT-wany (#1971): a lone `.` after the count, the view's
            // `AnyWide`.
            br"^(\x{23a})\1*(.)",
            br"^(\x{23a})\1*(....)",
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF | CASELESS);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                // Starts at character boundaries only: `pcre2_jit_match`
                // does not check the offset, as upstream's does not.
                let starts = |s: &str| {
                    (0..=s.len())
                        .filter(|&i| s.is_char_boundary(i))
                        .collect::<Vec<_>>()
                };
                let mut want = Vec::new();
                for s in subs {
                    for start in starts(s) {
                        want.push(run(pcre2_match_8, code, s.as_bytes(), start, NO_JIT));
                    }
                }
                let mut got = Vec::new();
                for s in subs {
                    for start in starts(s) {
                        got.push(run(pcre2_jit_match_8, code, s.as_bytes(), start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                // Each call's first start is on a unit at or above 0x80
                // (the third matches there), so a native run is one at a
                // wide start.
                let r0 = Regex::bt_runs();
                for s in [
                    "\u{b5}\u{39c}\u{3bc}\u{39c}",
                    "ΣΆΜΟΣσάμος",
                    "\u{23a}\u{2c65}\u{23a}x",
                ] {
                    let _ = run(pcre2_jit_match_8, code, s.as_bytes(), 0, 0);
                }
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(Regex::bt_runs() > r0, "{pat}: native runs at wide starts");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A UTF program with a lone `\R` gets code from its wide view's copy
    /// (BT-R-utf, #1784), whose `NlWide` matches CR, LF, CR LF, VT, FF,
    /// U+0085, U+2028 and U+2029 (not under `(*BSR_ANYCRLF)` the last
    /// five), and answers as without the JIT at every start: on malformed
    /// subjects under `PCRE2_NO_UTF_CHECK` too (a lone 0x85, cut
    /// sequences at the end). The program is not plain (`spec_nl::plain_nl`:
    /// it has a `\R`) but its view is, so the code's status 0 is no match
    /// (`btcall::nl_blk`), as a subject that does not match shows; a
    /// condition or a counted group beside it makes a view that is not
    /// plain either, whose code is laid out with verbs; and a
    /// `(*COMMIT)` beside it still cuts the search (the code's verb
    /// outcome is read).
    #[cfg(not(miri))]
    #[test]
    fn a_lone_utf_newline_runs_native_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let valid: [&str; 9] = [
            "a\rb a\nb a\r\nb a\u{b}b a\u{c}b",
            "a\u{85}b a\u{2028}b a\u{2029}b",
            "a\u{84}b a\u{2027}b a\u{202a}b a\u{2068}b",
            "\u{e9}\r\n\u{85}\u{2029}x",
            "a\n\rb ab",
            "a\nxa\nb",
            "a\u{2028}xa\u{2028}b",
            "a\rc bc a\u{2029}c a\na\r\nb a\u{2028}a\u{85}a\u{b}b",
            "",
        ];
        let malformed: [&[u8]; 5] = [
            b"a\x85b",
            b"a\xc2",
            b"a\xe2\x80",
            b"a\xc2b a\xe2\x80b a\xe2\x80\xa8b",
            b"\xc2\x85\x85\r\n\xe2\x80\xa9b",
        ];
        // The third column: whether the program gets native code. A verb
        // beside a UTF `\R` keeps the VM (the wide view takes no verb,
        // `btwide::wcv_x`), and a UTF verb program without one keeps its
        // own native code, whose verb outcome is read (`Bt::verbs`).
        for (p, nomatch, native_want) in [
            (&br"a\Rb"[..], Some("ab a\u{84}b"), true),
            (br"(*BSR_ANYCRLF)a\Rb", Some("a\u{85}b a\u{2028}b"), true),
            (br"^\R", Some("a\n"), true),
            (br"\R\R", Some("a\nb\u{2028}c"), true),
            (br"(?:a|\R)b", None, true),
            // Views that are not plain (a condition, a counted group):
            // their code is laid out with verbs (`BtPlan::verbs`).
            (br"(a)?(?(1)\R|b)c", Some("ac b\nc a\u{2028}"), true),
            (br"(?:a\R){2,3}b", Some("a\nb a\u{85}a\u{84}b"), true),
            (br"(*COMMIT)a\Rb", Some("a\nxa\nb"), false),
            (br"(*COMMIT)a\nb", Some("a\nxa\nb"), true),
            (br"(*COMMIT)a\x{2028}b", Some("a\u{2028}xa\u{2028}b"), true),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let starts = |s: &str| {
                    (0..=s.len())
                        .filter(|&i| s.is_char_boundary(i))
                        .collect::<Vec<_>>()
                };
                let mut want = Vec::new();
                let mut got = Vec::new();
                let r0 = Regex::bt_runs();
                for s in valid {
                    for start in starts(s) {
                        want.push(run(pcre2_match_8, code, s.as_bytes(), start, NO_JIT));
                        got.push(run(pcre2_jit_match_8, code, s.as_bytes(), start, 0));
                    }
                }
                for s in malformed {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT | NO_UTF_CHECK));
                        got.push(run(pcre2_match_8, code, s, start, NO_UTF_CHECK));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                if let Some(s) = nomatch {
                    let w = run(pcre2_match_8, code, s.as_bytes(), 0, NO_JIT);
                    assert!(w.0 < 0, "{pat}: {s:?} matches");
                    assert_eq!(
                        run(pcre2_jit_match_8, code, s.as_bytes(), 0, 0),
                        w,
                        "{pat}: no match"
                    );
                }
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(native_want), "{pat}: native code");
                    assert_eq!(Regex::bt_runs() > r0, native_want, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// `.` under `(*CRLF)` outside UTF mode gets native code (BT-crlf,
    /// #2278) that fails at a CR before an LF and takes a lone CR, a lone
    /// LF and a CR at the end, answering as without the JIT at every
    /// start, through `pcre2_match` and `pcre2_jit_match`. A program with
    /// a capture runs it per attempt; `(*CRLF)a.b`, a stateless program,
    /// has code for the native searches only, which the driver's CRLF
    /// advance keeps off (a pattern with no CR or LF), so its calls are
    /// the matcher's.
    #[cfg(not(miri))]
    #[test]
    fn a_crlf_dot_runs_native_code() {
        use cg_pcre2::options::NO_JIT;
        let subjects: [&[u8]; 9] = [
            b"a\r\nb",
            b"a\rb",
            b"a\nb",
            b"a\r",
            b"a\r\r\nb a\rb",
            b"ab a\r\nb a\nb",
            b"\r\n",
            b"\r",
            b"",
        ];
        for (p, runs) in [
            (&b"(*CRLF)a.b"[..], false),
            (b"(*CRLF)(a).b", true),
            (b"(*CRLF)a(.)b|x.", true),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, 0);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                let mut got = Vec::new();
                let mut jit = Vec::new();
                let r0 = Regex::bt_runs();
                for s in subjects {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                        got.push(run(pcre2_match_8, code, s, start, 0));
                        jit.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: pcre2_match = no JIT");
                assert_eq!(jit, want, "{pat}: pcre2_jit_match = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert_eq!(Regex::bt_runs() > r0, runs, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A UTF program with a greedy or possessive `\R` repeat gets code from
    /// its wide view's copy (BT-R-rep-utf, #1783) under either `\R`
    /// convention, and answers as without the JIT at every start: return
    /// code and ovector, over runs mixing LF, CR LF, U+0085, U+2028 and
    /// U+2029, near misses (U+0084, U+2027, U+202A), and malformed
    /// subjects under `PCRE2_NO_UTF_CHECK`; and with the match limit
    /// lowered through a match context to 1, 5, 20 and 1000, so the
    /// answers hold under the `hardened` feature's default limits too. The
    /// same repeat inside a lookahead, or with `PCRE2_MATCH_INVALID_UTF`,
    /// keeps the VM, with the same answers.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_newline_repeat_runs_native_code() {
        use cg_pcre2::options::{MATCH_INVALID_UTF, NO_JIT, UTF};
        let valid: [&str; 11] = [
            "a\r\nb",
            "a\r\n\nb",
            "\n\n",
            "a\n\u{85}\u{2028}\u{2029}\r\n\nb",
            "a\u{2028}\u{85}b a\u{2029}\r\n\u{85}b",
            "\u{85}\u{2028}\r\nx \r\n\u{2029}\nx",
            "a\u{84}\nb a\u{2027}\nb a\u{202a}\nb",
            "\u{84}x \u{2027}\n\u{202a}\nx",
            "a\u{2028}\u{2028}\u{2028}\u{2028}b a\r\n\r\n\r\nb",
            "\u{e9}\r\n\u{85}\u{2029}a\nb\n",
            "",
        ];
        let malformed: [&[u8]; 4] = [
            b"a\x85\nb",
            b"a\xc2\x85\xe2\x80\n\nb",
            b"\xe2\x80\xa8\xa8\n\xc2",
            b"a\r\n\x80\r\nb\x80\n",
        ];
        // Each program's calls that the lowered match limit stopped.
        let mut limited = Vec::new();
        // The third column: whether the program gets native code; the
        // fourth: whether some call matches (`\R++\n` never does: the
        // possessive repeat keeps every LF).
        for (p, more, native_want, matches) in [
            (&br"a\R+\nb"[..], 0, true, true),
            (br"\R++\n", 0, true, false),
            (br"\R++x", 0, true, true),
            (br"^\R*x", 0, true, true),
            (br"a\R{2,3}b", 0, true, true),
            (br"(*BSR_ANYCRLF)a\R+\nb", 0, true, true),
            (br"(*BSR_ANYCRLF)\R++x", 0, true, true),
            (br"(*BSR_ANYCRLF)a\R{2,3}b", 0, true, true),
            // A lookahead around the repeat: no view, and the program's
            // own code takes no UTF `\R`.
            (br"(?=\R+)\n", 0, false, true),
            // `PCRE2_MATCH_INVALID_UTF`: the view takes no such program.
            (br"a\R+\nb", MATCH_INVALID_UTF, false, true),
            (br"\R++x", MATCH_INVALID_UTF, false, true),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF | more);
            let starts = |s: &str| {
                (0..=s.len())
                    .filter(|&i| s.is_char_boundary(i))
                    .collect::<Vec<_>>()
            };
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                let mut got = Vec::new();
                let r0 = Regex::bt_runs();
                for s in valid {
                    for start in starts(s) {
                        want.push(run(pcre2_match_8, code, s.as_bytes(), start, NO_JIT));
                        got.push(run(pcre2_jit_match_8, code, s.as_bytes(), start, 0));
                    }
                }
                for s in malformed {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT | NO_UTF_CHECK));
                        got.push(run(pcre2_match_8, code, s, start, NO_UTF_CHECK));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                assert_eq!(want.iter().any(|w| w.0 > 0), matches, "{pat}: a match");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(native_want), "{pat}: native code");
                    assert_eq!(Regex::bt_runs() > r0, native_want, "{pat}: native runs");
                }
                // The match limit lowered: the same return codes and
                // ovectors, a limit error where the VM's limit stops it.
                let mut n = 0;
                for limit in [1, 5, 20, 1000] {
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    assert_eq!(pcre2_set_match_limit_8(mc, limit), 0);
                    for s in valid {
                        for start in starts(s) {
                            let w = run_in(pcre2_match_8, code, s.as_bytes(), start, NO_JIT, mc);
                            let g = run_in(pcre2_jit_match_8, code, s.as_bytes(), start, 0, mc);
                            assert_eq!(
                                g, w,
                                "{pat} on {s:?} at {start}, match limit {limit}: JIT = no JIT"
                            );
                            n += usize::from(w.0 == codes::ERROR_MATCHLIMIT);
                        }
                    }
                    pcre2_match_context_free_8(mc);
                }
                limited.push((pat.to_string(), n));
                pcre2_code_free_8(code);
            }
        }
        // The repeats that back off into an `\n` and the lookahead reach
        // the low limits; the others' repeats are possessive (or made
        // so), and their calls end within one.
        let hits: Vec<usize> = limited.iter().map(|&(_, n)| n).collect();
        assert_eq!(
            hits,
            [16, 0, 0, 0, 0, 9, 0, 0, 79, 16, 0],
            "match limit errors: {limited:?}"
        );
    }

    /// A UTF program with a lone `\p` or `\P` beside a backreference gets
    /// code from its wide view's copy (BT-propw, #2094), whose `PropWide`
    /// decodes wide characters rather than bail: native runs at wide
    /// starts, answering as without the JIT at every start.
    #[cfg(not(miri))]
    #[test]
    fn a_lone_property_runs_native_code_through_the_view() {
        use cg_pcre2::options::{CASELESS, NO_JIT, UTF};
        let subs: [&str; 4] = [
            "\u{10a}\u{e9}\u{10a} \u{10a}1\u{10a} \u{e9}\u{663}x\u{e9}",
            "a\u{e9}a \u{4e2d}\u{4e2d} \u{1f600}x\u{1f600} - -",
            "\u{e9}5x\u{c9} \u{10a}\u{10400}\u{10a}",
            "",
        ];
        for (p, opts) in [
            (&br"(\x{10a})\pL\1"[..], UTF | CASELESS),
            (br"(\x{e9})\p{Nd}x\1", UTF | CASELESS),
            (br"(.)\pL\1", UTF),
            (br"(.)\P{L}\1", UTF),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, opts);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let starts = |s: &str| {
                    (0..=s.len())
                        .filter(|&i| s.is_char_boundary(i))
                        .collect::<Vec<_>>()
                };
                let mut want = Vec::new();
                for s in subs {
                    for start in starts(s) {
                        want.push(run(pcre2_match_8, code, s.as_bytes(), start, NO_JIT));
                    }
                }
                let mut got = Vec::new();
                for s in subs {
                    for start in starts(s) {
                        got.push(run(pcre2_jit_match_8, code, s.as_bytes(), start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                assert!(want.iter().any(|r| r.0 > 0), "{pat}: no subject matched");
                let r0 = Regex::bt_runs();
                for s in [
                    "\u{10a}\u{e9}\u{10a}",
                    "\u{e9}\u{663}x\u{e9}",
                    "\u{4e2d}\u{4e2d}",
                ] {
                    let _ = run(pcre2_jit_match_8, code, s.as_bytes(), 0, 0);
                }
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(Regex::bt_runs() > r0, "{pat}: native runs at wide starts");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A possessive repeat of a property beside the wide view (BT-propw
    /// S2b, #2094; testinput4's) gets native code and answers as without
    /// the JIT at every start.
    #[cfg(not(miri))]
    #[test]
    fn a_possessive_property_repeat_runs_native_code_through_the_view() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let subs: [&str; 5] = [
            "123ab 12 1\u{660}x 1\u{660}xy",
            "\u{663}\u{664}\u{e9}\u{4e2d}\u{1f600}",
            "1234x 12x \u{2160}\u{2161}\u{2162}\u{e9}",
            "12345\u{10a}\u{10a}",
            "",
        ];
        for p in [
            &br"\p{Nd}*+(..)"[..],
            br"\p{Nd}*+(...)",
            br"\p{Nd}*+(....)",
            br"^\pN{3,}+(.)",
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let starts = |s: &str| {
                    (0..=s.len())
                        .filter(|&i| s.is_char_boundary(i))
                        .collect::<Vec<_>>()
                };
                let mut want = Vec::new();
                let mut got = Vec::new();
                for s in subs {
                    for start in starts(s) {
                        want.push(run(pcre2_match_8, code, s.as_bytes(), start, NO_JIT));
                        got.push(run(pcre2_jit_match_8, code, s.as_bytes(), start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                assert!(want.iter().any(|r| r.0 > 0), "{pat}: no subject matched");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                eprintln!("{pat}: bt_native {native:?}");
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A possessive property repeat's native code keeps the VM's limits
    /// (BT-propw S2b, #2094): `btpropwr::pwr_loop` charges one call per
    /// item, where the VM's possessive step charges the run as one, so
    /// with a credit below the run's length the native attempt bails and
    /// the VM reruns it (JIT-UTF-propw.md statement 15). A native attempt
    /// on a run of 300 digits bails with a credit of 10 and answers with a
    /// credit that covers the run;
    /// and under match and depth limits below, around and above the
    /// run's length (the shared sweep, [`keeps_the_vm_s_limits`], whose
    /// subjects are ASCII since it starts at every unit) every answer,
    /// limit errors included, is `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn a_possessive_property_repeat_keeps_the_vm_s_limits() {
        use cg_pcre2::options::UTF;
        let n = 300;
        let digits = "1".repeat(n);
        let subject = format!("{digits}ab");
        let code = compile_with(br"\p{Nd}*+(..)", UTF);
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_jit_match_8, code, subject.as_bytes(), 0, 0);
            }
            let resolved = crate::code::resolve(code.cast_const()).unwrap();
            let re = resolved.regex();
            if maps_linear() {
                assert_eq!(re.bt_native(), Some(true), r"\p{{Nd}}*+(..): native code");
                assert_eq!(
                    re.bt_attempt(subject.as_bytes(), 0, 10),
                    None,
                    "a credit of 10 below the run of {n}: the native attempt bails"
                );
                assert_eq!(
                    re.bt_attempt(subject.as_bytes(), 0, 10_000),
                    Some(Some(vec![0, n + 2, n, n + 2])),
                    "a credit above the run: the native attempt answers"
                );
            }
            pcre2_code_free_8(code);
        }
        let pats: [(&[u8], u32, u32); 3] = [
            (br"\p{Nd}*+(..)", UTF, 0),
            (br"^\pN{3,}+(.)", UTF, 0),
            (br"(a)\pL{2,4}+\d", UTF, 0),
        ];
        let subjects: Vec<Vec<u8>> = vec![
            subject.clone().into_bytes(),
            format!("{digits}x").into_bytes(),
            b"abcd1 abc1 ab1".to_vec(),
            b"12".to_vec(),
        ];
        let (calls, limits, native) = keeps_the_vm_s_limits(&pats, &subjects);
        eprintln!(
            "possessive property limits: {calls} calls, {limits:?} limit errors, {native} native attempts"
        );
        for ((p, _, _), l) in pats.iter().zip(&limits) {
            assert!(
                *l > 0,
                "{}: limit errors: got = {l}, wanted > 0",
                String::from_utf8_lossy(p)
            );
        }
    }

    /// A UTF program with a greedy or possessive repeat of a wide literal
    /// gets native code (BT-rep-lit, #2002), whose literal compares never
    /// bail, and answers as without the JIT at every start.
    #[cfg(not(miri))]
    #[test]
    fn a_repeated_wide_literal_runs_native_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let subs: [&str; 6] = [
            "\u{100}\u{100}12ab \"\u{100}1234\"",
            "\u{100}\u{100}\"12\"",
            "X\u{123}\u{123}bX X\u{123}\u{123}\u{123}\u{123}\u{123}bX",
            "a\u{100}\u{100}\u{100}a",
            "\u{100}\u{100}abcd",
            "",
        ];
        for p in [
            &br#"\x{100}*(\d+|"(?1)")"#[..],
            br"(X)\x{123}{2,4}+b\1",
            br"(a)\x{100}*\x{100}{2}\1",
            br"(a)\x{100}+\x{100}{2}\1",
            br"(a)\x{100}++\1",
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let starts = |s: &str| {
                    (0..=s.len())
                        .filter(|&i| s.is_char_boundary(i))
                        .collect::<Vec<_>>()
                };
                let mut want = Vec::new();
                for s in subs {
                    for start in starts(s) {
                        want.push(run(pcre2_match_8, code, s.as_bytes(), start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in subs {
                    for start in starts(s) {
                        got.push(run(pcre2_jit_match_8, code, s.as_bytes(), start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A UTF program with a script run gets native code (BT-sr-u, #2027)
    /// and answers as without the JIT at every start: native over ASCII
    /// runs, bailing to the VM at a wide unit a check walks (or an item
    /// reads), and the VM at an attempt that starts on one.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_script_run_runs_native_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let subs: [&[u8]; 10] = [
            b"abcd Test xyz",
            "x\u{2e80}".as_bytes(),
            b"0abc!cde",
            "a\u{370}bcd".as_bytes(),
            "XYZ\u{20f0}ABC".as_bytes(),
            "paypa\u{430}l.com".as_bytes(),
            "\u{2e80}\u{2e80}x".as_bytes(),
            b"AABCD",
            b"Test script run",
            b"",
        ];
        // The four first, then every program bt_census counts as moved
        // (testinput4 2404 to 2529, and testinput5 2113 and 2125's
        // `^(*sr:.{4})`), with whether a call runs its code. Every match
        // of `^(*sr:\x{2e80}*)\x{2e80}` starts on its first unit 0xe2, so
        // every attempt that reaches the VM starts on a wide unit, which
        // `vm::bt::native_attempt`'s wide-start route (#1727) gives to the
        // VM: its code is made and never runs (not on `x\u{2e80}` either,
        // which the first unit turns away before the VM).
        for (p, runs) in [
            (&br"^(*sr:.{4})"[..], true),
            (br"(*sr:\w+)", true),
            (br"^(*sr:\x{2e80}*)", true),
            (br"(*sr:.*)Test", true),
            (br"^(*script_run:.{4})", true),
            (br"^(*sr:.{4}|..)", true),
            (br"^(*atomic_script_run:.{4}|..)", true),
            (br"^(*asr:.*)", true),
            (br"^(?>(*sr:.*))", true),
            (br"^(*sr:.*)", true),
            (br"^(*sr:\x{2e80}*)\x{2e80}", false),
            (br"^(*sr:.*)Test", true),
            (br"^(*sr:(.{2})){2}", true),
            (br"^(*sr:\S*)", true),
            (br"^(*sr:A|)*BCD", true),
            // Inside a lookaround group (BT-look-cond-u S1, #2021).
            (br"(?=(*sr:ab))ab", true),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let starts = |s: &[u8]| {
                    (0..=s.len())
                        .filter(|&i| i == s.len() || s[i] & 0xc0 != 0x80)
                        .collect::<Vec<_>>()
                };
                let mut want = Vec::new();
                for s in &subs {
                    for start in starts(s) {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &subs {
                    for start in starts(s) {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert_eq!(Regex::bt_runs() > r0, runs, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// `^(*sr:A|)*BCD` (testinput4 2529) in UTF mode gets native code
    /// (BT-sr-u, #2027): nothing in `vm::bt::make` refuses it. The code is
    /// made at the second call that reaches the VM (`vm::bt::bt_ask`), and a
    /// subject without the required last unit `D` is answered before the
    /// VM, so calls on such subjects alone leave `bt_native()` at `None`.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_script_run_beside_a_repeated_group_runs_native_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let code = compile_with(br"^(*sr:A|)*BCD", UTF);
        let native = || {
            // SAFETY: live code until the free below.
            unsafe { crate::code::resolve(code.cast_const()) }
                .unwrap()
                .regex()
                .bt_native()
        };
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for s in [&b"abcd Test xyz"[..], b"AAAABCX", b"ABC"] {
                let want = run(pcre2_match_8, code, s, 0, NO_JIT);
                assert_eq!(run(pcre2_jit_match_8, code, s, 0, 0), want);
                assert_eq!(want.0, -1);
            }
            assert_eq!(native(), None, "no call reached the VM");
            let r0 = Regex::bt_runs();
            for s in [&b"AABCD"[..], b"ABCD", b"BCD", b"AAAAAAAAAABCD", b"AABCX D"] {
                for start in 0..=s.len() {
                    assert_eq!(
                        run(pcre2_jit_match_8, code, s, start, 0),
                        run(pcre2_match_8, code, s, start, NO_JIT),
                        "{:?} at {start}",
                        String::from_utf8_lossy(s)
                    );
                }
            }
            if maps_linear() {
                assert_eq!(native(), Some(true), "native code");
                assert!(Regex::bt_runs() > r0, "native runs");
            }
            pcre2_code_free_8(code);
        }
    }

    /// Under `PCRE2_MATCH_INVALID_UTF` a UTF script run takes the lazy cut
    /// (BT-sr-u, #2027; `btcut::lemma_run_cut`, `btsru::lemma_sru_cut`):
    /// it gets native code and answers as without the JIT at every start,
    /// malformed subjects included.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_script_run_runs_native_code_on_invalid_utf() {
        use cg_pcre2::options::{MATCH_INVALID_UTF, NO_JIT, UTF};
        let subs: [&[u8]; 7] = [
            b"ab\xffcd ef",
            b"abcd\xc3",
            b"\x80abcd efgh",
            "a\u{370}bcd".as_bytes(),
            b"ab\xcc cd\xe2\x82",
            b"abcd Test xyz",
            b"",
        ];
        for p in [&br"(*sr:\w+)"[..], br"^(*sr:.{4})", br"(*sr:.{2})\s"] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF | MATCH_INVALID_UTF);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A UTF program with an unnamed `(*ACCEPT)` gets native code
    /// (BT-accept-u, #2092; beside recursion too, S2, #2120), and its
    /// code runs. It answers as without
    /// the JIT at every start, under `UTF` (character starts) and under
    /// `UTF | MATCH_INVALID_UTF` (every start, malformed subjects
    /// included: the lazy cut, `btcut::lemma_accept_cut`).
    #[cfg(not(miri))]
    #[test]
    fn a_utf_accept_runs_native_code() {
        let valid: [&[u8]; 9] = [
            "BAD AC\u{e9}D AAD".as_bytes(),
            b"abc xabc",
            b"a.5 x55",
            b"abab cac",
            "a\u{e9}bc\u{2e80}abc".as_bytes(),
            "\u{e9}5\u{2e80}55 x5".as_bytes(),
            "\u{10348}ab c".as_bytes(),
            b"abcdef",
            b"",
        ];
        utf_native_answers(
            &[
                br"(?<=a(*ACCEPT)b)c",
                br"(.(*ACCEPT))*5",
                br"a(*ACCEPT)b|c",
                br"^(?(?=(a)(*ACCEPT))abc|def)",
                // BT-accept-u S2 (#2120): beside recursion.
                br"(?1)(?:(b(*ACCEPT))){0}c",
                br"(?:(?1)|B)(A(*ACCEPT)XX|C)D",
            ],
            &valid,
        );
    }

    /// A UTF program with a lookaround group or an atomic group beside
    /// recursion gets native code (BT-grp-ur, #2149), and its code runs,
    /// answering as without the JIT at every start, under `UTF` and
    /// under `UTF | MATCH_INVALID_UTF`, as [`a_utf_accept_runs_native_code`]'s.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_group_beside_recursion_runs_native_code() {
        let valid: [&[u8]; 8] = [
            "ba b\u{e9}a bba".as_bytes(),
            b"aaab aab",
            "a\u{e9}aab \u{2e80}aaab".as_bytes(),
            b"foo((bar) baz) foo(a(b)c)",
            "foo(\u{e9}(b)c) \u{10348}ba".as_bytes(),
            b"acd abcd acacd",
            b"abc",
            b"",
        ];
        utf_native_answers(
            &[
                br"(?<=b(?1))(a)",
                br"^(a)(?1)++ab",
                br"(?>a|ab)(c)(?1)?d",
                br"(?x)(foo ( \( ((?:(?> [^()]+ )|(?2))*) \) ) )",
            ],
            &valid,
        );
    }

    /// A UTF program with unnamed cutting verbs beside recursion gets
    /// native code (BT-verbs-ur, #2171), and its code runs, answering as
    /// without the JIT at every start, under `UTF` and under `UTF |
    /// MATCH_INVALID_UTF`, as [`a_utf_accept_runs_native_code`]'s.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_verb_beside_recursion_runs_native_code() {
        let valid: [&[u8]; 8] = [
            b"ABD XABD BAD ABXABD",
            "AB\u{e9}D \u{20ac}ABD".as_bytes(),
            b"aac ab xaab",
            "a\u{e9}c aac".as_bytes(),
            b"aabcc abcc",
            "cabd \u{10348}ccabd cad".as_bytes(),
            b"ABX",
            b"",
        ];
        utf_native_answers(
            &[
                br"(?1)(A(*COMMIT)|B)D",
                br"(?:(a(*SKIP)b)){0}(?:(?1)|ac)",
                br"a(*COMMIT)b(?1)(c)",
                br"(a(*COMMIT)b|c(?1))d",
            ],
            &valid,
        );
    }

    /// A UTF program with a non-atomic lookahead, no verb and no recursion,
    /// gets native code (BT-napl-u part c, #2365), and its code runs,
    /// answering as without the JIT at every start, under `UTF` and under
    /// `UTF | MATCH_INVALID_UTF`, as [`a_utf_accept_runs_native_code`]'s.
    /// Subjects put two-, three- and four-unit characters at a lookahead's
    /// end (`(*napla:a.)`, `(?*(\w+).)`), where the code bails and the VM
    /// takes the attempt.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_non_atomic_lookahead_runs_native_code() {
        let valid: [&[u8]; 8] = [
            "a\u{e9}a a\u{20ac}a a\u{10348}a aba".as_bytes(),
            b"ab abb aab aaab",
            "ab\u{e9}ab abc\u{20ac}abc".as_bytes(),
            "abd \u{e9}abc ab\u{e9} x\u{e9}abd".as_bytes(),
            b"abab abb aabab",
            "a\u{e9}bab \u{10348}abab".as_bytes(),
            b"a",
            b"",
        ];
        utf_native_answers(
            &[
                br"(*napla:a.)a",
                br"(?*(\w+).)\1",
                br"(*napla:(a+))\1b",
                br"(*napla:abc|abd)",
                br"(?*a\w)(?:b|ab){2}",
            ],
            &valid,
        );
    }

    /// A UTF program with a non-atomic lookbehind of at most 32 characters,
    /// no verb and no recursion, gets native code (BT-napl-u part d, N-lb-0
    /// and N-lb-w, #2402), and its code runs, answering as without the JIT
    /// at every start, under `UTF` and under `UTF | MATCH_INVALID_UTF`, as
    /// [`a_utf_non_atomic_lookahead_runs_native_code`]'s. Subjects put two-,
    /// three- and four-unit characters inside the window walked back, where
    /// the wide guard bails and the VM takes the attempt, and right before
    /// it; under `MATCH_INVALID_UTF` malformed units sit inside the window
    /// and right before it. No row starts with a wide character: an
    /// attempt that starts at one is the VM's, so such a row would run no
    /// native code here (`bttests`' corpus has `é(*naplb:(.))\1`).
    /// First, pinned rows with two- and four-unit characters before the
    /// lookbehind's start (and some inside its window): libpcre2-8
    /// 10.49's answers (a C probe over `pcre2_match`, interpreter and JIT
    /// agree), which `pcre2_match` gives without the JIT (the VM) and
    /// with the code made, and `pcre2_jit_match` too.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_non_atomic_lookbehind_runs_native_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        const U: usize = usize::MAX;
        // Pattern, subject, start, libpcre2's ovector.
        type Row = (&'static [u8], &'static [u8], usize, &'static [usize]);
        let rows: [Row; 13] = [
            (br"(*naplb:ab)c", "\u{e9} abc".as_bytes(), 0, &[5, 6]),
            (br"(*naplb:ab)c", "\u{e9}abc".as_bytes(), 2, &[4, 5]),
            (br"(*naplb:ab)c", "\u{1f600}abc".as_bytes(), 0, &[6, 7]),
            (br"(*naplb:ab)c", "\u{1f600}abc".as_bytes(), 4, &[6, 7]),
            (br"(?<*a|bc)d", "\u{e9}\u{1f600}bcd".as_bytes(), 0, &[8, 9]),
            (br"(?<*a|bc)d", "\u{1f600}ad".as_bytes(), 4, &[5, 6]),
            (
                br"(*naplb:(.)..|(.)...)(\1|\2)",
                "\u{e9}abca".as_bytes(),
                0,
                &[5, 6, 2, 3, U, U, 5, 6],
            ),
            (
                br"(*naplb:(.)..|(.)...)(\1|\2)",
                "\u{1f600}abcdb".as_bytes(),
                0,
                &[8, 9, 5, 6, U, U, 8, 9],
            ),
            (
                br"(*naplb:(..))c",
                "\u{1f600}ac".as_bytes(),
                0,
                &[5, 6, 0, 5],
            ),
            (
                br"(*naplb:(..))c",
                "\u{e9}\u{1f600}c".as_bytes(),
                0,
                &[6, 7, 0, 6],
            ),
            (br"(*naplb:.{3})x", "\u{e9}abx".as_bytes(), 0, &[4, 5]),
            (
                br"(*naplb:.{32})x",
                "\u{1f600}0123456789abcdef0123456789abcdefx".as_bytes(),
                0,
                &[36, 37],
            ),
            (
                br"(*naplb:.{32})x",
                "\u{e9}123456789abcdef0123456789abcdefx".as_bytes(),
                0,
                &[33, 34],
            ),
        ];
        let mut native_runs = 0;
        for (p, s, start, want) in rows {
            let code = compile_with(p, UTF);
            let pat = String::from_utf8_lossy(p);
            let want = (i32::try_from(want.len() / 2).unwrap(), want.to_vec());
            let sub = String::from_utf8_lossy(s);
            // SAFETY: live code until the free below.
            unsafe {
                let vm = run(pcre2_match_8, code, s, start, NO_JIT);
                assert_eq!(vm, want, "{pat} on {sub:?} at {start}: the VM = libpcre2");
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                // The second call makes the code (`bt_ask`'s test
                // default); the third runs it.
                for call in 0..3 {
                    let got = run(pcre2_match_8, code, s, start, 0);
                    assert_eq!(got, want, "{pat} on {sub:?} at {start}, call {call}");
                }
                let r0 = Regex::bt_runs();
                let got = run(pcre2_jit_match_8, code, s, start, 0);
                assert_eq!(got, want, "{pat} on {sub:?} at {start}: pcre2_jit_match");
                native_runs += Regex::bt_runs() - r0;
                if maps_linear() {
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    assert_eq!(native, Some(true), "{pat}: native code");
                }
                pcre2_code_free_8(code);
            }
        }
        if maps_linear() {
            assert!(native_runs > 0, "the pinned rows run native code");
        }
        let valid: [&[u8]; 10] = [
            "abcd abc\u{e9}d xabcd".as_bytes(),
            "\u{e9}abcd \u{20ac}ab\u{10348}d".as_bytes(),
            "\u{1f600}abcd \u{10348}bcd \u{1f600}ad".as_bytes(),
            "ac ad bcd a\u{e9}d bc\u{e9}d".as_bytes(),
            "\u{e9}\u{e9} \u{e9}a\u{e9} aa".as_bytes(),
            "abcxx abcdab abcdx".as_bytes(),
            "0123456789abcdef0123456789abcdefx \u{e9}0123456789abcdef0123456789abcdefx".as_bytes(),
            "0123456789abcdef0123456789abcde\u{e9}x".as_bytes(),
            b"a",
            b"",
        ];
        // A malformed unit inside the window walked back, and right before it.
        let beside: [&[u8]; 4] = [b"a\xffcd abcd", b"\xffbcd", b"\x80abcd", b"ab\xc3d abc"];
        utf_native_answers_with(
            &[
                br"(*naplb:)a",
                br"(?<*)+b",
                br"(*naplb:ab)c",
                br"(?<*a|bc)d",
                br"(*naplb:(.)..|(.)...)(\1|\2)",
                br"(?<*(.)..|(.)...)(\1|\2)",
                br".(*naplb:(.))\1",
                br"(*naplb:.{32})x",
            ],
            &valid,
            &beside,
        );
    }

    /// A UTF program with an unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)`
    /// beside a non-atomic lookahead or inside a scan_substring gets native
    /// code (BT-look-verb-u, #2426), and its code runs. First, pinned rows
    /// whose answers the verbs decide (a `(*COMMIT)` ending the search, a
    /// `(*PRUNE)` or `(*SKIP)` moving its next start), among them a
    /// `(*COMMIT)` and a `(*PRUNE)` inside a lookahead whose attempt
    /// follows a two- or four-unit character: libpcre2-8 10.49's answers
    /// (a C probe over Wolfi's `pcre2_match`, interpreter and JIT agree),
    /// which `pcre2_match` gives without the JIT (the VM) and with the code
    /// made, and `pcre2_jit_match` too, running native code. Then every
    /// start of the six programs the issue admits, under `UTF` and under
    /// `UTF | MATCH_INVALID_UTF`, as without the JIT.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_verb_beside_a_lookaround_runs_native_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        const U: usize = usize::MAX;
        const NAPL: &[u8] = br"(*napla:a|(*COMMIT)(.))\1\1";
        const S1: &[u8] = br"(a)(b)(*scs:(2)(*scs:(1)a(*PRUNE)x)).+|(.+)";
        const S2: &[u8] = br"(a)(b)(*scs:(2)(*scs:(1)a(*COMMIT)x)).+|(.+)";
        const S3: &[u8] = br"(abc)(def)(*scs:(1)(*scs:(2)de(*SKIP)x)).+|(.+)";
        const S4: &[u8] = br"(abc)(def)(*scs:(2)(*scs:(1)(*SKIP)x)).+|(.+)";
        const S5: &[u8] = br"(?<=(abc))(def)(*scs:(2)(*scs:(1)(*SKIP)x)).+|(ef.+)";
        // Pattern, subject, start, libpcre2's return code and ovector.
        type Row = (&'static [u8], &'static [u8], usize, i32, &'static [usize]);
        let rows: [Row; 15] = [
            (
                NAPL,
                "\u{e9}\u{20ac}\u{20ac}\u{20ac}".as_bytes(),
                2,
                2,
                &[2, 8, 2, 5],
            ),
            (
                NAPL,
                "\u{e9}\u{20ac}\u{20ac}\u{20ac}".as_bytes(),
                0,
                -1,
                &[],
            ),
            (NAPL, "x\u{e9}\u{e9}".as_bytes(), 0, -1, &[]),
            (
                NAPL,
                "\u{1f600}\u{1f600}\u{1f600}".as_bytes(),
                0,
                2,
                &[0, 8, 0, 4],
            ),
            (
                br"(*napla:a(*COMMIT)b)",
                "\u{e9}acab".as_bytes(),
                0,
                -1,
                &[],
            ),
            (
                br"(*napla:a(*COMMIT)b)",
                "\u{1f600}acab".as_bytes(),
                0,
                -1,
                &[],
            ),
            (
                br"(*napla:a(*PRUNE)b|a)\w",
                "\u{e9}acab".as_bytes(),
                0,
                1,
                &[4, 5],
            ),
            (
                br"(*napla:a(*PRUNE)b|.)\w\w",
                "\u{1f600}aca".as_bytes(),
                0,
                1,
                &[5, 7],
            ),
            (S1, "ab\u{e9}".as_bytes(), 0, 4, &[1, 4, U, U, U, U, 1, 4]),
            (
                S1,
                "\u{1f600}ab\u{20ac}".as_bytes(),
                4,
                4,
                &[5, 9, U, U, U, U, 5, 9],
            ),
            (S2, "\u{e9}ab\u{1f600}".as_bytes(), 2, -1, &[]),
            (
                S3,
                "\u{e9}abcdef\u{20ac}".as_bytes(),
                2,
                4,
                &[7, 11, U, U, U, U, 7, 11],
            ),
            (
                S3,
                "abcdef\u{1f600}".as_bytes(),
                0,
                4,
                &[5, 10, U, U, U, U, 5, 10],
            ),
            (
                S4,
                "abcdef\u{1f600}".as_bytes(),
                0,
                4,
                &[1, 10, U, U, U, U, 1, 10],
            ),
            (
                S5,
                "abcdefef\u{1f600}".as_bytes(),
                0,
                4,
                &[4, 12, U, U, U, U, 4, 12],
            ),
        ];
        let mut native_runs = 0;
        for (p, s, start, rc, ov) in rows {
            let code = compile_with(p, UTF);
            let pat = String::from_utf8_lossy(p);
            let want = (rc, ov.to_vec());
            let sub = String::from_utf8_lossy(s);
            // SAFETY: live code until the free below.
            unsafe {
                let vm = run(pcre2_match_8, code, s, start, NO_JIT);
                assert_eq!(vm, want, "{pat} on {sub:?} at {start}: the VM = libpcre2");
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                // The second call makes the code (`bt_ask`'s test
                // default); the third runs it.
                for call in 0..3 {
                    let got = run(pcre2_match_8, code, s, start, 0);
                    assert_eq!(got, want, "{pat} on {sub:?} at {start}, call {call}");
                }
                let r0 = Regex::bt_runs();
                let got = run(pcre2_jit_match_8, code, s, start, 0);
                assert_eq!(got, want, "{pat} on {sub:?} at {start}: pcre2_jit_match");
                native_runs += Regex::bt_runs() - r0;
                if maps_linear() {
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    assert_eq!(native, Some(true), "{pat}: native code");
                }
                pcre2_code_free_8(code);
            }
        }
        if maps_linear() {
            assert!(native_runs > 0, "the pinned rows run native code");
        }
        let valid: [&[u8]; 10] = [
            "aaa abb x\u{e9}\u{e9} \u{e9}\u{20ac}\u{20ac}\u{20ac}".as_bytes(),
            "\u{1f600}\u{1f600}\u{1f600} acab".as_bytes(),
            "ab\u{e9} \u{1f600}ab\u{20ac}".as_bytes(),
            "abcdef\u{1f600} xyz".as_bytes(),
            "\u{e9}abcdef\u{20ac}".as_bytes(),
            "abcdefef\u{1f600}".as_bytes(),
            b"abab abcdefxyz",
            b"xaa",
            b"a",
            b"",
        ];
        // Malformed units before and inside what the lookarounds read.
        let beside: [&[u8]; 4] = [b"a\x80\x80", b"\xc3ab\xff", b"abc\xffdef", b"\x80abcdefx"];
        utf_native_answers_with(&[NAPL, S1, S2, S3, S4, S5], &valid, &beside);
    }

    /// A UTF program with a scan_substring, no verb, no recursion and no
    /// group lookbehind, gets native code (BT-scs-u route, #2380), and its
    /// code runs, answering as without the JIT at every start, under `UTF`
    /// and under `UTF | MATCH_INVALID_UTF`, as
    /// [`a_utf_non_atomic_lookahead_runs_native_code`]'s. Subjects put
    /// two-, three- and four-unit characters in the scanned groups, where
    /// the code bails and the VM takes the attempt. The last row has a
    /// one-step lookbehind in the scan, which the census labels Look1
    /// (its `LookEnd` two after the lookbehind's), so it runs here. The
    /// first two rows scan a capture holding a two-, a three- and a
    /// four-unit character, and under `MATCH_INVALID_UTF` malformed
    /// subjects put an invalid sequence immediately before and after such
    /// a capture (the shared malformed subjects put none beside a wide
    /// character). 8 bits only: a program of another width gets no native
    /// code (`vm::bt::make` takes only a `VerifiedProgram<u8>`,
    /// `program8`).
    #[cfg(not(miri))]
    #[test]
    fn a_utf_scan_substring_runs_native_code() {
        let valid: [&[u8]; 12] = [
            "\u{e9}\u{20ac}\u{10348}#".as_bytes(),
            "x\u{10348}\u{20ac}\u{e9}#y \u{e9}\u{20ac}#".as_bytes(),
            "a\u{e9}c abc a\u{20ac}c a\u{10348}c".as_bytes(),
            b"ABCDBC#XY# ABCBC#",
            "ABC\u{e9}#XY# ABCD\u{20ac}#XY#".as_bytes(),
            b"123abc 12 9x",
            "12\u{e9} 34\u{1f600}5 6".as_bytes(),
            b"xyzabcabc xyzabcxyz",
            "aa a\u{e9}a \u{e9}aa".as_bytes(),
            "ab\u{20ac} abc".as_bytes(),
            b"a",
            b"",
        ];
        // An invalid sequence immediately before, after or inside the
        // run of wide characters a capture takes.
        let beside: [&[u8]; 4] = [
            b"\xff\xc3\xa9\xe2\x82\xac\xf0\x90\x8d\x88#",
            b"\xc3\xa9\xe2\x82\xac\xf0\x90\x8d\x88\xff#",
            b"\xc3\xa9\xe2\x82\xac\xf0\x90\x8d\x88#\xe2\x82",
            b"\xc3\xa9\x80\xe2\x82\xac\xf0\x90\x8d\x88#",
        ];
        utf_native_answers_with(
            &[
                br"(.{3})#(*scs:(1)...$)",
                br"(.+?)#(*scs:(1)(.)+$)",
                br"(a.c)(*scs:(1)a.c)",
                br"(\d++)(*scs:(1)\d+$)(\w+)",
                br"(xyz)(abc)(*scs:(-1)abc)(*scs:(-2)\1)",
                br"(*scs:(1)a)?(a)",
                br"(\w+)(*scs:(1)(.)\2)",
                br"[A-Z]{3}([A-Z]++)#(*scs:(1)(?<=BC)XY)#",
            ],
            &valid,
            &beside,
        );
    }

    /// A UTF group lookbehind inside a scan_substring gets native code
    /// (BT-scs-lbg-u, #2396), and its walk back stops at the view's
    /// floor (`B_FLOOR`, the driver's UTF check floor, `max_lookbehind`
    /// characters before the start offset) as the VM's and libpcre2's
    /// do. First the pinned rows of #2401
    /// (tests/scs_group_lookbehind_utf.rs, libpcre2 10.49's interpreter
    /// at offsets 0, 2 and 8, with and without `NO_UTF_CHECK`) through
    /// `pcre2_match` with the code made, each row's last call running it.
    /// Then every start, under `UTF` and `UTF | MATCH_INVALID_UTF`, with
    /// wide characters and invalid sequences beside the lookbehind's
    /// position: `pcre2_match` with and without `NO_UTF_CHECK` answers
    /// as without the JIT, and `pcre2_jit_match`, which checks no UTF
    /// (as upstream's JIT), as without the JIT under `NO_UTF_CHECK`.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_scan_substring_group_lookbehind_runs_native_code() {
        use cg_pcre2::options::{MATCH_INVALID_UTF, NO_JIT, UTF};
        const P1: &[u8] = br"x(?|(*scs:(1)(?<=(.)))|()){8}";
        const P2: &[u8] = br"f(?:(*scs:(+1,+2)(?<=(.)))|()){16}";
        // Pattern, subject, start, match options, libpcre2's ovector.
        type Row = (&'static [u8], &'static [u8], usize, u32, &'static [usize]);
        let rows: [Row; 10] = [
            (P1, b"abcdefghx", 0, 0, &[8, 9, 2, 3]),
            (P2, b"1234567890abcdef", 0, 0, &[15, 16, 1, 2, 16, 16]),
            (P1, b"zzzzzzzzx", 8, 0, &[8, 9, 8, 9]),
            (P1, b"zzzzzzzzx", 8, NO_UTF_CHECK, &[8, 9, 2, 3]),
            (P2, b"zzzzzzzzfab", 8, 0, &[8, 9, 7, 8, 9, 9]),
            (P2, b"zzzzzzzzfab", 8, NO_UTF_CHECK, &[8, 9, 0, 1, 9, 9]),
            (P1, b"xxxxxxxxx", 2, ANCHORED, &[2, 3, 2, 3]),
            (P1, b"xxxxxxxxx", 2, ANCHORED | NO_UTF_CHECK, &[2, 3, 0, 1]),
            (P1, b"xxxxxxxxx", 3, ANCHORED, &[3, 4, 3, 4]),
            (P1, b"xxxxxxxxx", 3, ANCHORED | NO_UTF_CHECK, &[3, 4, 2, 3]),
        ];
        for (p, s, start, mopts, want) in rows {
            let code = compile_with(p, UTF);
            let pat = String::from_utf8_lossy(p);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                // The second call makes the code (`bt_ask`'s test
                // default); the third runs it.
                for call in 0..3 {
                    let r0 = Regex::bt_runs();
                    let (rc, ov) = run(pcre2_match_8, code, s, start, mopts);
                    assert_eq!(
                        (rc, &ov[..]),
                        (i32::try_from(want.len() / 2).unwrap(), want),
                        "{pat} on {:?} at {start} ({mopts:#x}), call {call}",
                        String::from_utf8_lossy(s)
                    );
                    if call == 2 && maps_linear() {
                        let native = crate::code::resolve(code.cast_const())
                            .unwrap()
                            .regex()
                            .bt_native();
                        assert_eq!(native, Some(true), "{pat}: native code");
                        assert!(Regex::bt_runs() > r0, "{pat} at {start}: native runs");
                    }
                }
                pcre2_code_free_8(code);
            }
        }
        let valid: [&[u8]; 10] = [
            b"zzzzzzzzx",
            b"xxxxxxxxx",
            b"zzzzzzzzfab",
            b"zzzzabcdxyz",
            b"ab#abc word#wo",
            "zzzz\u{e9}x\u{20ac}x".as_bytes(),
            "zz\u{10348}abcdxyz".as_bytes(),
            "f\u{e9}ab zzzzf\u{20ac}a".as_bytes(),
            "w\u{e9}rd#w\u{e9} a\u{e9}c".as_bytes(),
            b"",
        ];
        // An invalid sequence immediately before the lookbehind's
        // position, or the start's.
        let invalid: [&[u8]; 4] = [
            b"zz\xffxzzx",
            b"\xc3\xa9\xffcdxyz",
            b"zzzzzzzz\xe2\x82fab",
            b"ab#\x80ab",
        ];
        let mut native_runs = 0;
        for p in [
            P1,
            P2,
            &br"()()()(?<=ab(*scs:(1,2,3))cd)xyz"[..],
            br"(\w+)#(*scs:(1)\w*(?<=(..)))",
            br"(a.c)(*scs:(1)a(?<=a)(.)c)",
            br"(.+)(*scs:(1)(?<=(.)).$)",
        ] {
            for copts in [UTF, UTF | MATCH_INVALID_UTF] {
                let pat = String::from_utf8_lossy(p);
                let code = compile_with(p, copts);
                let inv = copts & MATCH_INVALID_UTF != 0;
                let subs: Vec<&[u8]> = if inv {
                    valid.iter().chain(invalid.iter()).copied().collect()
                } else {
                    valid.to_vec()
                };
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for s in &subs {
                        let ok = std::str::from_utf8(s).is_ok();
                        for start in 0..=s.len() {
                            if !inv && start < s.len() && s[start] & 0xc0 == 0x80 {
                                continue;
                            }
                            let on = || {
                                format!(
                                    "{pat} ({copts:#x}) on {:?} at {start}",
                                    String::from_utf8_lossy(s)
                                )
                            };
                            let r0 = Regex::bt_runs();
                            if ok || inv {
                                let want = run(pcre2_match_8, code, s, start, NO_JIT);
                                let got = run(pcre2_match_8, code, s, start, 0);
                                assert_eq!(got, want, "{}: JIT = no JIT", on());
                            }
                            let want = run(pcre2_match_8, code, s, start, NO_JIT | NO_UTF_CHECK);
                            let got = run(pcre2_match_8, code, s, start, NO_UTF_CHECK);
                            assert_eq!(got, want, "{}: NO_UTF_CHECK", on());
                            let got = run(pcre2_jit_match_8, code, s, start, 0);
                            assert_eq!(got, want, "{}: pcre2_jit_match", on());
                            native_runs += Regex::bt_runs() - r0;
                        }
                    }
                    if maps_linear() {
                        let native = crate::code::resolve(code.cast_const())
                            .unwrap()
                            .regex()
                            .bt_native();
                        assert_eq!(native, Some(true), "{pat} ({copts:#x}): native code");
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
        if maps_linear() {
            assert!(native_runs > 0, "no native runs");
        }
    }

    /// The shipped driver acts on a native attempt's `Prune` and `Skip`
    /// outcome in UTF mode beside recursion (BT-verbs-ur, #2171), after a
    /// multi-unit character: each row's search over the whole subject
    /// answers as without the JIT, and as the same pattern with its verb
    /// removed does not, so the verb's outcome decides it. `(*SKIP)` at an
    /// attempt's start (`Skip { to }` with `to` the start) moves the search
    /// one character on. Every start answers as without the JIT too
    /// ([`utf_native_answers`]).
    #[cfg(not(miri))]
    #[test]
    fn a_utf_prune_or_skip_beside_recursion_reaches_the_driver() {
        use cg_pcre2::options::{NO_JIT, UTF};
        // Pattern, subject, the start whose native attempt ends with the
        // verb's outcome, the answer (from 0 and from that start), and the
        // answer with the verb removed.
        type Row = (&'static [u8], &'static str, usize, Outcome, Outcome);
        let rows: [Row; 4] = [
            // Start 2's attempt skips to 4, past start 3's match, which
            // never reaches the verb: the driver moves to the skip's
            // position, not to the next character.
            (
                br"(a)a(*SKIP)x(?1)|ab",
                "\u{e9}aab",
                2,
                (codes::ERROR_NOMATCH, vec![]),
                (1, vec![3, 5]),
            ),
            // Starts 2 and 3 prune, so their last alternatives never run,
            // and the search goes on to start 4's match.
            (
                br"(a)(*PRUNE)x|a(?1)|b",
                "\u{e9}aab",
                2,
                (1, vec![4, 5]),
                (1, vec![2, 4]),
            ),
            // `(*SKIP)` at the attempt's start: the skip goes nowhere, so
            // the search steps one character on, and start 3 never takes
            // `(b)`.
            (
                br"(*SKIP)a(?1)|(b)",
                "\u{e9}xb",
                3,
                (codes::ERROR_NOMATCH, vec![]),
                (2, vec![3, 4, 3, 4]),
            ),
            // Start 0's attempt skips to 2, past start 1's match, and
            // start 5 matches past a multi-unit character.
            (
                br"(a)a(*SKIP)c(?1)|ab",
                "aab\u{e9}aacaa",
                0,
                (2, vec![5, 9, 5, 6]),
                (1, vec![1, 3]),
            ),
        ];
        for (p, s, at, want, bare) in rows {
            let pat = String::from_utf8_lossy(p);
            let unverbed = pat.replace("(*SKIP)", "").replace("(*PRUNE)", "");
            for (q, w) in [(pat.to_string(), &want), (unverbed, &bare)] {
                let code = compile_with(q.as_bytes(), UTF);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    // The code is made on the second call that asks
                    // (docs/jit.md 3.7).
                    for _ in 0..2 {
                        let _ = run(pcre2_jit_match_8, code, s.as_bytes(), 0, 0);
                    }
                    for from in [0, at] {
                        let r0 = Regex::bt_runs();
                        let vm = run(pcre2_match_8, code, s.as_bytes(), from, NO_JIT);
                        let jit = run(pcre2_jit_match_8, code, s.as_bytes(), from, 0);
                        assert_eq!(&vm, w, "{q} on {s:?} from {from}: no JIT");
                        assert_eq!(&jit, w, "{q} on {s:?} from {from}: JIT");
                        if q == pat && maps_linear() {
                            let re = crate::code::resolve(code.cast_const()).unwrap();
                            let re = re.regex();
                            assert_eq!(re.bt_native(), Some(true), "{q}: native code");
                            assert!(
                                Regex::bt_runs() > r0,
                                "{q} on {s:?} from {from}: native runs"
                            );
                            // The attempt at `at` is native code's: it
                            // ends with status 0, which carries the verb's
                            // outcome, not with a bail.
                            let (st, found) =
                                re.bt_attempt_raw(s.as_bytes(), at, u32::MAX).unwrap();
                            assert_eq!((st, found), (0, None), "{q} at {at}: native attempt");
                        }
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
        let valid: [&[u8]; 6] = [
            "\u{e9}aab aab".as_bytes(),
            "\u{e9}aa aaxa".as_bytes(),
            "\u{e9}xb ab".as_bytes(),
            "aab\u{e9}aacaa abc".as_bytes(),
            "aaac\u{e9}aaba".as_bytes(),
            b"",
        ];
        utf_native_answers(
            &[
                br"(a)a(*SKIP)x(?1)|ab",
                br"(a)(*PRUNE)x|a(?1)|b",
                br"(*SKIP)a(?1)|(b)",
                br"(a)a(*SKIP)c(?1)|ab",
                br"(a+)(*SKIP)b(?1)|ab",
                br"(?1)(*PRUNE)x(a|ab)",
            ],
            &valid,
        );
    }

    /// Each pattern of `pats` compiled with `UTF` and with `UTF |
    /// MATCH_INVALID_UTF` gets native code that runs, and answers over
    /// `valid` (and, with `MATCH_INVALID_UTF`, malformed subjects) at
    /// every start as without the JIT.
    fn utf_native_answers(pats: &[&[u8]], valid: &[&[u8]]) {
        utf_native_answers_with(pats, valid, &[]);
    }

    /// [`utf_native_answers`] with `more_invalid`, malformed subjects of
    /// the caller's, beside the shared ones under `MATCH_INVALID_UTF`.
    fn utf_native_answers_with(pats: &[&[u8]], valid: &[&[u8]], more_invalid: &[&[u8]]) {
        use cg_pcre2::options::{MATCH_INVALID_UTF, NO_JIT, UTF};
        let invalid: [&[u8]; 4] = [b"ab\xffabc 55", b"abc\xc3", b"\x80a5c ab", b"xa\xe2\x82bc"];
        for &p in pats {
            for copts in [UTF, UTF | MATCH_INVALID_UTF] {
                let pat = String::from_utf8_lossy(p);
                let code = compile_with(p, copts);
                let subs: Vec<&[u8]> = if copts & MATCH_INVALID_UTF != 0 {
                    valid
                        .iter()
                        .chain(invalid.iter())
                        .chain(more_invalid.iter())
                        .copied()
                        .collect()
                } else {
                    valid.to_vec()
                };
                let starts = |s: &[u8]| {
                    (0..=s.len())
                        .filter(|&i| {
                            copts & MATCH_INVALID_UTF != 0 || i == s.len() || s[i] & 0xc0 != 0x80
                        })
                        .collect::<Vec<_>>()
                };
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    let mut want = Vec::new();
                    for s in &subs {
                        for start in starts(s) {
                            want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                        }
                    }
                    let r0 = Regex::bt_runs();
                    let mut got = Vec::new();
                    for s in &subs {
                        for start in starts(s) {
                            got.push(run(pcre2_jit_match_8, code, s, start, 0));
                        }
                    }
                    assert_eq!(got, want, "{pat} ({copts:#x}): JIT = no JIT");
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if maps_linear() {
                        assert_eq!(native, Some(true), "{pat} ({copts:#x}): native code");
                        assert!(Regex::bt_runs() > r0, "{pat} ({copts:#x}): native runs");
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A program with a mark-setting verb runs native code (BT-mark part 3,
    /// #1941), and `pcre2_get_mark` after `pcre2_jit_match` is the mark
    /// without the JIT at every start: the match path's mark after a match,
    /// and the last mark the call set after a no match, a `(*PRUNE)` or a
    /// `(*COMMIT)` (`B_LAST`, docs/jit.md section 3.2).
    #[cfg(not(miri))]
    #[test]
    fn a_mark_program_runs_native_code_and_reports_its_marks() {
        use crate::matching::pcre2_get_mark_8;
        use cg_pcre2::options::NO_JIT;
        // Pattern and subjects.
        const LIM: &[u8] = br"ab(*MARK:A)c|ax\d+y|a\d*\d*\d*q";
        const LIMS: &[u8] = b"abxaxa1111111111111111111111111";
        let cases: [(&[u8], [&[u8]; 3]); 6] = [
            (br"(*:pear)apple", [b"apple", b"xx apple", b"pear"]),
            (br"A(*PRUNE:A)B", [b"AC", b"xAB", b"AAC"]),
            (br"(*MARK:A)(*COMMIT:B)x", [b"ay", b"x", b"zax"]),
            (br"ab(*MARK:A)c|ad", [b"abxax", b"abc", b"xad"]),
            (br"ab(*MARK:A)c|ax\d+y", [b"abxax1q", b"abc", b"xax1y"]),
            (LIM, [LIMS, b"abc", b"xax1y"]),
        ];
        // `B_LAST` as an input word: on the subject, the native attempt at
        // 0 sets `A` and fails, the native one at 3 fails before any mark
        // (from `A` in `B_LAST`), and the call ends with the mark `A`. Each
        // row: the pattern, the subject, the call's return code, the
        // native runs it makes, and the match limit (0 for none).
        // - The driver keeps the last mark an attempt reported, so a no
        //   match's mark (`abxax`, `abxax1q`) does not show what the
        //   attempt at 3 left in `B_LAST`. A limit error does: on `LIMS`
        //   the native run at 5 bails, the VM's attempt there passes the
        //   match limit, and the error's mark is the call's last mark as
        //   the native attempt at 3 left it (#1763). Code mutant M-t-1
        //   (`attempt_mark` writes `B_LAST` unset) fails only this row.
        type Pin = (&'static [u8], &'static [u8], i32, u32, u32);
        let pinned: [Pin; 3] = [
            (br"ab(*MARK:A)c|ad", b"abxax", codes::ERROR_NOMATCH, 2, 0),
            (
                br"ab(*MARK:A)c|ax\d+y",
                b"abxax1q",
                codes::ERROR_NOMATCH,
                2,
                0,
            ),
            (LIM, LIMS, codes::ERROR_MATCHLIMIT, 3, 200),
        ];
        for (p, subs) in cases {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, 0);
            let pin = pinned.iter().find(|c| c.0 == p);
            // The pinned case's match limit, if any, for every call.
            let mc = match pin {
                // SAFETY: a fresh match context, freed below.
                Some(&(_, _, _, _, ml)) if ml > 0 => unsafe {
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    assert_eq!(pcre2_set_match_limit_8(mc, ml), 0);
                    mc
                },
                _ => ptr::null_mut(),
            };
            // The return code, ovector and mark of one call on a fresh
            // match data block.
            let call = |f: MatchFn, s: &[u8], at: usize, opt: u32| {
                // SAFETY: live code until the free below, a fresh match data
                // block freed here, a valid subject, a live match context or
                // NULL, and the mark (when not NULL) a NUL-terminated name in
                // the match data block.
                unsafe {
                    let md = pcre2_match_data_create_8(4, ptr::null_mut());
                    let rc = f(code, s.as_ptr(), s.len(), at, opt, md, mc);
                    let pairs = usize::try_from(rc).unwrap_or(0);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                            .to_vec();
                    let m = pcre2_get_mark_8(md);
                    let mark = (!m.is_null())
                        .then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec());
                    pcre2_match_data_free_8(md);
                    (rc, ov, mark)
                }
            };
            // SAFETY: live code until the free below.
            unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
            // The first call makes no code (`vm::bt::bt_ask`).
            let _ = call(pcre2_jit_match_8, subs[0], 0, 0);
            let r0 = Regex::bt_runs();
            let mut marked = 0;
            for s in subs {
                for at in 0..=s.len() {
                    let want = call(pcre2_match_8, s, at, NO_JIT);
                    let got = call(pcre2_jit_match_8, s, at, 0);
                    assert_eq!(
                        got,
                        want,
                        "{pat} on {:?} at {at}: got = pcre2_jit_match, wanted = no JIT",
                        String::from_utf8_lossy(s)
                    );
                    marked += usize::from(got.2.is_some());
                }
            }
            assert!(marked > 0, "{pat}: some call ends with a mark");
            if let Some(&(_, s, rc, n, _)) = pin {
                // A no match or an error whose mark an earlier attempt
                // set, a later attempt setting none: the mark survives it
                // in `B_LAST`.
                let want = (rc, Vec::new(), Some(b"A".to_vec()));
                assert_eq!(call(pcre2_match_8, s, 0, NO_JIT), want, "{pat}: VM");
                let r1 = Regex::bt_runs();
                assert_eq!(call(pcre2_jit_match_8, s, 0, 0), want, "{pat}: JIT");
                if maps_linear() {
                    assert_eq!(Regex::bt_runs() - r1, n, "{pat}: native attempts");
                }
            }
            if maps_linear() {
                // SAFETY: live code until the free below.
                let native = unsafe { crate::code::resolve(code.cast_const()) }
                    .unwrap()
                    .regex()
                    .bt_native();
                assert_eq!(native, Some(true), "{pat}: native code");
                assert!(Regex::bt_runs() > r0, "{pat}: native runs");
            }
            // SAFETY: live code and match context (or NULL), freed once.
            unsafe {
                pcre2_code_free_8(code);
                if !mc.is_null() {
                    pcre2_match_context_free_8(mc);
                }
            }
        }
    }

    /// Marks that differ from the last mark set, and `B_LAST` as an input,
    /// beside the forms the mark route leaves to the VM (BT-mark part 3,
    /// #1941). At every start `pcre2_jit_match`'s return code, ovector and
    /// `pcre2_get_mark` are the no-JIT call's; each pinned call ends with
    /// the mark it names; a row marked native runs native code, the others
    /// keep the VM (`bt_native()` not `Some(true)`).
    /// - `(*MARK:A)(?:a(*MARK:B)b|ac)` on `ac` and `(?:a(*:A)|b(*:B))+b`
    ///   on `ab`: the match path's mark (`A`), not the last one set (`B`).
    /// - `(?=a(*:A))ab|ac` and `(?>a(*:A))b|ac` on `ac`: a mark set in a
    ///   lookahead or an atomic group that the match backtracks out of is
    ///   no match's mark; on `ax`, no match with the mark `A`.
    /// - `a(*THEN:T)b|ac` on `ac`: the `(*THEN)` alternative's mark is not
    ///   the match's.
    /// - `(*SKIP:NAME)` beside a mark-setting verb (BT-skipname, #2232):
    ///   native code, a search that finds no mark bailing to the VM; one
    ///   whose name no `(*MARK)` has, in a program with one skip name,
    ///   ignored in native code (BT-skipname-ign, #2275); with no
    ///   mark-setting verb too (BT-skipname-nomark, #2310).
    /// - A mark beside a recursion (BT-mark-rec, #2328): native code,
    ///   including a mark set only inside the called group, which stays
    ///   the match's after the call returns.
    /// - A mark under `PCRE2_UTF` (BT-verbs-mu): native code, beside a
    ///   recursion too (BT-verbs-mur, #2463).
    /// - On the VM: `(*SKIP:NAME)` beside a lookaround.
    #[cfg(not(miri))]
    #[test]
    fn mark_route_reports_the_match_paths_mark() {
        use crate::matching::pcre2_get_mark_8;
        use cg_pcre2::options::{NO_JIT, NO_START_OPTIMIZE, UTF};
        type Mark = Option<&'static [u8]>;
        type Row = (
            &'static [u8],
            u32,
            bool,
            &'static [(&'static [u8], i32, Mark)],
        );
        let rows: [Row; 22] = [
            (
                br"(*MARK:A)(?:a(*MARK:B)b|ac)",
                0,
                true,
                &[(b"ac", 1, Some(b"A")), (b"ab", 1, Some(b"B"))],
            ),
            (br"(?:a(*:A)|b(*:B))+b", 0, true, &[(b"ab", 1, Some(b"A"))]),
            (
                br"(?=a(*:A))ab|ac",
                0,
                true,
                &[(b"ac", 1, None), (b"ax", codes::ERROR_NOMATCH, Some(b"A"))],
            ),
            (
                br"(?>a(*:A))b|ac",
                0,
                true,
                &[(b"ac", 1, None), (b"ax", codes::ERROR_NOMATCH, Some(b"A"))],
            ),
            (
                br"a(*THEN:T)b|ac",
                0,
                true,
                &[(b"ac", 1, None), (b"ab", 1, Some(b"T"))],
            ),
            // The three native `(*SKIP:NAME)` rows below each find their
            // mark: on `aab`, `aaaaaac` and `aaaaaac` backtracking reaches
            // the `(*SKIP:NAME)` with its `(*MARK)`'s frame below it.
            (
                br"(*MARK:A)a(*SKIP:A)b",
                0,
                true,
                &[(b"aab", 1, Some(b"A"))],
            ),
            // Not testinput1's `aaaa(*:N)a(*SKIP:N)(*PRUNE)b|a+c`: there
            // backtracking meets the `(*PRUNE)` first, which ends the
            // attempt, so the search never runs. Here the failing `b`
            // backtracks onto the `(*SKIP:N)`, which skips to 4, and the
            // match is `a+c` from 4, not from 0.
            (
                br"aaaa(*:N)a(*SKIP:N)b|a+c",
                0,
                true,
                &[(b"aaaaaac", 1, None), (b"aaaaab", 1, Some(b"N"))],
            ),
            (
                br"a(*MARK:A)aa(*MARK:A)a(*SKIP:A)b|a+c",
                0,
                true,
                &[(b"aaaaaac", 1, None), (b"aaaab", 1, Some(b"A"))],
            ),
            // No `(*MARK:B)`: the SKIP's site set is empty, and with one
            // skip name native code ignores it (BT-skipname-ign, #2275).
            (
                br"((*MARK:A))+a(*SKIP:B)b",
                0,
                true,
                &[
                    (b"aab", 2, Some(b"A")),
                    (b"aac", codes::ERROR_NOMATCH, None),
                ],
            ),
            // The `++` form ends each iteration with #2079's hider, which
            // native code does not take: the VM.
            (
                br"((*MARK:A))++a(*SKIP:B)b",
                0,
                false,
                &[
                    (b"aab", 2, Some(b"A")),
                    (b"aac", codes::ERROR_NOMATCH, None),
                ],
            ),
            // No mark-setting verb: on the mark route all the same
            // (BT-skipname-nomark, #2310); the `(*PRUNE)` ends the
            // attempt before backtracking reaches the `(*SKIP:N)`.
            (
                br"aaaaa(*SKIP:N)(*PRUNE)b|a+c",
                0,
                true,
                &[(b"aaaaaac", 1, None)],
            ),
            (
                br"a(?=.(*:X))(*SKIP:X)(*F)|(.)",
                0,
                false,
                &[(b"abc", 2, None)],
            ),
            // Native under `PCRE2_UTF` too since BT-verbs-mu.
            (
                br"a(*MARK:A)b|ac",
                UTF,
                true,
                &[(b"ab", 1, Some(b"A")), (b"ac", 1, None)],
            ),
            // A `(*MARK:NAME)` beside recursion (BT-mark-rec, #2328):
            // native outside UTF mode, and in it since BT-verbs-mur
            // (#2463).
            (br"(a)(*MARK:A)(?1)", 0, true, &[(b"aa", 2, Some(b"A"))]),
            (br"(a)(*MARK:A)(?1)", UTF, true, &[(b"aa", 2, Some(b"A"))]),
            // The mark is set only inside the called group, so native
            // code reports it only if it keeps the mark after the call
            // returns (tests/abi/jit.c `mark_rec`'s second pattern).
            (
                br"(?(DEFINE)(a(*MARK:X)))(?1)b",
                NO_START_OPTIMIZE,
                true,
                &[(b"abc", 1, Some(b"X")), (b"xaab", 1, Some(b"X"))],
            ),
            // A `(*SKIP:NAME)` beside recursion (#2329): its search finds
            // the mark inside the call, and the cut makes the call fail
            // (testinput2's pattern), so `aac` matches by the second
            // alternative.
            (
                br"(?:(a(*MARK:X)a+(*SKIP:X)b)){0}(?:(?1)|aac)",
                0,
                true,
                &[(b"aac", 1, None), (b"aaab", 1, Some(b"X"))],
            ),
            // The mark is set inside the call and the skip is outside it.
            (
                br"(?(DEFINE)(a(*MARK:X)))(?1)a+(*SKIP:X)b|a+c",
                0,
                true,
                &[(b"aaac", 1, None), (b"aaab", 1, Some(b"X"))],
            ),
            // The mark and the skip outside every call, beside a call
            // (#2329): no call is open below the found mark, so the
            // recursion arm ends the attempt as a `(*SKIP)` at the mark
            // (`btskipn::lemma_skipnr_cut`'s `vend` exit).
            (
                br"a(*MARK:X)a+(*SKIP:X)b|(x)(?1)|a+c",
                0,
                true,
                &[(b"aaac", 1, None), (b"aaab", 1, Some(b"X"))],
            ),
            // The mark is set outside the call and the skip is inside it.
            (
                br"(?(DEFINE)(a+(*SKIP:X)b))a(*MARK:X)(?1)|a+c",
                0,
                true,
                &[(b"aaac", 1, None), (b"aaab", 1, Some(b"X"))],
            ),
            // A `(*SKIP:NAME)` with no `(*MARK)` of its name beside
            // recursion (BT-skipname-ign-rec, #2444): on these pins no
            // call's or return's frame is below the verb, so native code
            // ignores it as the VM does, and no attempt bails.
            (
                br"(a|b(?1))(*SKIP:Q)x|a",
                0,
                true,
                &[(b"ay", 1, None), (b"ax", 2, None)],
            ),
            (
                br"(*MARK:M)a(*SKIP:N)(*F)|(x)(?1)|a",
                0,
                true,
                &[(b"a", 1, None), (b"y", codes::ERROR_NOMATCH, Some(b"M"))],
            ),
        ];
        for (p, opts, native_row, pins) in rows {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, opts);
            let call = |f: MatchFn, s: &[u8], at: usize, opt: u32| {
                // SAFETY: live code until the free below, a fresh match data
                // block freed here, a valid subject, and the mark (when not
                // NULL) a NUL-terminated name in the match data block.
                unsafe {
                    let md = pcre2_match_data_create_8(4, ptr::null_mut());
                    let rc = f(code, s.as_ptr(), s.len(), at, opt, md, ptr::null_mut());
                    let pairs = usize::try_from(rc).unwrap_or(0);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                            .to_vec();
                    let m = pcre2_get_mark_8(md);
                    let mark = (!m.is_null())
                        .then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec());
                    pcre2_match_data_free_8(md);
                    (rc, ov, mark)
                }
            };
            // SAFETY: live code until the free below.
            unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
            // The first call makes no code (`vm::bt::bt_ask`).
            let _ = call(pcre2_jit_match_8, pins[0].0, 0, 0);
            let (r0, b0) = (Regex::bt_runs(), Regex::bt_bails());
            for &(s, rc, mark) in pins {
                let want = call(pcre2_match_8, s, 0, NO_JIT);
                assert_eq!(
                    (want.0, want.2.as_deref()),
                    (rc, mark),
                    "{pat} on {:?}: no JIT",
                    String::from_utf8_lossy(s)
                );
                for at in 0..=s.len() {
                    let want = call(pcre2_match_8, s, at, NO_JIT);
                    let got = call(pcre2_jit_match_8, s, at, 0);
                    assert_eq!(
                        got,
                        want,
                        "{pat} on {:?} at {at}: JIT = no JIT",
                        String::from_utf8_lossy(s)
                    );
                }
            }
            // SAFETY: live code until the free below.
            let native = unsafe { crate::code::resolve(code.cast_const()) }
                .unwrap()
                .regex()
                .bt_native();
            let bails = Regex::bt_bails() - b0;
            eprintln!("{pat}: bt_native {native:?}, {bails} bails");
            if native_row && maps_linear() {
                assert_eq!(native, Some(true), "{pat}: native code");
                assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                // Every native `(*SKIP:NAME)` row's search finds its mark
                // at every start of its pins, so no attempt bails: the
                // found path ends the attempt in native code. The row
                // with no mark-setting verb (#2310) has no mark to find;
                // its `(*PRUNE)` ends each attempt before backtracking
                // reaches the `(*SKIP:N)`, so it does not bail either.
                // Nor do the two BT-skipname-ign-rec rows (#2444): no
                // mark has the name, no call's frame is below the verb,
                // and native code ignores it. The two `(?(DEFINE)` rows
                // with a `(*SKIP:X)` have a call's frames between the
                // skip and its mark, where the search bails (#2329 cuts
                // only at a mark inside the innermost call), and the VM
                // runs those attempts again.
                if p.windows(7).any(|w| w == b"(*SKIP:") {
                    if p.starts_with(b"(?(DEFINE)(") {
                        assert!(bails > 0, "{pat}: a search past a call bails");
                    } else {
                        assert_eq!(bails, 0, "{pat}: a found search bails");
                    }
                }
            } else if !native_row {
                assert_ne!(native, Some(true), "{pat}: the VM");
            }
            // SAFETY: live code, freed once.
            unsafe { pcre2_code_free_8(code) };
        }
    }

    /// Mark-setting verbs and `(*SKIP:NAME)` under `PCRE2_UTF` in native
    /// code (BT-verbs-mu): programs of `btutf_mark::mark_u` (no
    /// lookaround; recursion beside them since BT-verbs-mur, #2463) get
    /// code with the bail class. Around 2-,
    /// 3- and 4-unit characters, at every start, `pcre2_jit_match`'s
    /// return code, ovector and `pcre2_get_mark` are the no-JIT call's,
    /// on a match and on no match, with a named mark set past a
    /// multi-unit character too; a native run bails at the first unit at
    /// or above 0x80 it reads and the VM answers that attempt. Each row
    /// runs native code, and some of its runs answer without a bail.
    /// Under `PCRE2_MATCH_INVALID_UTF` too, beside an invalid sequence,
    /// where only the answers are checked.
    #[cfg(not(miri))]
    #[test]
    fn mark_route_utf_runs_native_code() {
        use crate::matching::pcre2_get_mark_8;
        use cg_pcre2::options::{MATCH_INVALID_UTF, NO_JIT, UTF};
        let wide: [&[u8]; 3] = [b"\xc3\xa9", b"\xe2\x82\xac", b"\xf0\x9f\x98\x80"];
        // The named cutting verbs too (`(*PRUNE:P)`, `(*COMMIT:C)`), the
        // pinned rows' (`mark_route_utf_answers_as_libpcre2`), so that
        // their native admission in UTF mode is asserted as well.
        // BT-verbs-mu2 (#2429): unnamed cutting verbs beside a mark, the
        // UTF twin census's four and two more.
        // BT-verbs-mur (#2463): a mark and a `(*SKIP:NAME)` beside
        // recursion, the UTF twin census's two, last.
        let rows: [(&[u8], &[&[u8]]); 16] = [
            (
                br"aaaaa(*SKIP:N)(*PRUNE)b|a+c",
                &[b"aaaaaac", b"aaaaab", b"aaaaac"],
            ),
            (
                br"aaaaa(*:n)(*MARK:m)(*PRUNE)(*SKIP:m)m|a+",
                &[b"aaaaam", b"aaaaaa", b"aaaaab"],
            ),
            (
                br"aaaa(*:N)a(*SKIP:N)(*PRUNE)b|a+c",
                &[b"aaaaaac", b"aaaaab", b"aaaaac"],
            ),
            (
                br"aaaaa(*:m)(*MARK:m)(*PRUNE)(*SKIP:m)m|a+",
                &[b"aaaaam", b"aaaaaa", b"aaaaab"],
            ),
            (br"a(*MARK:A)b(*COMMIT)c|ad", &[b"abc", b"abd", b"ad"]),
            (br"a(*:X)(*SKIP)b|a.", &[b"ab", b"ac", b"aab"]),
            (br"a(*MARK:X)b|c(*MARK:Y)d", &[b"ab", b"cd", b"ax", b"cx"]),
            (br"a(*PRUNE:P)b|ac", &[b"ab", b"ac", b"ax", b"aac"]),
            (br"a(*COMMIT:C)b|ac", &[b"ab", b"ac", b"xab", b"aac"]),
            (br"a(*MARK:x)b|ac", &[b"ab", b"ac", b"aac"]),
            (br"(*:pear)apple", &[b"apple", b"appl"]),
            (br"(?:x(*MARK:A)|y(*MARK:B))z", &[b"xz", b"yz", b"xy"]),
            (br"a(*:m)(*SKIP:m)b|.c", &[b"aab", b"ac", b"aac"]),
            (br"aaaa(*:N)a(*SKIP:N)b|a+c", &[b"aaaaaac", b"aaaaab"]),
            (
                br"(?>this line\s*((?R)|)(*MARK:A))",
                &[b"this line", b"this line this line", b"this  line"],
            ),
            (
                br"(?:(a(*MARK:X)a+(*SKIP:X)b)){0}(?:(?1)|aac)",
                &[b"aac", b"aaab", b"aab", b"aaaab"],
            ),
        ];
        for opts in [UTF, UTF | MATCH_INVALID_UTF] {
            for (p, ascii) in rows {
                let pat = String::from_utf8_lossy(p);
                // The ASCII subjects, then each with a wide character
                // before, inside and after it, and (with
                // `PCRE2_MATCH_INVALID_UTF`) an invalid sequence beside one.
                let mut subjects: Vec<Vec<u8>> = ascii.iter().map(|s| s.to_vec()).collect();
                for s in ascii {
                    for w in wide {
                        subjects.push([w, *s].concat());
                        subjects.push([&s[..1], w, &s[1..]].concat());
                        subjects.push([*s, w].concat());
                    }
                    if opts & MATCH_INVALID_UTF != 0 {
                        subjects.push([b"\xc3a\xff".as_slice(), s].concat());
                    }
                }
                let code = compile_with(p, opts);
                let call = |f: MatchFn, s: &[u8], at: usize, opt: u32| {
                    // SAFETY: live code until the free below, a fresh match
                    // data block freed here, a valid subject, and the mark
                    // (when not NULL) a NUL-terminated name in the match
                    // data block.
                    unsafe {
                        let md = pcre2_match_data_create_8(4, ptr::null_mut());
                        let rc = f(code, s.as_ptr(), s.len(), at, opt, md, ptr::null_mut());
                        let pairs = usize::try_from(rc).unwrap_or(0);
                        let ov =
                            core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                                .to_vec();
                        let m = pcre2_get_mark_8(md);
                        let mark = (!m.is_null())
                            .then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec());
                        pcre2_match_data_free_8(md);
                        (rc, ov, mark)
                    }
                };
                // SAFETY: live code until the free below.
                unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
                // The first call makes no code (`vm::bt::bt_ask`).
                let _ = call(pcre2_jit_match_8, &subjects[0], 0, 0);
                let (r0, b0) = (Regex::bt_runs(), Regex::bt_bails());
                for s in &subjects {
                    // Starts at characters only: `pcre2_jit_match` does not
                    // check the start offset, as upstream's does not.
                    for at in (0..=s.len()).filter(|&at| at == s.len() || s[at] & 0xc0 != 0x80) {
                        let want = call(pcre2_match_8, s, at, NO_JIT);
                        let got = call(pcre2_jit_match_8, s, at, 0);
                        assert_eq!(
                            got,
                            want,
                            "{pat} ({opts:#x}) on {:?} at {at}: JIT = no JIT",
                            String::from_utf8_lossy(s)
                        );
                    }
                }
                // SAFETY: live code until the free below.
                let native = unsafe { crate::code::resolve(code.cast_const()) }
                    .unwrap()
                    .regex()
                    .bt_native();
                let (runs, bails) = (Regex::bt_runs() - r0, Regex::bt_bails() - b0);
                eprintln!("{pat} ({opts:#x}): bt_native {native:?}, {runs} runs, {bails} bails");
                if opts == UTF && maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(runs > bails, "{pat}: native runs that answer");
                }
                // SAFETY: live code, freed once.
                unsafe { pcre2_code_free_8(code) };
            }
        }
    }

    /// [`mark_route_utf_runs_native_code`]'s route pinned to libpcre2-8
    /// 10.49 (BT-verbs-mu): its answers (a C probe over `pcre2_match`
    /// with `PCRE2_NO_JIT` and `pcre2_jit_match`, which agree) for a
    /// `(*MARK)` after a 2- and a 4-unit character, a `(*SKIP:NAME)`
    /// whose resume lands on a character's start after a multi-unit one,
    /// named `(*PRUNE)` and `(*COMMIT)` leaving their mark on no match,
    /// and one row under `PCRE2_MATCH_INVALID_UTF` beside an invalid
    /// sequence. Each row's three JIT calls (the second makes the code)
    /// and its no-JIT call give libpcre2's return code, ovector and mark.
    #[cfg(not(miri))]
    #[test]
    fn mark_route_utf_answers_as_libpcre2() {
        use crate::matching::pcre2_get_mark_8;
        use cg_pcre2::options::{MATCH_INVALID_UTF, NO_JIT, UTF};
        // Pattern, compile options, subject, libpcre2's return code,
        // ovector and mark.
        type Row = (
            &'static [u8],
            u32,
            &'static [u8],
            i32,
            &'static [usize],
            Option<&'static [u8]>,
        );
        let rows: [Row; 7] = [
            (
                br"a(*MARK:X)b|c(*MARK:Y)d",
                UTF,
                b"\xc3\xa9ab",
                1,
                &[2, 4],
                Some(b"X"),
            ),
            (
                br"a(*MARK:X)b|c(*MARK:Y)d",
                UTF,
                b"\xf0\x9f\x98\x80cd",
                1,
                &[4, 6],
                Some(b"Y"),
            ),
            (
                br"a(*:m)(*SKIP:m)b|.c",
                UTF,
                b"\xc3\xa9a\xe2\x82\xacc",
                1,
                &[3, 7],
                None,
            ),
            (
                br".(*:m)(*SKIP:m)b|.c",
                UTF,
                b"\xc3\xa9\xc3\xa9c",
                -1,
                &[],
                Some(b"m"),
            ),
            (br"a(*PRUNE:P)b|ac", UTF, b"\xc3\xa9ax", -1, &[], Some(b"P")),
            (
                br"a(*COMMIT:C)b|ac",
                UTF,
                b"\xe2\x82\xacac",
                -1,
                &[],
                Some(b"C"),
            ),
            (
                br"a(*MARK:X)b|c(*MARK:Y)d",
                UTF | MATCH_INVALID_UTF,
                b"\xc3a\xffab",
                1,
                &[3, 5],
                Some(b"X"),
            ),
        ];
        for (p, opts, s, rc0, ov0, mark0) in rows {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, opts);
            let call = |f: MatchFn, opt: u32| {
                // SAFETY: live code until the free below, a fresh match
                // data block freed here, a valid subject, and the mark
                // (when not NULL) a NUL-terminated name in the match data
                // block.
                unsafe {
                    let md = pcre2_match_data_create_8(4, ptr::null_mut());
                    let rc = f(code, s.as_ptr(), s.len(), 0, opt, md, ptr::null_mut());
                    let pairs = usize::try_from(rc).unwrap_or(0);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                            .to_vec();
                    let m = pcre2_get_mark_8(md);
                    let mark = (!m.is_null())
                        .then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec());
                    pcre2_match_data_free_8(md);
                    (rc, ov, mark)
                }
            };
            let want = (rc0, ov0.to_vec(), mark0.map(<[u8]>::to_vec));
            assert_eq!(
                call(pcre2_match_8, NO_JIT),
                want,
                "{pat}: no JIT = libpcre2"
            );
            // SAFETY: live code until the free below.
            unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
            for n in 0..3 {
                assert_eq!(
                    call(pcre2_jit_match_8, 0),
                    want,
                    "{pat}: JIT call {n} = libpcre2"
                );
            }
            // SAFETY: live code, freed once.
            unsafe { pcre2_code_free_8(code) };
        }
    }

    /// A `(*SKIP:NAME)` whose search finds no mark of its name in native
    /// code (BT-skipname, #2232): the native attempt bails and the VM runs
    /// that attempt again (JS8). Under every match limit from 1 up, the
    /// JIT call's return code, ovector and mark are the no-JIT call's, so
    /// the bail charges the limit nothing the VM alone would not. Where no
    /// `(*MARK)` has its name and every `(*SKIP:NAME)` names one mark
    /// (BT-skipname-ign, #2275), native code ignores it, the attempt
    /// going on below it, with the same answers under every limit.
    #[cfg(not(miri))]
    #[test]
    fn a_skip_name_without_its_mark_bails_without_charging_the_limit() {
        use crate::matching::pcre2_get_mark_8;
        use cg_pcre2::options::NO_JIT;
        type Case = (&'static [u8], &'static [&'static [u8]]);
        // A `(*MARK:B)` on another path, so the program gets code
        // (`btskipn::skip_marked`, #2246) and the search finds none; and
        // (#2275) no `(*MARK:B)` at all.
        let cases: [Case; 4] = [
            (
                br"(*MARK:A)a(*SKIP:B)b|(*MARK:B)z|a+c",
                &[b"aac", b"aaab", b"xaaaac"],
            ),
            (
                br"a(*MARK:A)aa(*MARK:A)a(*SKIP:B)b|(*MARK:B)z|a+c",
                &[b"aaaaaac", b"aaaab", b"aaaaaaaab"],
            ),
            (br"(*MARK:A)a+(*SKIP:B)b|a+c", &[b"aac", b"aaab", b"xaaaac"]),
            (
                br"aaa(*PRUNE:A)a(*SKIP:A)b|a+c",
                &[b"aaaaaac", b"aaaab", b"aaaaaaaab"],
            ),
        ];
        for (p, subs) in cases {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, 0);
            let call = |f: MatchFn, s: &[u8], opt: u32, mc: *mut MatchContext| {
                // SAFETY: live code until the free below, a fresh match data
                // block freed here, a valid subject, a live match context or
                // NULL, and the mark (when not NULL) a NUL-terminated name in
                // the match data block.
                unsafe {
                    let md = pcre2_match_data_create_8(4, ptr::null_mut());
                    let rc = f(code, s.as_ptr(), s.len(), 0, opt, md, mc);
                    let pairs = usize::try_from(rc).unwrap_or(0);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                            .to_vec();
                    let m = pcre2_get_mark_8(md);
                    let mark = (!m.is_null())
                        .then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec());
                    pcre2_match_data_free_8(md);
                    (rc, ov, mark)
                }
            };
            // SAFETY: live code until the free below.
            unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
            // The first call makes no code (`vm::bt::bt_ask`).
            let _ = call(pcre2_jit_match_8, subs[0], 0, ptr::null_mut());
            let r0 = Regex::bt_runs();
            let mut limited = 0;
            for &s in subs {
                for ml in (1..=64).chain([cg_pcre2::defaults::MATCH_LIMIT]) {
                    // SAFETY: a fresh match context, freed below.
                    let mc = unsafe {
                        let mc = pcre2_match_context_create_8(ptr::null_mut());
                        assert_eq!(pcre2_set_match_limit_8(mc, ml), 0);
                        mc
                    };
                    let want = call(pcre2_match_8, s, NO_JIT, mc);
                    let got = call(pcre2_jit_match_8, s, 0, mc);
                    assert_eq!(
                        got,
                        want,
                        "{pat} on {:?}, match limit {ml}: JIT = no JIT",
                        String::from_utf8_lossy(s)
                    );
                    if want.0 == codes::ERROR_MATCHLIMIT {
                        limited += 1;
                    }
                    // SAFETY: the context created above, freed once.
                    unsafe { pcre2_match_context_free_8(mc) };
                }
            }
            assert!(limited > 0, "{pat}: some limit is reached");
            // SAFETY: live code until the free below.
            let native = unsafe { crate::code::resolve(code.cast_const()) }
                .unwrap()
                .regex()
                .bt_native();
            if maps_linear() {
                assert_eq!(native, Some(true), "{pat}: native code");
                assert!(Regex::bt_runs() > r0, "{pat}: native runs");
            }
            // SAFETY: live code, freed once.
            unsafe { pcre2_code_free_8(code) };
        }
    }

    /// A `(*SKIP:NAME)` program whose native runs keep bailing (its search
    /// finds no mark of its name, #2246) has its code turned off after a
    /// window of 64 runs of which more than half bailed
    /// (`vm::bt::note_skip`): later calls take no native run. One whose
    /// search finds its mark never bails and keeps its code, and so does
    /// one whose marks an atomic group drops (BT-skipname-hid). Every call's
    /// return code, ovector and mark are `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn a_skip_name_that_keeps_bailing_leaves_the_code() {
        use crate::matching::pcre2_get_mark_8;
        use cg_pcre2::options::{EXTENDED, NO_JIT};
        // testinput1's programs whose search finds no mark: the atomic
        // group drops the mark's frame, where the code ignores the verb
        // and never bails (BT-skipname-hid, #2471), or the mark is set
        // after the `(*SKIP:B)`, on another branch. Then a control whose
        // search finds its mark.
        let cases: [(&[u8], u32, &[u8], bool); 5] = [
            (br"a(?>(*:X))(*SKIP:X)(*F)|(.)", 0, b"abc", false),
            (br"(?>a(*:1))(?>b(*:1))(*SKIP:1)x|.*", 0, b"abc", false),
            (br"(?>a(*:1))(?>b)(*SKIP:1)x|.*", 0, b"abc", false),
            (
                br"A(*MARK:A)A+(*SKIP:B)(B|Z) | AC(*:B)",
                EXTENDED,
                b"AAAC",
                true,
            ),
            (br"aaaa(*:N)a(*SKIP:N)b|a+c", 0, b"aaaaac", false),
        ];
        for (p, opts, s, trips) in cases {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, opts);
            let call = |opt: u32| {
                // SAFETY: live code until the free below, a fresh match data
                // block freed here, a valid subject, and the mark (when not
                // NULL) a NUL-terminated name in the match data block.
                unsafe {
                    let md = pcre2_match_data_create_8(4, ptr::null_mut());
                    let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, opt, md, ptr::null_mut());
                    let pairs = usize::try_from(rc).unwrap_or(0);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                            .to_vec();
                    let m = pcre2_get_mark_8(md);
                    let mark = (!m.is_null())
                        .then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec());
                    pcre2_match_data_free_8(md);
                    (rc, ov, mark)
                }
            };
            // SAFETY: live code until the free below.
            unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
            let want = call(NO_JIT);
            assert!(want.0 > 0, "{pat}: no match");
            // The first call makes no code (`vm::bt::bt_ask`).
            assert_eq!(call(0), want, "{pat}: first call");
            let (r0, b0) = (Regex::bt_runs(), Regex::bt_bails());
            for i in 0..64 {
                assert_eq!(call(0), want, "{pat}: call {i}: JIT = no JIT");
            }
            let (r1, b1) = (Regex::bt_runs(), Regex::bt_bails());
            assert_eq!(call(0), want, "{pat}: last call: JIT = no JIT");
            let r2 = Regex::bt_runs();
            if maps_linear() {
                // SAFETY: live code until the free below.
                let native = unsafe { crate::code::resolve(code.cast_const()) }
                    .unwrap()
                    .regex()
                    .bt_native();
                assert_eq!(native, Some(true), "{pat}: native code");
                assert!(r1 >= r0 + 64, "{pat}: native runs: {}", r1 - r0);
                if trips {
                    assert!(b1 - b0 > 32, "{pat}: bails: {}", b1 - b0);
                    assert_eq!(r2, r1, "{pat}: after the window, no native run");
                } else {
                    assert_eq!(b1, b0, "{pat}: a found search bails");
                    assert!(r2 > r1, "{pat}: the code stays on");
                }
            }
            // SAFETY: live code, freed once.
            unsafe { pcre2_code_free_8(code) };
        }
        // Within one call: 256 starts whose runs bail before the match at
        // the last `a`. The window closes inside the call, which then takes
        // no native run (`state.bt.on`), so the call takes at most 64.
        let p = br"a(*SKIP:X)b|(*:X)c";
        let mut s = vec![b'a'; 256];
        s.push(b'b');
        let code = compile_with(p, 0);
        let call = |opt: u32| {
            // SAFETY: live code until the free below, a fresh match data
            // block freed here, a valid subject, and the mark (when not
            // NULL) a NUL-terminated name in the match data block.
            unsafe {
                let md = pcre2_match_data_create_8(4, ptr::null_mut());
                let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, opt, md, ptr::null_mut());
                let pairs = usize::try_from(rc).unwrap_or(0);
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                    .to_vec();
                let m = pcre2_get_mark_8(md);
                let mark =
                    (!m.is_null()).then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec());
                pcre2_match_data_free_8(md);
                (rc, ov, mark)
            }
        };
        // SAFETY: live code until the free below.
        unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
        let want = call(NO_JIT);
        assert_eq!(want.0, 1, "within a call: match");
        assert_eq!(want.1, vec![255, 257], "within a call: ovector");
        // The first call makes no code (`vm::bt::bt_ask`).
        let first = call(0);
        assert_eq!(first, want, "within a call: first call");
        let r0 = Regex::bt_runs();
        assert_eq!(call(0), want, "within a call: JIT = no JIT");
        let r1 = Regex::bt_runs();
        if maps_linear() {
            // SAFETY: live code until the free below.
            let native = unsafe { crate::code::resolve(code.cast_const()) }
                .unwrap()
                .regex()
                .bt_native();
            assert_eq!(native, Some(true), "within a call: native code");
            assert!(r1 > r0, "within a call: no native run");
            assert!(r1 - r0 <= 64, "within a call: native runs: {}", r1 - r0);
        }
        // SAFETY: live code, freed once.
        unsafe { pcre2_code_free_8(code) };
    }

    /// A `(*SKIP:NAME)` with no `(*MARK)` of its name (BT-skipname-ign,
    /// #2275) in an attempt upstream never re-runs: anchored (the match
    /// option or the pattern's `^`), or a `PCRE2_FIRSTLINE` attempt at a
    /// newline (`MatchState::no_rerun`). There its search finding nothing
    /// ends the attempt with no match (`verbs::skip_name`), where native
    /// code would ignore it and go on; `attempt_in` declines such an
    /// attempt, so the JIT call answers as the no-JIT one at every start.
    /// A program with an unnamed `(*SKIP)` has no ignore template, as the
    /// count of ignored names the VM carries past it is not native code's.
    #[cfg(not(miri))]
    #[test]
    fn an_ignored_skip_name_keeps_no_match_where_upstream_does_not_rerun() {
        use cg_pcre2::options::{ANCHORED, FIRSTLINE, MULTILINE, NO_JIT, NO_START_OPTIMIZE, UTF};
        // Each row's pattern, compile options, match options, subjects,
        // whether it has native code and, where every attempt is one
        // upstream never re-runs, whether the JIT calls run native code:
        // not for a program with an ignore template (the gate), but for
        // one whose every `(*SKIP:NAME)` has a mark site (#2245, #2295).
        type Row = (
            &'static [u8],
            u32,
            u32,
            &'static [&'static [u8]],
            bool,
            Option<bool>,
        );
        let rows: [Row; 25] = [
            // Match-time anchoring.
            (
                br"(*MARK:A)a+(*SKIP:B)b|a+c",
                0,
                ANCHORED,
                &[b"aac", b"aab", b"xaac"],
                true,
                Some(false),
            ),
            // With no mark-setting verb (BT-skipname-nomark, #2310): the
            // mark route's ignore template, and the same gate.
            (
                br"a+(*SKIP:B)b|a+c",
                0,
                ANCHORED,
                &[b"aac", b"aab", b"xaac"],
                true,
                Some(false),
            ),
            (
                br"a+(*SKIP:B)b|a+c",
                ANCHORED,
                0,
                &[b"aac", b"aab"],
                true,
                Some(false),
            ),
            // Inferred anchoring: the pattern's `^` and `\A`.
            (
                br"^(?:(*MARK:A)a+(*SKIP:B)b|a+c)",
                0,
                0,
                &[b"aac", b"aab"],
                true,
                Some(false),
            ),
            (
                br"^(*MARK:A)a+(*SKIP:B)b|^a+c",
                0,
                0,
                &[b"aac", b"aab"],
                true,
                Some(false),
            ),
            (
                br"\A(?:(*MARK:A)a+(*SKIP:B)b|a+c)",
                0,
                0,
                &[b"aac", b"aab"],
                true,
                Some(false),
            ),
            // Compile-time anchoring.
            (
                br"(*MARK:A)a+(*SKIP:B)b|a+c",
                ANCHORED,
                0,
                &[b"aac", b"aab"],
                true,
                Some(false),
            ),
            // A `PCRE2_FIRSTLINE` attempt at a newline.
            (
                b"(*MARK:A)\\na+(*SKIP:B)b|\\na+c",
                FIRSTLINE,
                0,
                &[b"\naac", b"\naab", b"x\naac"],
                true,
                None,
            ),
            // tests/match_semantics.rs's `skip_name_unmatched_rerun_rules`.
            (
                br"(?:a(*SKIP:m)x|a(*:n)d)",
                ANCHORED,
                0,
                &[b"aa"],
                true,
                Some(false),
            ),
            (
                br"(?:a(*SKIP:m)x|a(*:n)d)",
                0,
                ANCHORED,
                &[b"aa"],
                true,
                Some(false),
            ),
            (
                br"(?:a(*SKIP:m)x|a(*:n)d)",
                MULTILINE,
                0,
                &[b"aa"],
                true,
                None,
            ),
            (
                br"^(?:a(*SKIP:m)x|a(*:n)d)",
                MULTILINE,
                0,
                &[b"aa"],
                true,
                None,
            ),
            (
                br"(?:a(*SKIP:m)x|a(*:n)d)",
                FIRSTLINE,
                0,
                &[b"aa"],
                true,
                None,
            ),
            (
                br"(?:(*SKIP:m)x|(*:n)\nd)",
                FIRSTLINE,
                0,
                &[b"\nd"],
                true,
                None,
            ),
            // An ignore count carried past a forward `(*SKIP)` into a
            // `PCRE2_FIRSTLINE` attempt at a newline: native code keeps no
            // count, so a program with an unnamed `(*SKIP)` has no ignore
            // template (`btskipn::no_plain_skip`) and stays on the VM.
            (
                br"(*MARK:A)a(*SKIP:B)x|ab(*SKIP)(*F)|\nd(*SKIP:B)y|\n",
                FIRSTLINE | NO_START_OPTIMIZE,
                0,
                &[b"ab\ndz"],
                false,
                None,
            ),
            (
                br"(*MARK:A)a(*SKIP:B)x|ab(*SKIP)(*F)|\nd(*SKIP:B)y|\n",
                NO_START_OPTIMIZE,
                0,
                &[b"ab\ndz"],
                false,
                None,
            ),
            // #2245 programs: every `(*SKIP:NAME)` has a mark site, so no
            // ignore template and no gate (#2295): their attempts upstream
            // never re-runs keep native code, whose search that finds
            // nothing bails to the VM.
            (
                br"(*MARK:A)a+(*SKIP:A)b|a+c",
                0,
                ANCHORED,
                &[b"aac", b"aab", b"xaac"],
                true,
                Some(true),
            ),
            (
                br"(*MARK:A)a+(*SKIP:A)b|a+c",
                ANCHORED,
                0,
                &[b"aac", b"aab", b"xaac"],
                true,
                Some(true),
            ),
            (
                br"(*MARK:A)a+(*SKIP:A)b|a+c",
                FIRSTLINE,
                0,
                &[b"aac", b"aab", b"xaac", b"x\naac"],
                true,
                None,
            ),
            // The atomic group drops the mark's frame, so the ignore
            // template of BT-skipname-hid (#2471), and the gate. (The `++`
            // form ends each iteration with #2079's hider, which native
            // code does not take: the VM, in the row after these three.)
            (
                br"(?>(*MARK:A))+a(*SKIP:A)b",
                0,
                ANCHORED,
                &[b"aaab", b"ab"],
                true,
                Some(false),
            ),
            (
                br"(?>(*MARK:A))+a(*SKIP:A)b",
                ANCHORED,
                0,
                &[b"aaab", b"ab"],
                true,
                Some(false),
            ),
            (
                br"(?>(*MARK:A))+a(*SKIP:A)b",
                FIRSTLINE,
                0,
                &[b"aaab", b"ab", b"x\naaab"],
                true,
                None,
            ),
            (
                br"((*MARK:A))++a(*SKIP:A)b",
                0,
                ANCHORED,
                &[b"aaab", b"ab"],
                false,
                None,
            ),
            // In UTF mode the mark's layout has the bail class, so the same
            // instructions keep the scan, with no ignore and no gate: the
            // attempts keep native code. Outside UTF mode, the ignore and
            // the gate.
            (
                br"(?>a(*:1))(?>b)(*SKIP:1)x|.*",
                UTF | ANCHORED,
                0,
                &[b"abx", b"aby"],
                true,
                Some(true),
            ),
            (
                br"(?>a(*:1))(?>b)(*SKIP:1)x|.*",
                ANCHORED,
                0,
                &[b"abx", b"aby"],
                true,
                Some(false),
            ),
        ];
        let mut differ = Vec::new();
        for (p, copts, mopts, subs, has_native, runs) in rows {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, copts);
            let call = |f: MatchFn, s: &[u8], at: usize, opt: u32| {
                // SAFETY: live code until the free below, a fresh match data
                // block freed here and a valid subject.
                unsafe {
                    let md = pcre2_match_data_create_8(4, ptr::null_mut());
                    let rc = f(code, s.as_ptr(), s.len(), at, opt, md, ptr::null_mut());
                    let pairs = usize::try_from(rc).unwrap_or(0);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                            .to_vec();
                    pcre2_match_data_free_8(md);
                    (rc, ov)
                }
            };
            // SAFETY: live code until the free below.
            unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
            // The first call makes no code (`vm::bt::bt_ask`).
            // `pcre2_match` takes the JIT code unless `PCRE2_NO_JIT` (and
            // keeps `PCRE2_ANCHORED`, which `pcre2_jit_match` drops).
            let _ = call(pcre2_match_8, subs[0], 0, mopts);
            let r0 = Regex::bt_runs();
            for &s in subs {
                for at in 0..=s.len() {
                    let want = call(pcre2_match_8, s, at, mopts | NO_JIT);
                    let got = call(pcre2_match_8, s, at, mopts);
                    if got != want {
                        differ.push(format!(
                            "{pat} on {:?} at {at}: JIT {got:?}, no JIT {want:?}",
                            String::from_utf8_lossy(s)
                        ));
                    }
                }
            }
            let ran = Regex::bt_runs() > r0;
            eprintln!("{pat}: native runs {ran}");
            if let (Some(want), true) = (runs, maps_linear()) {
                assert_eq!(
                    ran, want,
                    "{pat}: native runs where upstream does not re-run"
                );
            }
            // SAFETY: live code until the free below.
            let native = unsafe { crate::code::resolve(code.cast_const()) }
                .unwrap()
                .regex()
                .bt_native();
            eprintln!("{pat}: bt_native {native:?}");
            if maps_linear() {
                assert_eq!(
                    native == Some(true),
                    has_native,
                    "{pat}: native code {native:?}"
                );
            }
            // SAFETY: live code, freed once.
            unsafe { pcre2_code_free_8(code) };
        }
        assert!(differ.is_empty(), "{}", differ.join("\n"));
    }

    /// A `(*SKIP:NAME)` in a program with no mark-setting verb
    /// (BT-skipname-nomark, #2310): native code, answering as the no-JIT
    /// call at every start offset, with no options and under
    /// `PCRE2_NOTEMPTY_ATSTART`, on matching and non-matching subjects.
    /// On `aac` and `aad` the `(*SKIP:B)` is reached when `b` fails and
    /// finds no mark, so it is ignored (the attempt goes on below it).
    #[cfg(not(miri))]
    #[test]
    fn a_skip_name_with_no_mark_verb_answers_as_no_jit() {
        use cg_pcre2::options::NO_JIT;
        type Row = (&'static [u8], &'static [(&'static [u8], c_int)]);
        let rows: [Row; 2] = [
            (
                br"a+(*SKIP:B)b|a+c",
                &[(b"aab", 1), (b"aac", 1), (b"xaac", 1), (b"aad", -1)],
            ),
            (
                br"aaaaa(*SKIP:N)(*PRUNE)b|a+c",
                &[(b"aaaaaac", 1), (b"aaaaab", 1), (b"aaaaad", -1)],
            ),
        ];
        for (p, subs) in rows {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, 0);
            // SAFETY: live code until the free below.
            unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
            // The first call makes no code (`vm::bt::bt_ask`).
            let _ = run(pcre2_match_8, code, subs[0].0, 0, 0);
            let r0 = Regex::bt_runs();
            for &(s, rc) in subs {
                let shown = String::from_utf8_lossy(s);
                assert_eq!(
                    run(pcre2_match_8, code, s, 0, NO_JIT).0,
                    rc,
                    "{pat} on {shown:?}"
                );
                for mopts in [0, NOTEMPTY_ATSTART] {
                    for at in 0..=s.len() {
                        assert_eq!(
                            run(pcre2_match_8, code, s, at, mopts),
                            run(pcre2_match_8, code, s, at, mopts | NO_JIT),
                            "{pat} on {shown:?} at {at}, options {mopts:#x}"
                        );
                    }
                }
            }
            if maps_linear() {
                // SAFETY: live code until the free below.
                let native = unsafe { crate::code::resolve(code.cast_const()) }
                    .unwrap()
                    .regex()
                    .bt_native();
                assert_eq!(native, Some(true), "{pat}: native code");
                assert!(Regex::bt_runs() > r0, "{pat}: native runs");
            }
            // SAFETY: live code, freed once.
            unsafe { pcre2_code_free_8(code) };
        }
    }

    /// A `(*SKIP:NAME)` ignore count carried past a forward `(*SKIP)`
    /// into the next attempt (`verbs::skip_name`, `verbs::attempt_end`;
    /// BT-skipname, #2232): at 0 the first `(*SKIP:B)` finds no mark, so
    /// the attempt runs again ignoring it and ends with the `(*SKIP)` to
    /// 2; at 2 the count still ignores the first `(*SKIP:B)`, which native
    /// code would act on (skipping to the mark at 3). `native_attempt`
    /// declines such an attempt, so the JIT call answers as the no-JIT
    /// one: `c` at 2, not `d` at 3.
    #[cfg(not(miri))]
    #[test]
    fn a_carried_skip_name_count_keeps_the_vm() {
        use cg_pcre2::options::NO_JIT;
        let p: &[u8] = br"a(*SKIP:B)x|ab(*SKIP)(*F)|c(*MARK:B)d(*SKIP:B)y|.";
        let code = compile_with(p, 0);
        let call = |f: MatchFn, s: &[u8], opt: u32| {
            // SAFETY: live code until the free below, a fresh match data
            // block freed here and a valid subject.
            unsafe {
                let md = pcre2_match_data_create_8(4, ptr::null_mut());
                let rc = f(code, s.as_ptr(), s.len(), 0, opt, md, ptr::null_mut());
                let pairs = usize::try_from(rc).unwrap_or(0);
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                    .to_vec();
                pcre2_match_data_free_8(md);
                (rc, ov)
            }
        };
        // SAFETY: live code until the free below.
        unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
        // The first call makes no code (`vm::bt::bt_ask`).
        let _ = call(pcre2_jit_match_8, b"abcdz", 0);
        let r0 = Regex::bt_runs();
        let want = call(pcre2_match_8, b"abcdz", NO_JIT);
        assert_eq!(want, (1, vec![2, 3]), "no JIT");
        assert_eq!(call(pcre2_jit_match_8, b"abcdz", 0), want, "JIT = no JIT");
        // SAFETY: live code until the free below.
        let native = unsafe { crate::code::resolve(code.cast_const()) }
            .unwrap()
            .regex()
            .bt_native();
        if maps_linear() {
            assert_eq!(native, Some(true), "native code");
            assert!(Regex::bt_runs() > r0, "native runs");
        }
        // SAFETY: live code, freed once.
        unsafe { pcre2_code_free_8(code) };
    }

    /// A program with a lone `\X` gets native code (BT-X, #2019) in either
    /// mode, and answers as without the JIT at every start: outside UTF
    /// mode always native (a cluster is a CR LF pair or one unit), in it
    /// bailing to the VM at a wide unit it reads. A lone `\X` beside a
    /// recursion (`\X(?1)?(a)`) gets none (`vm::bt::bt_scan` refuses it,
    /// `btxg::xg_free_x`): the normal matcher runs it, with the same
    /// answers.
    #[cfg(not(miri))]
    #[test]
    fn a_lone_extended_grapheme_runs_native_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let subs: [&[u8]; 8] = [
            b"ab\r\ncd\r\re\n",
            b"\x00\x7f\xe9\xff\r",
            "e\u{301}xa b\u{200d}c".as_bytes(),
            "\u{1f1e9}\u{1f1ea}a\r\n\u{301}".as_bytes(),
            "\u{d55c}\u{ae00}ab".as_bytes(),
            b"aaaa",
            b"",
            "xaa\u{301}a".as_bytes(),
        ];
        for (p, o, native_want) in [
            (&br"\X"[..], 0, true),
            (br"\Xa", 0, true),
            (br"^\X(.)", 0, true),
            (br"(\X)\X", 0, true),
            (br"\X", UTF, true),
            (br"\Xa", UTF, true),
            (br"^\X(.)", UTF, true),
            (br"\X(?1)?(a)", 0, false),
            (br"\X(?1)?(a)", UTF, false),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, o);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let subs: Vec<&[u8]> = subs
                    .iter()
                    .copied()
                    .filter(|s| o & UTF == 0 || std::str::from_utf8(s).is_ok())
                    .collect();
                let starts = |s: &[u8]| {
                    (0..=s.len())
                        .filter(|&i| o & UTF == 0 || i == s.len() || s[i] & 0xc0 != 0x80)
                        .collect::<Vec<_>>()
                };
                let mut want = Vec::new();
                for s in &subs {
                    for start in starts(s) {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &subs {
                    for start in starts(s) {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat} ({o:#x}): JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if !native_want {
                    assert_ne!(native, Some(true), "{pat} ({o:#x}): native code");
                } else if maps_linear() {
                    assert_eq!(native, Some(true), "{pat} ({o:#x}): native code");
                    assert!(Regex::bt_runs() > r0, "{pat} ({o:#x}): native runs");
                }
                pcre2_code_free_8(code);
            }
        }
        // Under `PCRE2_MATCH_INVALID_UTF` (#2025 review): native attempts
        // on the valid fragments, the driver's fragment check and retry
        // around the malformed units, the same answers as without the JIT
        // at every start.
        let bad: [&[u8]; 5] = [
            b"ab\xff\r\n",
            b"a\r\xff",
            b"a\xcc\x81\xffa",
            b"\xffa\r\nb\xfe",
            b"xa\xc3",
        ];
        for p in [&br"\X"[..], br"\Xa", br"^\X(.)"] {
            let o = UTF | MATCH_INVALID_UTF;
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, o);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                for s in &bad {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &bad {
                    for start in 0..=s.len() {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat} (invalid UTF): JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat} (invalid UTF): native code");
                    assert!(Regex::bt_runs() > r0, "{pat} (invalid UTF): native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A program with a native search keeps the full route when it has
    /// native code (#1902): its search is faster there than per attempt.
    #[cfg(not(miri))]
    #[test]
    fn a_searchable_program_keeps_the_full_route() {
        use cg_pcre2::options::NO_JIT;
        if !maps_linear() {
            return;
        }
        let code = compile(br"(\w)\1");
        let s: &[u8] = b"ab cdd e";
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, s, 0, 0);
            }
            let native = crate::code::resolve(code.cast_const())
                .unwrap()
                .regex()
                .bt_native();
            assert_eq!(native, Some(true), "native code");
            let f0 = Regex::full_routes();
            let want = run(pcre2_match_8, code, s, 0, NO_JIT);
            assert_eq!(Regex::full_routes(), f0, "no JIT, the plain route");
            let got = run(pcre2_match_8, code, s, 0, 0);
            assert_eq!(got, want);
            assert_eq!(Regex::full_routes(), f0 + 1, "JIT, the full route");
            pcre2_code_free_8(code);
        }
    }

    /// The plain route's native attempts fall back to the VM, or leave the
    /// call to the full route, with the answers the VM gives (#1902): a
    /// UTF attempt that bails (status 3) at a wide unit, lowered match
    /// limits, NOTEMPTY_ATSTART, every start offset and `\K`.
    #[cfg(not(miri))]
    #[test]
    fn plain_route_native_attempts_fall_back_with_the_same_answers() {
        use cg_pcre2::options::{NO_JIT, NOTEMPTY, UTF};
        let rows: [(&[u8], u32, &[u8]); 6] = [
            (br"\w+(?=;)", UTF, "ab\u{e9}c;\u{e9}d;".as_bytes()),
            (br"(?>\w+)\b", UTF, "\u{e9}a b\u{e9}".as_bytes()),
            (br"a\K(?=b)", 0, b"xabab"),
            (br"(?<=a)\Kb(?=c)", 0, b"abcabc"),
            (br"(?=a?)", 0, b"aab"),
            (br"(?>a*)", 0, b"baa"),
        ];
        let (mut bails, mut runs) = (0, 0);
        for (p, copts, s) in rows {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, copts);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    let _ = run(pcre2_match_8, code, s, 0, 0);
                }
                for mopts in [0, NOTEMPTY_ATSTART, NOTEMPTY] {
                    for start in 0..=s.len() {
                        if !std::str::from_utf8(s).unwrap().is_char_boundary(start) {
                            continue;
                        }
                        let (r0, b0) = (Regex::bt_runs(), Regex::bt_bail3s());
                        assert_eq!(
                            run(pcre2_match_8, code, s, start, mopts),
                            run(pcre2_match_8, code, s, start, mopts | NO_JIT),
                            "{pat} on {s:?} from {start}, options {mopts:#x}"
                        );
                        runs += Regex::bt_runs() - r0;
                        bails += Regex::bt_bail3s() - b0;
                    }
                }
                for ml in 1..=12 {
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    pcre2_set_match_limit_8(mc, ml);
                    let want = run_in(pcre2_match_8, code, s, 0, NO_JIT, mc);
                    let got = run_in(pcre2_match_8, code, s, 0, 0, mc);
                    pcre2_match_context_free_8(mc);
                    assert_eq!(got, want, "{pat}, match limit {ml}");
                }
                pcre2_code_free_8(code);
            }
        }
        if maps_linear() {
            assert!(runs > 0, "native runs");
            assert!(bails > 0, "status-3 bails");
        }
    }

    /// A UTF program whose code has the bail class takes native attempts
    /// (`vm::bt::native_attempt`, BT2a-U's route), over ASCII and
    /// non-ASCII subjects alike, and answers as without the JIT: the code
    /// bails at the first unit at or above 0x80 it reads, and the VM takes
    /// that attempt.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_bail_program_takes_the_attempts() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let subs: [&[u8]; 4] = [
            b"say say it",
            "na\u{ef}ve na\u{ef}ve words words".as_bytes(),
            "caf\u{e9} au lait lait".as_bytes(),
            "\u{e9}\u{e9} x".as_bytes(),
        ];
        for p in [&br"\b(\w+) \1\b"[..], br"(\w+)\s+\1"] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for s in subs {
                    let _ = run(pcre2_match_8, code, s, 0, 0);
                }
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if !maps_linear() {
                    pcre2_code_free_8(code);
                    continue;
                }
                assert_eq!(native, Some(true), "{pat}: native code");
                let (r0, s0) = (Regex::bt_runs(), Regex::bt_search_runs());
                for s in subs {
                    for start in 0..s.len() {
                        if s[start] & 0xc0 == 0x80 {
                            continue;
                        }
                        let want = run(pcre2_match_8, code, s, start, NO_JIT);
                        assert_eq!(
                            run(pcre2_match_8, code, s, start, 0),
                            want,
                            "{pat} at {start}: got = JIT, wanted = no JIT"
                        );
                    }
                }
                // `bt_runs` counts the searches' runs too.
                let attempts = (Regex::bt_runs() - r0) - (Regex::bt_search_runs() - s0);
                assert!(
                    attempts >= 1,
                    "{pat}: native attempts: got = {attempts}, wanted >= 1"
                );
                pcre2_code_free_8(code);
            }
        }
    }

    /// A one-step lookaround's code (BT2a, grep's and git grep's
    /// lookbehinds) answers as without the JIT, and takes the native
    /// attempts under both `pcre2_match` and `pcre2_jit_match`, never a
    /// native search, the driver's or the lean entry's (`vm::bt::Bt::looks`).
    #[cfg(not(miri))]
    #[test]
    fn a_lookaround_s_code_takes_the_attempts() {
        use cg_pcre2::options::NO_JIT;
        let hit: &[u8] = b"10.1.2.3 method=GET path=/api/v1/items/42 status=503 bytes=120";
        let miss: &[u8] = b"10.1.2.3 method=GET path=/api/v1/items/42 status=200 bytes=120";
        let inc: &[u8] = b"#include <linux/module.h>";
        let inc_miss: &[u8] = b"#include <linux/>";
        let rows: [(&[u8], [&[u8]; 2]); 3] = [
            (br"(?<=status=)5\d\d\b", [hit, miss]),
            (br"(?<=#include <)linux/\w+\.h>", [inc, inc_miss]),
            (br"(?<=#include <)linux/[a-z_]+\.h>", [inc, inc_miss]),
        ];
        for (p, subs) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile(p);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in subs {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for s in subs {
                        let want = run(pcre2_match_8, code, s, 0, NO_JIT);
                        assert_eq!(
                            run(f, code, s, 0, 0),
                            want,
                            "{pat}, {name}: got = JIT, wanted = no JIT"
                        );
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A program with atomic groups or group lookarounds (BT-group, #1361)
    /// gets native code, its attempts run on it, and it never takes a
    /// native search or a lean call, under both entry points: `bt_covered`
    /// admits it, `make` maps it, and `has_look` keeps it off
    /// `native_search` and `native_search_ov`.
    #[cfg(not(miri))]
    #[test]
    fn a_group_s_code_takes_the_attempts() {
        use cg_pcre2::options::NO_JIT;
        let hit: &[u8] = b"To Sherlock Holmes she is always the woman of the hour, singing.";
        let miss: &[u8] = b"To Mycroft she is always the one, then.";
        let rows: [&[u8]; 4] = [
            br"(?>Sherlock|Watson) \w+",
            br"\b\w+(?= of\b)",
            br"\b(?!the\b)\w+ing\b",
            br"(?<=\bSherlock )Holmes",
        ];
        for p in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile(p);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in [hit, miss] {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for s in [hit, miss] {
                        let want = run(pcre2_match_8, code, s, 0, NO_JIT);
                        assert_eq!(
                            run(f, code, s, 0, 0),
                            want,
                            "{pat}, {name}: got = JIT, wanted = no JIT"
                        );
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A program with the unnamed backtracking verbs (BT-verbs, #1396)
    /// gets native code, which takes the driver's attempts and neither
    /// native search, and answers as without the JIT: each verb's outcome
    /// with no boundary (`(*COMMIT)` ending the search, `(*PRUNE)` and
    /// `(*THEN)` the attempt, `(*SKIP)` moving the next start) and each
    /// one cut at a group or a lookaround's boundary. Two rows' answers
    /// depend on the native `Skip`'s position as the driver takes it: one
    /// that skips to a later start and one that lands on its own start.
    #[cfg(not(miri))]
    #[test]
    fn a_verb_s_code_takes_the_attempts() {
        use cg_pcre2::options::NO_JIT;
        let hit: &[u8] = b"To Sherlock Holmes she is always the woman, singing aaab.";
        let miss: &[u8] = b"To Shylock she is always the one, then.";
        let text: &[&[u8]] = &[hit, miss];
        // `aaaaa(*SKIP)b|a+c` on "aaaaaac": the skip moves the next start
        // to 5 and the answer is 5..7; were the skip a prune (or its
        // position lost), the next start would be 1 and the answer 2..7.
        // `(*SKIP)ab|.`: the skip lands on the attempt's own start, so the
        // next start is the one after it (1..3 on "xab", none on "xb").
        let rows: [(&[u8], &[&[u8]]); 9] = [
            (br"Sh(*COMMIT)erlock \w+", text),
            (br"\w+(*SKIP)ing\b", text),
            (br"(?:Sh(*PRUNE)erlock|Watson) \w+", text),
            (br"the (?:w(*THEN)xx|wo)man", text),
            (br"a+(*COMMIT)b", text),
            (br"(?>a(*COMMIT)a)ab|\w+ing", text),
            (br"(?=Sh(*PRUNE)x)|Holmes", text),
            (
                br"aaaaa(*SKIP)b|a+c",
                &[b"aaaaaac", b"xaaaaaac ac", b"aaaaab", b"aaac"],
            ),
            (br"(*SKIP)ab|.", &[b"xab", b"xb", b"ab"]),
        ];
        let skip_answers: [(&[u8], &[u8], Outcome); 3] = [
            (br"aaaaa(*SKIP)b|a+c", b"aaaaaac", (1, vec![5, 7])),
            (br"(*SKIP)ab|.", b"xab", (1, vec![1, 3])),
            (br"(*SKIP)ab|.", b"xb", (-1, vec![])),
        ];
        for (p, subs) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile(p);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for &s in subs {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for &s in subs {
                        let want = run(pcre2_match_8, code, s, 0, NO_JIT);
                        let got = run(f, code, s, 0, 0);
                        assert_eq!(
                            got,
                            want,
                            "{pat} on {:?}, {name}: got = JIT, wanted = no JIT",
                            String::from_utf8_lossy(s)
                        );
                        for (ap, asub, answer) in &skip_answers {
                            if *ap == p && *asub == s {
                                assert_eq!(
                                    &got,
                                    answer,
                                    "{pat} on {:?}, {name}: the skip's answer",
                                    String::from_utf8_lossy(s)
                                );
                            }
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A verb program's native attempts keep the VM's limits (BT-verbs,
    /// `vm::bt::no_limit_cv`): under lowered match, depth and heap limits
    /// set in a match context, `pcre2_match` and `pcre2_jit_match` answer
    /// as with `PCRE2_NO_JIT`, a match limit, depth limit or heap limit
    /// error included, for `(*COMMIT)`, `(*PRUNE)`, `(*SKIP)`, `(*THEN)`
    /// and a `(*SKIP:NAME)` that finds its mark (BT-skipname, #2232),
    /// and for caseless backreferences (BT-ref-i, whose
    /// `no_limit_cv` comes from `vm::bt::lemma_native_answer_r`). Native
    /// code takes the attempts the credit allows: every pattern has native
    /// attempts under lowered limits that no answer reaches, and the
    /// limits do stop some calls.
    #[cfg(not(miri))]
    #[test]
    fn a_verb_s_code_keeps_the_vm_s_limits() {
        use cg_pcre2::options::CASELESS;
        let pats: [(&[u8], u32); 10] = [
            (br"a+(*COMMIT)b", 0),
            (br"a+(*PRUNE)b", 0),
            (br"a+(*SKIP)b", 0),
            // A `(*SKIP:NAME)` that finds its mark (BT-skipname, #2232):
            // on `aaac` backtracking onto it finds `(*MARK:A)`'s frame.
            (br"(*MARK:A)a+(*SKIP:A)b|a+c", 0),
            (br"a+(*THEN)c|a+b", 0),
            (br"(?:a+(*THEN)c|a+b)x", 0),
            (br"(?:a|b)+(*COMMIT)c", 0),
            (br"(?:a|b)*?(*PRUNE)ac|b", 0),
            (br"(\w+) \1", CASELESS),
            (br"(a+)\1b", CASELESS),
        ];
        let mut subjects: Vec<Vec<u8>> = Vec::new();
        for n in [3, 12, 40] {
            let a = "a".repeat(n);
            let up = "A".repeat(n);
            subjects.push(format!("{a}b").into_bytes());
            subjects.push(a.clone().into_bytes());
            subjects.push(format!("x{a}cx {a}bx").into_bytes());
            subjects.push(format!("{}c", "ab".repeat(n)).into_bytes());
            subjects.push(format!("{a} {up}").into_bytes());
            subjects.push(format!("{a}{up}b").into_bytes());
        }
        let pats = pats.map(|(p, o)| (p, o, 0));
        let (calls, limits, native, bails) = keeps_the_vm_s_limits_b(&pats, &subjects);
        // The `(*SKIP:NAME)` row's search finds its mark at every start,
        // so under the limits that leave room no native run of it bails.
        let skip = pats
            .iter()
            .position(|(p, _, _)| p.windows(7).any(|w| w == b"(*SKIP:"))
            .unwrap();
        if maps_linear() {
            assert_eq!(bails[skip], 0, "the (*SKIP:NAME) row: a found search bails");
        }
        let limited: usize = limits.iter().sum();
        let limited_i: usize = pats
            .iter()
            .zip(&limits)
            .filter(|((_, o, _), _)| *o == CASELESS)
            .map(|(_, n)| n)
            .sum();
        eprintln!(
            "verb and caseless limits: {calls} calls, {limited} limit errors ({limited_i} caseless), {native} native attempts"
        );
        assert!(limited > 100, "limit errors: got = {limited}, wanted > 100");
        assert!(
            limited_i > 20,
            "caseless limit errors: got = {limited_i}, wanted > 20"
        );
    }

    /// An assertion condition's native attempts keep the VM's limits
    /// (BT-look-cond, `vm::bt::no_limit_cv` on `native_attempt`'s
    /// `vm_run_cv` arm), as a verb program's do: under the same lowered
    /// limits `pcre2_match` and `pcre2_jit_match` answer as with
    /// `PCRE2_NO_JIT`, for a condition whose body backtracks, a condition
    /// in a repeated capture, and `\K` in a condition's body, where the
    /// `LookEnd` puts back a match start that changed (`assert::put_back`
    /// trails it in the VM; the code does not charge it). Each pattern
    /// gets native code, which takes attempts under the limits, and the
    /// limits stop some calls of each.
    #[cfg(not(miri))]
    #[test]
    fn an_assertion_condition_s_code_keeps_the_vm_s_limits() {
        use cg_pcre2::options::EXTRA_ALLOW_LOOKAROUND_BSK as BSK;
        let pats: [(&[u8], u32, u32); 4] = [
            (br"(?(?=a+b)a|c)", 0, 0),
            (br"^((?(?=a)a|b))+$", 0, 0),
            (br"(?(?=a+\Kb)a+b|c)", 0, BSK),
            (br"x(?(?=a\Kb)ab|c)", 0, BSK),
        ];
        let mut subjects: Vec<Vec<u8>> = Vec::new();
        for n in [3, 12, 40] {
            let a = "a".repeat(n);
            subjects.push(format!("{a}b").into_bytes());
            subjects.push(format!("{a}c").into_bytes());
            subjects.push(format!("{}c", "ab".repeat(n)).into_bytes());
            subjects.push(format!("{}x", "xab".repeat(n)).into_bytes());
        }
        let (calls, limits, native) = keeps_the_vm_s_limits(&pats, &subjects);
        eprintln!(
            "assertion condition limits: {calls} calls, {limits:?} limit errors, {native} native attempts"
        );
        for ((p, _, _), n) in pats.iter().zip(&limits) {
            assert!(
                *n > 0,
                "{}: limit errors: got = {n}, wanted > 0",
                String::from_utf8_lossy(p)
            );
        }
    }

    /// Runs each of `pats` (the pattern, its compile options and extra
    /// options) through `pcre2_match` and `pcre2_jit_match` from every
    /// start of each of `subjects`, under lowered match, depth and heap
    /// limits set in a match context, and asserts each answer is
    /// `PCRE2_NO_JIT`'s, a limit error included. Where the host maps
    /// native code, each pattern must have it, and the limits that leave
    /// room must let native attempts run. Returns the calls, each
    /// pattern's limit errors and the native attempts.
    fn keeps_the_vm_s_limits(
        pats: &[(&[u8], u32, u32)],
        subjects: &[Vec<u8>],
    ) -> (usize, Vec<usize>, u32) {
        let (calls, limited, native, _) = keeps_the_vm_s_limits_b(pats, subjects);
        (calls, limited, native)
    }

    /// [`keeps_the_vm_s_limits`], also returning each pattern's bailed
    /// native runs (`Regex::bt_bails`) under the limits that leave room
    /// (those under which native attempts must run).
    fn keeps_the_vm_s_limits_b(
        pats: &[(&[u8], u32, u32)],
        subjects: &[Vec<u8>],
    ) -> (usize, Vec<usize>, u32, Vec<u32>) {
        use crate::context::{pcre2_set_depth_limit_8, pcre2_set_heap_limit_8};
        use cg_pcre2::options::NO_JIT;
        // (match limit, depth limit, heap limit in KiB, whether native
        // attempts must run): `u32::MAX` leaves a limit at its default.
        let limits: [(u32, u32, u32, bool); 12] = [
            (1, u32::MAX, u32::MAX, false),
            (3, u32::MAX, u32::MAX, false),
            (10, u32::MAX, u32::MAX, false),
            (40, u32::MAX, u32::MAX, false),
            (100, u32::MAX, u32::MAX, false),
            (u32::MAX, 1, u32::MAX, false),
            (u32::MAX, 4, u32::MAX, false),
            (u32::MAX, 20, u32::MAX, false),
            (u32::MAX, u32::MAX, 0, false),
            (u32::MAX, u32::MAX, 1, false),
            (5_000, 5_000, u32::MAX, true),
            (100_000, 1_000, 1_000, true),
        ];
        let (mut calls, mut native) = (0, 0);
        let mut limited = vec![0; pats.len()];
        let mut bailed = vec![0u32; pats.len()];
        for (i, &(p, o, x)) in pats.iter().enumerate() {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_extra(p, o, x);
                // SAFETY: live objects until freed below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in subjects {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native_code = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let mapped = maps_linear();
                    if mapped {
                        assert_eq!(native_code, Some(true), "{pat}: native code");
                    }
                    for (ml, dl, hl, must) in limits {
                        let mc = pcre2_match_context_create_8(ptr::null_mut());
                        if ml != u32::MAX {
                            pcre2_set_match_limit_8(mc, ml);
                        }
                        if dl != u32::MAX {
                            pcre2_set_depth_limit_8(mc, dl);
                        }
                        if hl != u32::MAX {
                            pcre2_set_heap_limit_8(mc, hl);
                        }
                        let (r0, b0) = (Regex::bt_runs(), Regex::bt_bails());
                        for s in subjects {
                            for at in 0..=s.len() {
                                let want = run_in(pcre2_match_8, code, s, at, NO_JIT, mc);
                                let got = run_in(f, code, s, at, 0, mc);
                                assert_eq!(
                                    got,
                                    want,
                                    "{pat} on {:?} at {at}, {name}, limits {ml} {dl} {hl}: got = JIT, wanted = no JIT",
                                    String::from_utf8_lossy(s)
                                );
                                calls += 1;
                                let lim = want.0 == codes::ERROR_MATCHLIMIT
                                    || want.0 == codes::ERROR_DEPTHLIMIT
                                    || want.0 == codes::ERROR_HEAPLIMIT;
                                limited[i] += usize::from(lim);
                            }
                        }
                        let runs = Regex::bt_runs() - r0;
                        native += runs;
                        if must {
                            bailed[i] += Regex::bt_bails() - b0;
                        }
                        if mapped && must {
                            assert!(
                                runs >= 1,
                                "{pat}, {name}, limits {ml} {dl} {hl}: native attempts: got = {runs}, wanted >= 1"
                            );
                        }
                        pcre2_match_context_free_8(mc);
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
        (calls, limited, native, bailed)
    }

    /// A caseless backreference outside UTF and UCP mode (BT-ref-i) gets
    /// native code, which takes the driver's attempts (no native search,
    /// no lean entry), the native code ran, and answers as without the
    /// JIT: its units compared through the fold table past the class map.
    #[cfg(not(miri))]
    #[test]
    fn a_caseless_reference_s_code_takes_the_attempts() {
        use cg_pcre2::options::{CASELESS, NO_JIT};
        let hit: &[u8] = b"To Sherlock SHERLOCK Holmes she is always hOLMES, singing aaAAb shSH.";
        let miss: &[u8] = b"To Shylock she is always the one, then.";
        let rows: [(&[u8], u32); 5] = [
            (br"(\w+) \1", CASELESS),
            (br"(a+)\1b", CASELESS),
            (br"(sh)(?i)\1", 0),
            (br"(holmes)\W+she is always \1", CASELESS),
            (br"(\w)(\w)\2\1", CASELESS),
        ];
        for (p, o) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, o);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in [hit, miss] {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for s in [hit, miss] {
                        let want = run(pcre2_match_8, code, s, 0, NO_JIT);
                        assert_eq!(
                            run(f, code, s, 0, 0),
                            want,
                            "{pat}, {name}: got = JIT, wanted = no JIT"
                        );
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A conditional group on the capture state outside UTF mode
    /// (BT-cond) gets native code, which takes the driver's attempts (no
    /// native search, no lean entry), the native code ran, and answers as
    /// without the JIT, from every start.
    #[cfg(not(miri))]
    #[test]
    fn a_condition_s_code_takes_the_attempts() {
        use cg_pcre2::options::{EXTENDED, NO_JIT};
        let hit: &[u8] = b"Said \"Holmes\" to (Watson) of the moor, a dog was there (and bA aA).";
        let miss: &[u8] = b"no quotes, no parentheses here";
        let rows: [(&[u8], u32); 6] = [
            (br"(?:(a)|b)(?(1)A|B)", 0),
            (br"( \( )? [^()]+ (?(1) \) |)", EXTENDED),
            (br#"\b(")?\w+(?(1)"|\b)"#, 0),
            (br"(?:(?<t>the )|a )?(\w+)(?(<t>) of| was)", 0),
            (br"(?J)(?:(?<n>\()|(?<n>\[))?\w+(?(<n>)[)\]])", 0),
            (br"(W)?(?(-1)atson|olmes)", 0),
        ];
        for (p, o) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, o);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in [hit, miss] {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for s in [hit, miss] {
                        for at in 0..=s.len() {
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A case-sensitive duplicate-name reference (BT-reflist) gets native
    /// code, the native code ran, and answers as without the JIT from
    /// every start, the whole ovector (twelve pairs) included: a list whose
    /// first group is set, one whose first group is unset and a later one
    /// set, one with every group unset (failing, or matching empty under
    /// `PCRE2_MATCH_UNSET_BACKREF`), two groups both set (the first in
    /// list order wins), a repeat whose iterations set different groups,
    /// and a group set inside a lookbehind. A caseless list outside UTF
    /// and UCP mode gets native code too (BT-reflist-i). A list of 9
    /// groups (past `cond_max`) and a caseless list in UTF mode get no
    /// native code, take no native run, and answer as without the JIT too.
    #[cfg(not(miri))]
    #[test]
    fn a_duplicate_name_reference_s_code_answers_as_no_jit() {
        use cg_pcre2::options::{MATCH_UNSET_BACKREF, NO_JIT};
        // Every pair of a twelve-pair block, unset ones too.
        fn whole(
            f: MatchFn,
            code: *mut Code,
            s: &[u8],
            at: usize,
            options: u32,
        ) -> (i32, Vec<usize>) {
            // SAFETY: live code, a fresh match data block of twelve pairs
            // (each `PCRE2_UNSET` until a match sets it), a valid subject.
            unsafe {
                let md = pcre2_match_data_create_8(12, ptr::null_mut());
                let rc = f(code, s.as_ptr(), s.len(), at, options, md, ptr::null_mut());
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 24).to_vec();
                pcre2_match_data_free_8(md);
                (rc, ov)
            }
        }
        let hit: &[u8] = b"aa bb x-x ab=ab 12=12 xy x=q axa bxb cxc";
        let miss: &[u8] = b"ab ba xa bxa";
        let nine = [
            &b"(?J)(?:"[..],
            &br"(?<n>a)|(?<n>b)|(?<n>c)|(?<n>d)|(?<n>e)|(?<n>f)|(?<n>g)|(?<n>h)|(?<n>i)"[..],
            &br")\k<n>"[..],
        ]
        .concat();
        // (pattern, options, subjects, native code expected).
        #[allow(clippy::type_complexity)]
        let rows: [(&[u8], u32, &[&[u8]], bool); 12] = [
            (br"(?J)(?:(?<n>a)|(?<n>b))\k<n>", 0, &[hit, miss], true),
            (br"(?J)(?:(?<n>\w+)|(?<n>\d+))=\k<n>", 0, &[hit, miss], true),
            (
                br"(?J)(?:(?<n>a)|(?<n>b)|(?<n>c))?x\k<n>",
                0,
                &[hit, miss],
                true,
            ),
            (
                br"(?J)(?:(?<n>a)|(?<n>b))?x\k<n>y",
                MATCH_UNSET_BACKREF,
                &[hit, miss],
                true,
            ),
            (
                br"(?J)(?:(?<n>a)|(?<n>b))?(=)?x\k<n>",
                MATCH_UNSET_BACKREF,
                &[hit, miss],
                true,
            ),
            (br"(?J)(?<n>a)(?<n>b)\k<n>", 0, &[b"aba", b"abb"], true),
            (
                br"(?J)(?:(?<n>a)|(?<n>b))+\k<n>",
                0,
                &[b"aba", b"abb", b"bab"],
                true,
            ),
            (
                br"(?J)(?:(?<=(?<n>a))|(?<n>b))\k<n>",
                0,
                &[b"aa", b"bb", b"ab"],
                true,
            ),
            (&nine, 0, &[b"aa ii", b"ia hh"], false),
            // A caseless list outside UTF and UCP mode (BT-reflist-i),
            // groups that differ only in case among them; in UTF mode it
            // gets no code.
            (
                br"(?Ji)(?:(?<n>a)|(?<n>b))\k<n>",
                0,
                &[b"aA Bb", b"ab"],
                true,
            ),
            (
                br"(?J)(?:(?<n>a)|(?<n>A))(?i)\k<n>",
                0,
                &[b"aA Aa aa", b"ab Ab"],
                true,
            ),
            (
                br"(?Ji)(?:(?<n>a)|(?<n>b))\k<n>",
                cg_pcre2::options::UTF,
                &[b"aA Bb", b"ab"],
                false,
            ),
        ];
        let (mut calls, mut hits) = (0, 0);
        for (p, o, subjects, made) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, o);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for &s in subjects {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let r0 = Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
                    for &s in subjects {
                        for at in 0..=s.len() {
                            let want = whole(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                whole(f, code, s, at, 0),
                                want,
                                "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                            );
                            calls += 1;
                            hits += usize::from(want.0 > 0);
                        }
                    }
                    let runs =
                        Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0 - r0;
                    pcre2_code_free_8(code);
                    if !maps_linear() {
                        continue;
                    }
                    if made {
                        assert_eq!(native, Some(true), "{pat}: native code");
                        assert!(
                            runs >= 1,
                            "{pat}, {name}: native runs: got = {runs}, wanted >= 1"
                        );
                    } else {
                        assert_eq!(native, Some(false), "{pat}: native code");
                        assert_eq!(runs, 0, "{pat}, {name}: native runs");
                    }
                }
            }
        }
        let starts = |ss: &[&[u8]]| ss.iter().map(|s| s.len() + 1).sum::<usize>();
        let all = rows.iter().map(|r| starts(r.2)).sum::<usize>();
        assert_eq!(calls, 2 * all);
        eprintln!("{calls} calls, {hits} matched");
    }

    /// An assertion condition outside UTF mode (BT-look-cond), ahead or
    /// behind, of either sign, gets native code, which takes the driver's
    /// attempts (no native search, no lean entry), the native code ran,
    /// and answers as without the JIT, from every start.
    #[cfg(not(miri))]
    #[test]
    fn an_assertion_condition_s_code_takes_the_attempts() {
        let hit: &[u8] = b"Said Sherlock Holmes to the end of the running dog, then Watson.";
        let miss: &[u8] = b"no capitals, no condition here";
        let rows: [&[u8]; 5] = [
            br"\b(?(?=the\b)the \w+|\w+ing)\b",
            br"\b(?(?!Sherlock\b)[A-Z]\w+|Sherlock \w+)",
            br"\b(?(?<=the )\w+ of|[A-Z]\w+)\b",
            br"(?(?<!the )end|dog)",
            br"^(?(?=Said)\w+ (\w+)|no)",
        ];
        for p in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, 0);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in [hit, miss] {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for s in [hit, miss] {
                        for at in 0..=s.len() {
                            let want = run(pcre2_match_8, code, s, at, cg_pcre2::options::NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// An unnamed `(*ACCEPT)` outside UTF mode (BT-accept), at the top
    /// level, in lookarounds of both signs and in an assertion condition,
    /// gets native code, which takes the driver's attempts (no native
    /// search, no lean entry), the native code ran, and answers as without
    /// the JIT from every start, with no match flag and under
    /// `PCRE2_NOTEMPTY`, `PCRE2_NOTEMPTY_ATSTART` and `PCRE2_ENDANCHORED`.
    #[cfg(not(miri))]
    #[test]
    fn an_accept_s_code_takes_the_attempts() {
        use cg_pcre2::options::{ENDANCHORED, NO_JIT, NOTEMPTY, NOTEMPTY_ATSTART};
        let hit: &[u8] = b"aabde abcde xabc5 acd az abq";
        let miss: &[u8] = b"nothing to see";
        let rows: [&[u8]; 10] = [
            br"(a(a|b(*ACCEPT)|c)d)(e)",
            br"(?:a(*ACCEPT)|..)c",
            br"(.(*ACCEPT))*?5",
            br"(?=a(*ACCEPT)b)a\w",
            br"(?!a(*ACCEPT)b)[a-z]{2}",
            br"(?<=a(*ACCEPT)b)c",
            br"(?(?=(a(*ACCEPT)z))az|ab)",
            // Beside verbs (BT-accept-b, #1588).
            br"a(*SKIP)c|b(*ACCEPT)|",
            br"(?=a(*COMMIT)b(*ACCEPT)c)a|z",
            br"(a(*THEN)b(*ACCEPT)|ac)d",
        ];
        for p in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, 0);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in [hit, miss] {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for o in [0, NOTEMPTY, NOTEMPTY_ATSTART, ENDANCHORED] {
                        // `pcre2_jit_match` drops `PCRE2_ENDANCHORED`, as
                        // upstream's (`PUBLIC_JIT_MATCH_OPTIONS`).
                        let wo = if name == "pcre2_jit_match" {
                            o & !ENDANCHORED
                        } else {
                            o
                        };
                        for s in [hit, miss] {
                            for at in 0..=s.len() {
                                let want = run(pcre2_match_8, code, s, at, NO_JIT | wo);
                                assert_eq!(
                                    run(f, code, s, at, o),
                                    want,
                                    "{pat}, {name} at {at} under {o:#x}: got = JIT, wanted = no JIT"
                                );
                            }
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// An `(*ACCEPT)`'s native attempts keep the VM's limits (BT-accept),
    /// as an assertion condition's do: under the same lowered limits
    /// `pcre2_match` and `pcre2_jit_match` answer as with `PCRE2_NO_JIT`,
    /// for an `(*ACCEPT)` in a repeat, in a lookahead whose body
    /// backtracks, and with `\K` in a lookahead's body, where the
    /// `(*ACCEPT)` puts back the match start. Each pattern gets native
    /// code, and the limits stop some calls of each.
    #[cfg(not(miri))]
    #[test]
    fn an_accept_s_code_keeps_the_vm_s_limits() {
        use cg_pcre2::options::EXTRA_ALLOW_LOOKAROUND_BSK as BSK;
        let pats: [(&[u8], u32, u32); 3] = [
            (br"(?:a|b)*?(a(*ACCEPT)|c)b", 0, 0),
            (br"(?=a+(*ACCEPT)c)a+b", 0, 0),
            (br"x(?=a+\K(*ACCEPT))a+b", 0, BSK),
        ];
        let mut subjects: Vec<Vec<u8>> = Vec::new();
        for n in [3, 12, 40] {
            let a = "a".repeat(n);
            subjects.push(format!("{a}b").into_bytes());
            subjects.push(format!("{a}c").into_bytes());
            subjects.push(format!("{}c", "ab".repeat(n)).into_bytes());
            subjects.push(format!("x{a}b").into_bytes());
        }
        let (calls, limits, native) = keeps_the_vm_s_limits(&pats, &subjects);
        eprintln!(
            "(*ACCEPT) limits: {calls} calls, {limits:?} limit errors, {native} native attempts"
        );
        for ((p, _, _), n) in pats.iter().zip(&limits) {
            assert!(
                *n > 0,
                "{}: limit errors: got = {n}, wanted > 0",
                String::from_utf8_lossy(p)
            );
        }
    }

    /// One call's return code and its whole ovector, `pairs` pairs
    /// (unset ones included).
    fn run_all(
        f: MatchFn,
        code: *mut Code,
        subject: &[u8],
        start: usize,
        options: u32,
        pairs: u32,
    ) -> Outcome {
        // SAFETY: live code, a fresh match data block of `pairs` pairs, a
        // valid subject.
        unsafe {
            let md = pcre2_match_data_create_8(pairs, ptr::null_mut());
            let rc = f(
                code,
                subject.as_ptr(),
                subject.len(),
                start,
                options,
                md,
                ptr::null_mut(),
            );
            let ov =
                core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs as usize);
            let out = (rc, ov.to_vec());
            pcre2_match_data_free_8(md);
            out
        }
    }

    /// Programs with more than 16 variables (BT-vars, #1737) get native
    /// code up to `btenc::MAX_VARS` (495) and none past it, and answer as
    /// without the JIT, every group's pair included. A capturing group
    /// takes two slots and a register here, so with group 0's slots and the
    /// match start `n` groups are `3 n + 3` variables: 164 groups are 495
    /// (a 499-word frame) and 165 are 498, which `btvalidate::layout_base`
    /// refuses. The groups' own bound (`btenc::MAX_CAPS`, 246) is reached
    /// only by groups without a register. A program whose code pushes
    /// frames gets code up to `vm::bt::PUSH_VARS` (48) variables only
    /// (`vm::bt::many_pushed_vars_x`): 15 groups with a choice point are
    /// 48, 16 are 51.
    #[cfg(not(miri))]
    #[test]
    fn many_variables_take_the_attempts() {
        use cg_pcre2::options::NO_JIT;
        // `n - 1` groups of `x`, then group `n` (a choice point when
        // `choice`), then a reference to group 1 (which keeps the program
        // on the VM).
        let wide = |n: usize, choice: bool| -> (Vec<u8>, Vec<u8>, Vec<u8>) {
            let mut p = b"(x)".repeat(n - 1);
            p.extend_from_slice(if choice { br"(a|b)c\1" } else { br"(b)c\1" });
            let mut hit = b"zz".to_vec();
            hit.extend(b"x".repeat(n - 1));
            hit.extend_from_slice(b"bcx zz");
            let mut miss = b"x".repeat(n - 1);
            miss.extend_from_slice(b"bcy");
            (p, hit, miss)
        };
        let nine = (
            br"^(A)(B)(C)(D)(E)(F)(G)(H)(I)\8\9$".to_vec(),
            b"ABCDEFGHIHI".to_vec(),
            b"ABCDEFGHIIH".to_vec(),
        );
        let (p164, h164, m164) = wide(164, false);
        let (p165, h165, m165) = wide(165, false);
        let (p15, h15, m15) = wide(15, true);
        let (p16, h16, m16) = wide(16, true);
        let rows = [
            (nine.0, nine.1, nine.2, 9u32, true),
            (p164, h164, m164, 164, true),
            (p165, h165, m165, 165, false),
            (p15, h15, m15, 15, true),
            (p16, h16, m16, 16, false),
        ];
        for (p, hit, miss, groups, made) in rows {
            let pat = format!("{} groups", groups);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(&p, 0);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    let r0 = Regex::bt_runs() + Regex::bt_search_runs();
                    let mut hits = 0;
                    for s in [&hit, &miss] {
                        for at in 0..=s.len() {
                            let want = run_all(pcre2_match_8, code, s, at, NO_JIT, groups + 1);
                            let got = run_all(f, code, s, at, 0, groups + 1);
                            assert_eq!(
                                got, want,
                                "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                            );
                            hits += usize::from(want.0 > 0);
                        }
                    }
                    assert!(hits >= 1, "{pat}: no match");
                    let runs = Regex::bt_runs() + Regex::bt_search_runs() - r0;
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    pcre2_code_free_8(code);
                    if !maps_linear() {
                        continue;
                    }
                    if made {
                        assert_eq!(native, Some(true), "{pat}: native code");
                        assert!(
                            runs >= 1,
                            "{pat}, {name}: native runs: got = {runs}, wanted >= 1"
                        );
                    } else {
                        assert_eq!(native, Some(false), "{pat}: native code");
                        assert_eq!(runs, 0, "{pat}, {name}: native runs");
                    }
                }
            }
        }
    }

    /// A program with more than 16 variables whose calls fill the frame
    /// region at its largest (`vm::bt::FRAMES_MOST_VARS`, 3 MiB) bails
    /// there with status 2 and the VM runs the call again; after a window
    /// of 64 native runs of which more than one in eight did, its code is
    /// off (`vm::bt::note_deep`) and later calls take no native run. Every
    /// answer, the whole ovector, is `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn a_deep_call_with_many_variables_leaves_the_code() {
        use cg_pcre2::options::NO_JIT;
        // 15 groups and a choice point: 48 variables, 52-word frames.
        let mut p = b"(x)".repeat(14);
        p.extend_from_slice(br"((?:a|b)*)c\15");
        let x = b"x".repeat(14);
        let shallow = [x.clone(), b"abcab zz".to_vec()].concat();
        let deep = [
            x.clone(),
            b"ab".repeat(4000),
            b"c".to_vec(),
            b"ab".repeat(4000),
        ]
        .concat();
        let code = compile_with(&p, 0);
        // SAFETY: live code and match data until the frees below; valid
        // subjects.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            // One match data block for every call, as a caller's loop
            // keeps one: its frame region grows across the calls.
            let md = pcre2_match_data_create_8(16, ptr::null_mut());
            let check = |s: &[u8]| {
                let want = run_all(pcre2_match_8, code, s, 0, NO_JIT, 16);
                let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 32).to_vec();
                assert_eq!((rc, ov), want, "{} units", s.len());
                assert!(want.0 > 0, "{} units: no match", s.len());
            };
            // Two calls: the first makes nothing, the second the code.
            check(&shallow);
            check(&shallow);
            if maps_linear() {
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                assert_eq!(native, Some(true), "native code");
                let r0 = Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
                check(&shallow);
                let r1 = Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
                assert!(r1 > r0, "a shallow call takes the code");
            }
            for _ in 0..64 {
                check(&deep);
            }
            let r0 = Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
            check(&shallow);
            let r1 = Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
            if maps_linear() {
                assert_eq!(r1, r0, "after the deep calls, no native run");
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
    }

    /// A match data block keeps its frame regions when its pattern
    /// changes: a program of small frames (20 words or fewer) grows its
    /// region to 16 MiB (`vm::bt::FRAMES_MOST`), and a program with more
    /// than 16 variables then called with the same block runs in its own
    /// region (`vm::bt::wide_in`), at most 3 MiB, so a call that fits
    /// 16 MiB (and 4) but not 3 bails there, and after 64 of them its
    /// code is off (`vm::bt::note_deep`). Every answer, the whole ovector, is
    /// `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn a_region_left_by_another_pattern_is_capped() {
        use cg_pcre2::options::NO_JIT;
        // Six variables, 10-word frames.
        let small = compile_with(br"(x)((?:a|b)*)c\2", 0);
        let small_deep = [
            b"x".to_vec(),
            b"ab".repeat(10000),
            b"c".to_vec(),
            b"ab".repeat(10000),
        ]
        .concat();
        // 15 groups: 48 variables, 52-word frames.
        let mut p = b"(x)".repeat(14);
        p.extend_from_slice(br"((?:a|b)*)c\15");
        let wide = compile_with(&p, 0);
        let x = b"x".repeat(14);
        let shallow = [x.clone(), b"abcab zz".to_vec()].concat();
        // About 9300 frames of 52 words: within 16 MiB (40329) and 4
        // (10082), past 3 (7561).
        let deep = [
            x.clone(),
            b"ab".repeat(3100),
            b"c".to_vec(),
            b"ab".repeat(3100),
        ]
        .concat();
        // SAFETY: live code and match data until the frees below; valid
        // subjects.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(small, JIT_COMPLETE), 0);
            assert_eq!(pcre2_jit_compile_8(wide, JIT_COMPLETE), 0);
            let md = pcre2_match_data_create_8(16, ptr::null_mut());
            let check = |code: *mut Code, s: &[u8]| {
                let want = run_all(pcre2_match_8, code, s, 0, NO_JIT, 16);
                let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                let pairs = usize::try_from(rc).unwrap_or(0).max(1);
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                    .to_vec();
                let want_ov = want.1[..2 * pairs].to_vec();
                assert_eq!((rc, ov), (want.0, want_ov), "{} units", s.len());
                assert!(want.0 > 0, "{} units: no match", s.len());
            };
            // The small program grows the region to 16 MiB.
            for _ in 0..6 {
                check(small, &small_deep);
            }
            // The wide program's code is made, and a shallow call runs it.
            check(wide, &shallow);
            check(wide, &shallow);
            let runs = || Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
            if maps_linear() {
                let r0 = runs();
                check(wide, &shallow);
                assert!(runs() > r0, "a shallow call takes the code");
            }
            for _ in 0..64 {
                check(wide, &deep);
            }
            let r0 = runs();
            check(wide, &shallow);
            if maps_linear() {
                assert_eq!(
                    runs(),
                    r0,
                    "after the deep calls in the inherited region, no native run"
                );
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(small);
            pcre2_code_free_8(wide);
        }
    }

    /// Calls of a program of small frames and of one with more than 16
    /// variables alternate on one match data block, and each keeps its
    /// own frame region (`vm::bt::wide_in`): the small program's
    /// deep call (22000 units, whose 10-word frames fit 16 MiB but not 3:
    /// a region cut to 3 MiB makes it bail and take one more native run)
    /// takes as many native runs after a call of the other as after one of
    /// its own, so it does not bail on a region the other cut and rerun on
    /// the VM. Every answer, the whole ovector, is `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn alternating_programs_keep_their_regions() {
        use cg_pcre2::options::NO_JIT;
        // Six variables, 10-word frames.
        let small = compile_with(br"(x)((?:a|b)*)c\2", 0);
        let deep = [
            b"x".to_vec(),
            b"ab".repeat(11000),
            b"c".to_vec(),
            b"ab".repeat(11000),
        ]
        .concat();
        // 15 groups: 48 variables, 52-word frames.
        let mut p = b"(x)".repeat(14);
        p.extend_from_slice(br"((?:a|b)*)c\15");
        let wide = compile_with(&p, 0);
        let shallow = [b"x".repeat(14), b"abcab zz".to_vec()].concat();
        // SAFETY: live code and match data until the frees below; valid
        // subjects.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(small, JIT_COMPLETE), 0);
            assert_eq!(pcre2_jit_compile_8(wide, JIT_COMPLETE), 0);
            let md = pcre2_match_data_create_8(16, ptr::null_mut());
            let check = |code: *mut Code, s: &[u8]| {
                let want = run_all(pcre2_match_8, code, s, 0, NO_JIT, 16);
                let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                let pairs = usize::try_from(rc).unwrap_or(0).max(1);
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                    .to_vec();
                let want_ov = want.1[..2 * pairs].to_vec();
                assert_eq!((rc, ov), (want.0, want_ov), "{} units", s.len());
                assert!(want.0 > 0, "{} units: no match", s.len());
            };
            let runs = || Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
            // Both programs' code made; the small one's calls grow its
            // region to 16 MiB.
            check(wide, &shallow);
            check(wide, &shallow);
            for _ in 0..6 {
                check(small, &deep);
            }
            let r0 = runs();
            check(small, &deep);
            let own = runs() - r0;
            for _ in 0..4 {
                let r1 = runs();
                check(wide, &shallow);
                let r2 = runs();
                check(small, &deep);
                let r3 = runs();
                if maps_linear() {
                    assert!(own >= 1, "the small program's deep call runs native code");
                    assert!(r2 > r1, "the wide program's shallow call runs native code");
                    assert_eq!(
                        r3 - r2,
                        own,
                        "the small program's deep call after the wide one's"
                    );
                }
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(small);
            pcre2_code_free_8(wide);
        }
    }

    /// A program of 16 variables (20-word frames, native on main) is not a
    /// wide one (`vm::bt::note_deep` and `wide_in` take frames of more than
    /// 20 words): 64 calls deeper than its region at its largest (16 MiB,
    /// `vm::bt::FRAMES_MOST`, #2262) bail and rerun on the VM, and a
    /// shallow call after them still takes a native run. Every answer, the
    /// whole ovector, is `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn sixteen_variables_keep_the_code_after_deep_calls() {
        use cg_pcre2::options::NO_JIT;
        // 4 groups (two slots and a register each), the match's slots and
        // start, and the nullable loop's register: 16 variables.
        let p = br"(x)(x)(x)((?:a|b|)*)c\4";
        let shallow = b"xxxabcab zz".to_vec();
        // About 120000 frames of 20 words: past 16 MiB (104857).
        let deep = [
            b"xxx".to_vec(),
            b"ab".repeat(60000),
            b"c".to_vec(),
            b"ab".repeat(60000),
        ]
        .concat();
        let code = compile_with(p, 0);
        // SAFETY: live code and match data until the frees below; valid
        // subjects.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            let md = pcre2_match_data_create_8(16, ptr::null_mut());
            let check = |s: &[u8]| {
                let want = run_all(pcre2_match_8, code, s, 0, NO_JIT, 16);
                let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 32).to_vec();
                assert_eq!((rc, ov), want, "{} units", s.len());
                assert!(want.0 > 0, "{} units: no match", s.len());
            };
            let runs = || Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
            check(&shallow);
            check(&shallow);
            if maps_linear() {
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                assert_eq!(native, Some(true), "native code");
            }
            for _ in 0..63 {
                check(&deep);
            }
            // The subject is past the region at its largest: its call
            // still bails.
            let b0 = Regex::bt_bails();
            check(&deep);
            if maps_linear() {
                assert!(Regex::bt_bails() > b0, "a deep call past 16 MiB bails");
            }
            let r0 = runs();
            check(&shallow);
            if maps_linear() {
                assert!(
                    runs() > r0,
                    "after the deep calls, a shallow call takes the code"
                );
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
    }

    /// A deep stack of small frames (#2262): `(?:(a)|b)*(?1)` over 64K
    /// `a` pushes two 10-word frames a unit, 10 MiB, past the frame
    /// region's old cap (4 MiB) and within its new one (16 MiB,
    /// `vm::bt::FRAMES_MOST`). With one match data block, the region
    /// grows 16x per generic bail (64 KiB, 1 MiB, 16 MiB), so the third
    /// deep call after the code is made answers natively, with no bail;
    /// with 4x growth or a 4 MiB cap it would still bail. Every answer,
    /// the whole ovector, is `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn a_deep_stack_of_small_frames_answers_natively() {
        use cg_pcre2::options::NO_JIT;
        let code = compile_with(br"(?:(a)|b)*(?1)", 0);
        let shallow = b"aab".to_vec();
        let deep = b"a".repeat(65536);
        // SAFETY: live code and match data until the frees below; valid
        // subjects.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            let check = |s: &[u8], want: &Outcome| {
                let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 8).to_vec();
                assert_eq!(&(rc, ov), want, "{} units", s.len());
                assert!(want.0 > 0, "{} units: no match", s.len());
            };
            let runs = || Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
            let want_shallow = run_all(pcre2_match_8, code, &shallow, 0, NO_JIT, 4);
            let want_deep = run_all(pcre2_match_8, code, &deep, 0, NO_JIT, 4);
            // Two calls: the first makes nothing, the second the code.
            check(&shallow, &want_shallow);
            check(&shallow, &want_shallow);
            if maps_linear() {
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                assert_eq!(native, Some(true), "native code");
            }
            for i in 0..4 {
                let (r0, b0) = (runs(), Regex::bt_bails());
                check(&deep, &want_deep);
                let (ran, bailed) = (runs() - r0, Regex::bt_bails() - b0);
                if maps_linear() {
                    assert!(ran >= 1, "deep call {i}: native runs");
                    if i < 2 {
                        // 64 KiB, then 1 MiB: the region fills.
                        assert!(bailed >= 1, "deep call {i}: no bail");
                    } else {
                        assert_eq!(bailed, 0, "deep call {i}: bails");
                    }
                }
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
    }

    /// The 16 MiB region (#2262) spends no heap a caller capped: with the
    /// region already at its largest on the match data block (deep calls
    /// answered natively), `(?:(a)|b)*(?1)` over 64K `a` under a heap
    /// limit too small for the VM answers `PCRE2_ERROR_HEAPLIMIT` through
    /// `pcre2_match` and `pcre2_jit_match`, as `PCRE2_NO_JIT` does, and
    /// under a limit with room answers the match as `PCRE2_NO_JIT` does.
    /// The whole ovector is compared.
    #[cfg(not(miri))]
    #[test]
    fn a_deep_stack_of_small_frames_keeps_the_heap_limit() {
        use crate::context::pcre2_set_heap_limit_8;
        use cg_pcre2::options::NO_JIT;
        let deep = b"a".repeat(65536);
        let shallow = b"aab".to_vec();
        // Heap limits in KiB, and whether each stops the VM: below and
        // around the native frames' 10 MiB and the region's 16 MiB.
        let limits: [(u32, bool); 8] = [
            (0, true),
            (64, true),
            (1024, true),
            (4096, true),
            (12288, false),
            (16384, false),
            (24576, false),
            (1 << 20, false),
        ];
        for (name, f) in [
            ("pcre2_match", pcre2_match_8 as MatchFn),
            ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
        ] {
            let code = compile_with(br"(?:(a)|b)*(?1)", 0);
            // SAFETY: live code, match data and match contexts until the
            // frees below; valid subjects.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let md = pcre2_match_data_create_8(4, ptr::null_mut());
                let call = |s: &[u8], mc: *mut MatchContext| {
                    let rc = f(code, s.as_ptr(), s.len(), 0, 0, md, mc);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 8).to_vec();
                    (rc, ov)
                };
                // The code made, then the region grown to its largest:
                // the last deep call answers natively.
                call(&shallow, ptr::null_mut());
                call(&shallow, ptr::null_mut());
                for _ in 0..3 {
                    call(&deep, ptr::null_mut());
                }
                if maps_linear() {
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    assert_eq!(native, Some(true), "{name}: native code");
                    let (r0, b0) = (Regex::bt_runs(), Regex::bt_bails());
                    let want = run_all(pcre2_match_8, code, &deep, 0, NO_JIT, 4);
                    assert_eq!(call(&deep, ptr::null_mut()), want, "{name}: no limit");
                    assert!(Regex::bt_runs() > r0, "{name}: no native run");
                    assert_eq!(Regex::bt_bails(), b0, "{name}: a bail");
                }
                for (hl, stops) in limits {
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    pcre2_set_heap_limit_8(mc, hl);
                    let want = {
                        let md0 = pcre2_match_data_create_8(4, ptr::null_mut());
                        let rc = pcre2_match_8(code, deep.as_ptr(), deep.len(), 0, NO_JIT, md0, mc);
                        let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md0), 8)
                            .to_vec();
                        pcre2_match_data_free_8(md0);
                        (rc, ov)
                    };
                    if stops {
                        assert_eq!(want.0, codes::ERROR_HEAPLIMIT, "{hl} KiB: no JIT");
                    } else {
                        assert!(want.0 > 0, "{hl} KiB: no JIT, no match");
                    }
                    let (r0, b0) = (Regex::bt_runs(), Regex::bt_bails());
                    let got = call(&deep, mc);
                    let (ran, bailed) = (Regex::bt_runs() - r0, Regex::bt_bails() - b0);
                    eprintln!(
                        "{name}, {hl} KiB: {}, native runs {ran}, bails {bailed}",
                        got.0
                    );
                    if maps_linear() && stops && hl > 0 {
                        // The native code ran under the cap and handed the
                        // call back to the VM, which reports the limit.
                        assert!(ran >= 1, "{name}, {hl} KiB: no native run");
                        assert!(bailed >= 1, "{name}, {hl} KiB: no bail");
                    }
                    assert_eq!(
                        got.0, want.0,
                        "{name}, {hl} KiB: got = JIT, wanted = no JIT"
                    );
                    if want.0 > 0 {
                        assert_eq!(got, want, "{name}, {hl} KiB: ovector");
                    }
                    pcre2_match_context_free_8(mc);
                }
                pcre2_match_data_free_8(md);
                pcre2_code_free_8(code);
            }
        }
    }

    /// The heap-limit credit bounds the frame region's growth (#2272): on
    /// a fresh match data block, `(?:(a)|b)*(?1)` over 64K `a` under a
    /// heap limit too small for the VM grows the region no further than
    /// the limit's bytes (the credit is eight ninths of it, plus at most
    /// 64 KiB of rounding), where before it grew to 16 MiB; every answer
    /// is `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn the_heap_limit_bounds_the_frame_region() {
        use crate::context::pcre2_set_heap_limit_8;
        use cg_pcre2::options::NO_JIT;
        let deep = b"a".repeat(65536);
        for (name, f) in [
            ("pcre2_match", pcre2_match_8 as MatchFn),
            ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
        ] {
            for hl in [1024u32, 2048, 4096] {
                let code = compile_with(br"(?:(a)|b)*(?1)", 0);
                // SAFETY: live code, match data and match contexts until
                // the frees below; valid subjects.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    pcre2_set_heap_limit_8(mc, hl);
                    let md0 = pcre2_match_data_create_8(4, ptr::null_mut());
                    let want = pcre2_match_8(code, deep.as_ptr(), deep.len(), 0, NO_JIT, md0, mc);
                    pcre2_match_data_free_8(md0);
                    assert_eq!(want, codes::ERROR_HEAPLIMIT, "{hl} KiB: no JIT");
                    let md = pcre2_match_data_create_8(4, ptr::null_mut());
                    let r0 = Regex::bt_runs();
                    for i in 0..4 {
                        let got = f(code, deep.as_ptr(), deep.len(), 0, 0, md, mc);
                        assert_eq!(got, want, "{name}, {hl} KiB, call {i}");
                    }
                    if maps_linear() {
                        assert!(Regex::bt_runs() > r0, "{name}, {hl} KiB: no native run");
                        let words = Regex::bt_region();
                        eprintln!("{name}, {hl} KiB: region {words} words");
                        assert!(
                            words * 8 <= hl as usize * 1024,
                            "{name}, {hl} KiB: region {words} words"
                        );
                    }
                    pcre2_match_data_free_8(md);
                    pcre2_match_context_free_8(mc);
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// The plain route builds the VM's machine only at the first attempt
    /// whose native code bails (#2302), and still charges every start: a
    /// find-all of `\X` (per-attempt native code, `driver::run_plain`)
    /// under each heap limit from 0 KiB up past one start's charge, and
    /// each small match limit, answers every call as `PCRE2_NO_JIT` does,
    /// through `pcre2_match` and `pcre2_jit_match`, ovector included. The
    /// heap limits cross the point where `PCRE2_NO_JIT` stops answering
    /// `PCRE2_ERROR_HEAPLIMIT`.
    #[cfg(not(miri))]
    #[test]
    fn the_plain_route_charges_each_start_before_its_machine() {
        use crate::context::pcre2_set_heap_limit_8;
        use cg_pcre2::options::NO_JIT;
        let subjects: [&[u8]; 3] = [b"ab\r\ncd", b"", b"x\r\n\r\ny"];
        // (heap KiB, match limit)
        let mut limits: Vec<(u32, u32)> = (0..=24).map(|k| (k, u32::MAX)).collect();
        limits.extend([(1 << 20, 0), (1 << 20, 1), (1 << 20, 2), (1 << 20, 3)]);
        for utf in [0, cg_pcre2::options::UTF] {
            let code = compile_with(br"\X", utf);
            // SAFETY: live code, match data and match contexts until the
            // frees below; valid subjects.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let find_all = |f: MatchFn, opts: u32, s: &[u8], mc: *mut MatchContext| {
                    let md = pcre2_match_data_create_8(1, ptr::null_mut());
                    let mut out = Vec::new();
                    let mut off = 0;
                    loop {
                        let rc = f(code, s.as_ptr(), s.len(), off, opts, md, mc);
                        let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2);
                        out.push((rc, if rc > 0 { ov.to_vec() } else { Vec::new() }));
                        if rc <= 0 || ov[1] >= s.len() {
                            break;
                        }
                        off = if ov[1] > ov[0] { ov[1] } else { ov[1] + 1 };
                    }
                    pcre2_match_data_free_8(md);
                    out
                };
                let mut crossed = false;
                let mut prev_stopped = None;
                for &(hl, ml) in &limits {
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    pcre2_set_heap_limit_8(mc, hl);
                    if ml != u32::MAX {
                        pcre2_set_match_limit_8(mc, ml);
                    }
                    for s in subjects {
                        let want = find_all(pcre2_match_8, NO_JIT, s, mc);
                        if ml == u32::MAX && !s.is_empty() {
                            let stopped = want[0].0 == codes::ERROR_HEAPLIMIT;
                            if prev_stopped == Some(true) && !stopped {
                                crossed = true;
                            }
                            prev_stopped = Some(stopped);
                        }
                        for (name, f) in [
                            ("pcre2_match", pcre2_match_8 as MatchFn),
                            ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
                        ] {
                            let r0 = Regex::bt_runs();
                            let got = find_all(f, 0, s, mc);
                            if maps_linear() && ml == u32::MAX && want[0].0 > 0 {
                                assert!(
                                    Regex::bt_runs() > r0,
                                    "{name}, utf {utf}, {hl} KiB: no native run"
                                );
                            }
                            assert_eq!(
                                got, want,
                                "{name}, utf {utf}, {hl} KiB, match limit {ml}, {s:?}"
                            );
                        }
                    }
                    pcre2_match_context_free_8(mc);
                }
                assert!(
                    crossed,
                    "utf {utf}: no heap limit crossed one start's charge"
                );
                pcre2_code_free_8(code);
            }
        }
    }

    /// The plain route's attempts before any bail (#2302 cut H) fill the
    /// ovector from the native block, not from copied slots: with `\K`
    /// and with captures set and unset, every call answers as
    /// `PCRE2_NO_JIT` does, ovector and mark (always unset: a verb makes
    /// a program not plain) included, from every start; the plain route
    /// answered each call (`Regex::full_routes` unchanged) and native
    /// code ran.
    #[cfg(not(miri))]
    #[test]
    fn the_plain_route_s_native_match_fills_the_ovector_from_the_block() {
        use crate::matching::pcre2_get_mark_8;
        use cg_pcre2::options::NO_JIT;
        let pats: [&[u8]; 3] = [br"a\K(\X)", br"(\X)(b)?\K(\X)", br"(x)?(\X)c"];
        let subjects: [&[u8]; 4] = [b"abc", b"xbcabc", b"\r\nc", b""];
        for utf in [0, cg_pcre2::options::UTF] {
            for pat in pats {
                let code = compile_with(pat, utf);
                let call = |f: MatchFn, s: &[u8], at: usize, opt: u32| {
                    // SAFETY: live code, a match data block freed here, a
                    // valid subject, no match context, and the mark (when
                    // not NULL) a NUL-terminated name in the match data block.
                    unsafe {
                        let md = pcre2_match_data_create_8(4, ptr::null_mut());
                        let rc = f(code, s.as_ptr(), s.len(), at, opt, md, ptr::null_mut());
                        let pairs = usize::try_from(rc).unwrap_or(0);
                        let ov =
                            core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                                .to_vec();
                        let m = pcre2_get_mark_8(md);
                        let mark = (!m.is_null())
                            .then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec());
                        pcre2_match_data_free_8(md);
                        (rc, ov, mark)
                    }
                };
                // SAFETY: live code until the free below.
                unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
                // The first call makes no code (`vm::bt::bt_ask`).
                let _ = call(pcre2_jit_match_8, subjects[0], 0, 0);
                let r0 = Regex::bt_runs();
                for s in subjects {
                    for at in 0..=s.len() {
                        let want = call(pcre2_match_8, s, at, NO_JIT);
                        for (name, f) in [
                            ("pcre2_match", pcre2_match_8 as MatchFn),
                            ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
                        ] {
                            let f0 = Regex::full_routes();
                            assert_eq!(
                                call(f, s, at, 0),
                                want,
                                "{name}, utf {utf}, {:?} on {s:?} from {at}",
                                core::str::from_utf8(pat).unwrap_or("?")
                            );
                            assert_eq!(
                                Regex::full_routes(),
                                f0,
                                "{name}, utf {utf}, {:?} on {s:?} from {at}: the plain route",
                                core::str::from_utf8(pat).unwrap_or("?")
                            );
                        }
                    }
                }
                if maps_linear() {
                    assert!(
                        Regex::bt_runs() > r0,
                        "utf {utf}, {:?}: no native run",
                        core::str::from_utf8(pat).unwrap_or("?")
                    );
                }
                // SAFETY: live code, freed once.
                unsafe { pcre2_code_free_8(code) };
            }
        }
    }

    /// A counted group repeat or an empty-iteration check outside UTF mode
    /// (BT-count) gets native code, which takes the driver's attempts (no
    /// native search, no lean entry), the native code ran, and answers as
    /// without the JIT, from every start.
    #[cfg(not(miri))]
    #[test]
    fn a_counted_group_s_code_takes_the_attempts() {
        use cg_pcre2::options::NO_JIT;
        let hit: &[u8] = b"aaab YXYYYb abcabcabc q-q-q- 1x1x1x1 aaaa";
        let miss: &[u8] = b"no repeats here, b";
        let rows: [(&[u8], u32); 6] = [
            (br"^(a|)\1{2,3}b", 0),
            (br"(Y)X\1{2,4}?b", 0),
            (br"(\w)(?:\1-){2,3}", 0),
            (br"(a|)\1*b", 0),
            (br"(abc)\1+", 0),
            (br"(\d)(?:x\1){2,}?", 0),
        ];
        for (p, o) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, o);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in [hit, miss] {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for s in [hit, miss] {
                        for at in 0..=s.len() {
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A script run outside UTF mode (BT-sr, #1600), plain and atomic, gets
    /// native code through `pcre2_jit_compile`, which takes the driver's
    /// attempts (`vm::bt::native_attempt`; no native search, no lean
    /// entry), the native code ran, and answers as without the JIT from
    /// every start, under both entry points.
    #[cfg(not(miri))]
    #[test]
    fn a_script_run_s_code_takes_the_attempts() {
        use cg_pcre2::options::NO_JIT;
        let hit: &[u8] = b"xaaab 12a3 word9 aab, aaab";
        let miss: &[u8] = b"no digits, no bees";
        let rows: [&[u8]; 4] = [
            br"(*sr:a+)b",
            br"(*script_run:\w+)\d",
            br"(*asr:a+)ab|(*sr:\w)\d",
            br"(*atomic_script_run:\w+),",
        ];
        for p in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile(p);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in [hit, miss] {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for s in [hit, miss] {
                        for at in 0..=s.len() {
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    if p == br"(*sr:a+)b" {
                        assert_eq!(
                            run(f, code, hit, 0, 0),
                            (1, vec![1, 5]),
                            "{pat}, {name}: the answer"
                        );
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    eprintln!("{pat}, {name}: {runs} native attempts");
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// What [`log_callout`] records of each callout, and what it returns.
    struct CalloutLog {
        /// The callout's number, the attempt's start and the position.
        calls: Vec<(u32, usize, usize)>,
        /// The call (counted from 1) at which it returns `ret`, else 0.
        ret_at: usize,
        ret: c_int,
    }

    /// A callout that records its block into the [`CalloutLog`] it is
    /// given, and returns the log's `ret` at its `ret_at`th call.
    unsafe extern "C-unwind" fn log_callout(block: *mut c_void, data: *mut c_void) -> c_int {
        // SAFETY: the matcher passes a live block, and the test a live log.
        unsafe {
            let b = &*block.cast::<crate::callout::CalloutBlock<u8>>();
            let log = &mut *data.cast::<CalloutLog>();
            log.calls
                .push((b.callout_number, b.start_match, b.current_position));
            if log.calls.len() == log.ret_at {
                log.ret
            } else {
                0
            }
        }
    }

    /// A callout point in native code (BT-callout-nop, #1831) outside UTF
    /// mode: `pcre2_jit_compile` gives the pattern native code, which takes
    /// the driver's attempts and steps over each callout point as with no
    /// callout function. With none set, both entry points answer as
    /// without the JIT from every start and native attempts ran. With a
    /// counting handler, each call answers as without the JIT, with the
    /// same callouts in the same order (number, attempt start and
    /// position), and no native attempt ran (docs/jit.md JS8). So with a
    /// handler that returns nonzero at its first, second or third callout
    /// (1, fail at this point; -1, abandon; `PCRE2_ERROR_NOMEMORY`, an
    /// error of its own). Beside recursion too (BT-callout-rec, #2287):
    /// testinput2's two programs, and a group that calls itself through
    /// its own callout point, which `aaab` enters three times.
    #[cfg(not(miri))]
    #[test]
    fn a_callout_point_s_code_takes_the_attempts() {
        use cg_pcre2::options::AUTO_CALLOUT;
        let subjects: [&[u8]; 3] = [b"xaabb ab9z a12z", b"no match here", b"aaab"];
        let rows: [(&[u8], u32); 8] = [
            (br"(?C1)a(?C2)b|(?C3)ab+", 0),
            (br"(?:a(?C4))+b", 0),
            (br"x(?C)y|(?C2)\d+(?C3)z", 0),
            (br"(?C'str')a+(?C{s2})b", 0),
            (br"a(b|\d)+", AUTO_CALLOUT),
            (br"(?1)(?C1)((a)(?C2)){0}", 0),
            (br"(?:(?1)(?C1)x|ab(?C2))((a)){0}", 0),
            (br"(a(?C1)(?1)?)", 0),
        ];
        let natives = callout_rows(&rows, &subjects);
        if maps_linear() {
            assert_eq!(natives, 16, "patterns with native code, both entry points");
        }
    }

    /// BT-callout-u (#2282) under `PCRE2_MATCH_INVALID_UTF`, on subjects
    /// with malformed units: as [`a_callout_point_s_code_takes_the_attempts`]
    /// (both entry points against `PCRE2_NO_JIT` from every character
    /// start, native attempts with no callout function, none with a
    /// handler). A callout point is a look to `native_search`, so the
    /// search runs attempt by attempt, an attempt that bails at a unit at
    /// or above 0x80 going to the VM (some native run bails), and the
    /// malformed units split the subject into fragments.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_callout_point_under_match_invalid_utf() {
        use cg_pcre2::options::UTF;
        let subjects: [&[u8]; 7] = [
            b"a\xffb ab",
            b"a\xff\xfeb",
            b"\xffazb",
            b"a\xc3b",
            b"ax b\xff",
            b"a\xc3\xa9b a\xffb",
            b"\xfe a\xe2\x82\xacb\xff",
        ];
        let rows: [(&[u8], u32); 2] = [
            (br"a(?C1)[^x]b", UTF | MATCH_INVALID_UTF),
            (br"a(?C)b|z(?C2)", UTF | MATCH_INVALID_UTF),
        ];
        let b0 = Regex::bt_bails();
        let natives = callout_rows(&rows, &subjects);
        if maps_linear() {
            assert_eq!(natives, 4, "patterns with native code, both entry points");
            let bails = Regex::bt_bails() - b0;
            eprintln!("MATCH_INVALID_UTF callout rows: {bails} native runs bailed");
            assert!(bails > 0, "no native run bailed");
        }
    }

    /// A callout point in a UTF program with no recursion (BT-callout-u,
    /// #2282): as [`a_callout_point_s_code_takes_the_attempts`], over the
    /// UTF twins of testinput1 and 2's callout programs and `a(?C1)[^x]b`,
    /// on ASCII subjects and on wide ones, where an attempt bails at a unit
    /// at or above 0x80 and the VM takes it (some native run bails). With
    /// no callout function, both entry points answer from every character
    /// start as without the JIT, and as
    /// libpcre2-8 10.49 does (the answers and callouts pinned below were
    /// read from it); with a handler, the matcher runs (JS8) with the same
    /// callouts in the same order.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_callout_point_s_code_takes_the_attempts() {
        use crate::context::pcre2_set_callout_8;
        use cg_pcre2::options::{NO_JIT, UTF};
        let subjects: [&[u8]; 8] = [
            b"xabcdef abcdefg",
            "abcdefg x\u{e9}".as_bytes(),
            "\u{e9}abcdef".as_bytes(),
            "\u{20ac}aab aabb".as_bytes(),
            b"aaaX aaX",
            "a\u{e9}b ab".as_bytes(),
            b"1133X",
            "11\u{e9}133X".as_bytes(),
        ];
        let rows: [(&[u8], u32); 8] = [
            (br"^a(b)c(?C1)def", UTF),
            (br"^ab(?C'first')cd(?C'second')ef", UTF),
            (br"(?:(a)+(?C1)bb|aa(?C2)b)", UTF),
            (br"(?:a(?C`code`)){3}X", UTF),
            (br"a(?C)b", UTF),
            (br"(a(?C1)(b)(c)d)+", UTF),
            (br"^((\1+)(?C)|\d)+133X$", UTF),
            (br"a(?C1)[^x]b", UTF),
        ];
        let b0 = Regex::bt_bails();
        let natives = callout_rows(&rows, &subjects);
        if maps_linear() {
            assert_eq!(natives, 16, "patterns with native code, both entry points");
            let bails = Regex::bt_bails() - b0;
            eprintln!("UTF callout rows: {bails} native runs bailed");
            assert!(bails > 0, "no native run bailed");
        }
        // libpcre2-8 10.49's answers and callouts (number, attempt start,
        // position), from the start of each subject.
        type Calls = &'static [(u32, usize, usize)];
        let pinned: [(&[u8], &[u8], Outcome, Calls); 6] = [
            (
                br"(?:(a)+(?C1)bb|aa(?C2)b)",
                "\u{20ac}aab aabb".as_bytes(),
                (1, vec![3, 6]),
                &[(1, 3, 5), (1, 3, 4), (2, 3, 5)],
            ),
            (
                br"a(?C)b",
                "a\u{e9}b ab".as_bytes(),
                (1, vec![5, 7]),
                &[(0, 0, 1), (0, 5, 6)],
            ),
            (
                br"(?:a(?C`code`)){3}X",
                b"aaaX aaX",
                (1, vec![0, 4]),
                &[(0, 0, 1), (0, 0, 2), (0, 0, 3)],
            ),
            (
                br"^a(b)c(?C1)def",
                "\u{e9}abcdef".as_bytes(),
                (-1, vec![]),
                &[],
            ),
            (
                br"^a(b)c(?C1)def",
                b"abcdef",
                (2, vec![0, 6, 1, 2]),
                &[(1, 0, 3)],
            ),
            (
                br"a(?C1)[^x]b",
                "a\u{e9}b ab".as_bytes(),
                (1, vec![0, 4]),
                &[(1, 0, 1)],
            ),
        ];
        for (p, s, want, calls) in pinned {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF);
            // SAFETY: live objects until freed below; the log outlives the
            // calls that may call back into it.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for (name, f) in [
                    ("pcre2_match", pcre2_match_8 as MatchFn),
                    ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
                ] {
                    assert_eq!(
                        run(f, code, s, 0, 0),
                        want,
                        "{pat}, {name}: libpcre2's answer"
                    );
                    let log: *mut CalloutLog = Box::into_raw(Box::new(CalloutLog {
                        calls: Vec::new(),
                        ret_at: 0,
                        ret: 0,
                    }));
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    assert_eq!(
                        pcre2_set_callout_8(
                            mc,
                            Some(crate::context::CalloutPtr(log_callout)),
                            log.cast()
                        ),
                        0
                    );
                    let got = run_in(f, code, s, 0, 0, mc);
                    pcre2_match_context_free_8(mc);
                    let log = Box::from_raw(log);
                    assert_eq!(got, want, "{pat}, {name} with a callout: libpcre2's answer");
                    assert_eq!(log.calls, calls, "{pat}, {name}: libpcre2's callouts");
                    assert_eq!(
                        run(pcre2_match_8, code, s, 0, NO_JIT),
                        want,
                        "{pat}: libpcre2's answer, no JIT"
                    );
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A callout point in a UTF program beside recursion (BT-callout-ur,
    /// #2332): as [`a_utf_callout_point_s_code_takes_the_attempts`], over
    /// the UTF twins of testinput2's two callout programs beside
    /// recursion, a group that calls itself through its own callout
    /// point, a callout point beside a recursion condition, automatic
    /// callouts beside recursion and callout points around a class item
    /// in a group that calls itself, on ASCII subjects and on wide ones
    /// (the class item's read of a unit at or above 0x80 bails, so some
    /// native run bails). With no callout function, both entry
    /// points answer from every character start as without the JIT; with
    /// a handler, the matcher runs (JS8) with the same callouts (number,
    /// attempt start, position) in the same order, nonzero returns
    /// included.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_callout_point_beside_recursion_s_code_takes_the_attempts() {
        use cg_pcre2::options::{AUTO_CALLOUT, UTF};
        let subjects: [&[u8]; 6] = [
            b"xaabb ab9z aaab",
            "\u{e9}aax ab".as_bytes(),
            "a\u{e9}a aaa".as_bytes(),
            "bba \u{20ac}ba".as_bytes(),
            b"aabc aab",
            "x\u{e9}b\u{e9}".as_bytes(),
        ];
        let rows: [(&[u8], u32); 7] = [
            (br"(?1)(?C1)((a)(?C2)){0}", UTF),
            (br"(?:(?1)(?C1)x|ab(?C2))((a)){0}", UTF),
            (br"(a(?C1)(?1)?)", UTF),
            (br"^(a(?C1)(?(R1)b|(?1)c))", UTF),
            (br"(\x{e9}(?C1)|b(?1))", UTF),
            (br"(a|b(?1))+", UTF | AUTO_CALLOUT),
            (br"a(?C1)([^x](?C2)(?1)?)", UTF),
        ];
        let b0 = Regex::bt_bails();
        let natives = callout_rows(&rows, &subjects);
        if maps_linear() {
            assert_eq!(natives, 14, "patterns with native code, both entry points");
            let bails = Regex::bt_bails() - b0;
            eprintln!("UTF callout rows beside recursion: {bails} native runs bailed");
            assert!(bails > 0, "no native run bailed");
        }
    }

    /// [`a_callout_point_s_code_takes_the_attempts`]' checks over `rows`
    /// (patterns and their compile options) and `subjects`: the patterns
    /// with native code, counted once for each entry point.
    fn callout_rows(rows: &[(&[u8], u32)], subjects: &[&[u8]]) -> usize {
        use crate::context::pcre2_set_callout_8;
        use cg_pcre2::options::NO_JIT;
        let mut natives = 0;
        for &(p, copt) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, copt);
                // SAFETY: live objects until freed below; each log outlives
                // the calls that may call back into it.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in subjects {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let mapped = maps_linear();
                    if mapped {
                        assert_eq!(native, Some(true), "{pat}: native code");
                        natives += 1;
                    }
                    // No callout function: the native attempts answer.
                    let r0 = Regex::bt_runs();
                    for s in subjects {
                        // Every character's start (`pcre2_jit_match` checks
                        // no UTF offset, as upstream's JIT).
                        for at in (0..=s.len()).filter(|&at| at == s.len() || s[at] & 0xC0 != 0x80)
                        {
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} at {at}, no callout function: got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    if mapped {
                        assert!(
                            runs >= 1,
                            "{pat}, {name}: native attempts with no callout function: got = {runs}, wanted >= 1"
                        );
                    }
                    // A handler: the VM's answer and callouts, in order, and
                    // no native attempt; then the handler's nonzero returns.
                    let mut native_with_handler = 0;
                    let mut nonzero = 0;
                    for (ret_at, ret) in [
                        (0usize, 0),
                        (1, 1),
                        (2, 1),
                        (3, 1),
                        (1, -1),
                        (2, -1),
                        (2, codes::ERROR_NOMEMORY),
                    ] {
                        for s in subjects {
                            for at in
                                (0..=s.len()).filter(|&at| at == s.len() || s[at] & 0xC0 != 0x80)
                            {
                                let call = |f: MatchFn, opt: u32| {
                                    let log: *mut CalloutLog =
                                        Box::into_raw(Box::new(CalloutLog {
                                            calls: Vec::new(),
                                            ret_at,
                                            ret,
                                        }));
                                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                                    assert_eq!(
                                        pcre2_set_callout_8(
                                            mc,
                                            Some(crate::context::CalloutPtr(log_callout)),
                                            log.cast()
                                        ),
                                        0
                                    );
                                    let out = run_in(f, code, s, at, opt, mc);
                                    pcre2_match_context_free_8(mc);
                                    let log = Box::from_raw(log);
                                    (out, log.calls)
                                };
                                let want = call(pcre2_match_8, NO_JIT);
                                let r1 = Regex::bt_runs();
                                let got = call(f, 0);
                                native_with_handler += Regex::bt_runs() - r1;
                                assert_eq!(
                                    got,
                                    want,
                                    "{pat}, {name} at {at} on {:?}, callout returning {ret} at call {ret_at}: got = JIT, wanted = no JIT",
                                    String::from_utf8_lossy(s)
                                );
                                if ret_at > 0 && want.1.len() >= ret_at {
                                    nonzero += 1;
                                }
                            }
                        }
                    }
                    assert_eq!(
                        native_with_handler, 0,
                        "{pat}, {name}: native attempts with a callout function: got = {native_with_handler}, wanted = 0"
                    );
                    assert!(
                        nonzero > 0,
                        "{pat}, {name}: calls where the handler returned nonzero: got = {nonzero}, wanted > 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
        natives
    }

    /// A script run's native attempts keep the VM's limits (BT-sr, #1600):
    /// the template charges one call for each unit of the run and bails to
    /// the VM when the calls run out. With match limits stepped across the
    /// run's length, `pcre2_match` and `pcre2_jit_match` answer
    /// `PCRE2_ERROR_MATCHLIMIT` at the same limits as with `PCRE2_NO_JIT`
    /// and the same match above them, native attempts ran under the limits
    /// that error, and the shared lowered-limit sweep
    /// ([`keeps_the_vm_s_limits`]) answers as without the JIT.
    #[cfg(not(miri))]
    #[test]
    fn a_script_run_s_code_keeps_the_vm_s_limits() {
        use cg_pcre2::options::NO_JIT;
        let (n, n32): (usize, u32) = (40, 40);
        let subject = format!("{}b", "a".repeat(n)).into_bytes();
        let p: &[u8] = br"(*sr:a+)b";
        for (name, f) in [
            ("pcre2_match", pcre2_match_8 as MatchFn),
            ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
        ] {
            let code = compile(p);
            // SAFETY: live objects until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    let _ = run(f, code, &subject, 0, 0);
                }
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                let mapped = maps_linear();
                if mapped {
                    assert_eq!(native, Some(true), "(*sr:a+)b: native code");
                }
                let (mut first_vm, mut first_jit) = (None, None);
                let mut limited_runs = 0;
                for ml in 1..=4 * n32 {
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    pcre2_set_match_limit_8(mc, ml);
                    let want = run_in(pcre2_match_8, code, &subject, 0, NO_JIT, mc);
                    let r0 = Regex::bt_runs();
                    let got = run_in(f, code, &subject, 0, 0, mc);
                    let runs = Regex::bt_runs() - r0;
                    pcre2_match_context_free_8(mc);
                    assert_eq!(
                        got, want,
                        "(*sr:a+)b, {name}, match limit {ml}: got = JIT, wanted = no JIT"
                    );
                    if want.0 == codes::ERROR_MATCHLIMIT {
                        limited_runs += runs;
                    } else {
                        assert_eq!(want, (1, vec![0, n + 1]), "match limit {ml}: no JIT");
                        first_vm.get_or_insert(ml);
                    }
                    if got.0 != codes::ERROR_MATCHLIMIT {
                        first_jit.get_or_insert(ml);
                    }
                }
                eprintln!(
                    "(*sr:a+)b on a{{{n}}}b, {name}: first limit with a match: no JIT {first_vm:?}, JIT {first_jit:?}; {limited_runs} native attempts under MATCHLIMIT"
                );
                let first = first_vm.expect("a match below the sweep's top");
                // The run of `n` units costs `n` calls past the step's
                // own: limit `n` errors, `n + 1` matches.
                assert_eq!(first, n32 + 1, "{name}: the first limit with a match");
                assert_eq!(first_jit, first_vm, "{name}: the first limit with a match");
                if mapped {
                    assert!(
                        limited_runs >= 1,
                        "{name}: native attempts under MATCHLIMIT: got = {limited_runs}, wanted >= 1"
                    );
                }
                pcre2_code_free_8(code);
            }
        }
        let pats: [(&[u8], u32, u32); 3] = [
            (br"(*sr:a+)b", 0, 0),
            (br"(*sr:(?:a|b)+)c", 0, 0),
            (br"(*asr:a+)ab|a+b", 0, 0),
        ];
        let mut subjects: Vec<Vec<u8>> = Vec::new();
        for k in [3, 12, 40] {
            let a = "a".repeat(k);
            subjects.push(format!("{a}b").into_bytes());
            subjects.push(format!("{a}c").into_bytes());
            subjects.push(format!("{}c", "ab".repeat(k)).into_bytes());
        }
        let (calls, limits, native) = keeps_the_vm_s_limits(&pats, &subjects);
        eprintln!(
            "script run limits: {calls} calls, {limits:?} limit errors, {native} native attempts"
        );
        for ((p, _, _), k) in pats.iter().zip(&limits) {
            assert!(
                *k > 0,
                "{}: limit errors: got = {k}, wanted > 0",
                String::from_utf8_lossy(p)
            );
        }
    }

    /// A group that can call itself back at the position it was entered at
    /// gets no native code (BT-recurse, `btchain::rec_loop_free`): the
    /// VM's recursion loop check, which the state model does not take,
    /// answers `PCRE2_ERROR_RECURSELOOP` where the state model's run would
    /// go on, here to a match. A called group run inline inside a repeat
    /// (`btchain::rec_end_once`, #1529) and a called group's end a loop's
    /// exit reaches with nothing taken between (`btchain::end_reentry_free`,
    /// #1823) stayed on the VM too while the end scanned the stack; since
    /// BT-link S3 (#2231) the end reads the call link and they take native
    /// code, which answers as the VM.
    #[cfg(not(miri))]
    #[test]
    fn a_recursion_loop_stays_on_the_vm() {
        use cg_pcre2::options::NO_JIT;
        // The third: the path with nothing consumed goes through another
        // group's return (`(?2)` may match empty before `(?1)`). The two
        // before the last: a called group run inline inside a repeat. The
        // last: #1823's called group's end behind a loop. (pattern, native)
        for (p, taken) in [
            (br"^(?1)$|((?(2)a|()(?1)))".as_slice(), false),
            (br"(a|(?1)b)c", false),
            (br"((?2)(?1)|b)(a?)", false),
            // The callee comes back empty through an `(*ACCEPT)`, and
            // another group's end runs inline before the self-call
            // (BT-recurse-loop, #1862).
            (br"((?2)(?1)|b)((*ACCEPT)c)", false),
            (br"((?2)(?1)|b)(c|(*ACCEPT))", false),
            (br"^((|)(?1))(?2)", false),
            (br"(?:(a)|b)*(?1)", true),
            (br"(?:(\w)|\s)*(?1)\.", true),
            (br"(?1)[yz](?(DEFINE)((?:x)*))", true),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, 0);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                // `a b.`: the second last's required `.` (so that its
                // start search tries an attempt), and `xxy` the last's.
                for s in [b"a".as_slice(), b"bc", b"abc", b"a b.", b"xxy"] {
                    for _ in 0..2 {
                        let _ = run(pcre2_match_8, code, s, 0, 0);
                    }
                    for at in 0..=s.len() {
                        assert_eq!(
                            run(pcre2_match_8, code, s, at, 0),
                            run(pcre2_match_8, code, s, at, NO_JIT),
                            "{pat} at {at}: got = JIT, wanted = no JIT"
                        );
                    }
                }
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if taken {
                    if maps_linear() {
                        assert_eq!(native, Some(true), "{pat}: no native code");
                    }
                } else {
                    assert_ne!(native, Some(true), "{pat}: native code");
                }
                if p.starts_with(b"^") {
                    assert_eq!(
                        run(pcre2_match_8, code, b"a", 0, 0).0,
                        codes::ERROR_RECURSELOOP,
                        "{pat}: the VM's answer"
                    );
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// #1823's programs, on native code since BT-link S3 (#2231), stay
    /// linear in the subject: the reproducer (a called group's end behind
    /// a loop, `(?1)[yz](?(DEFINE)((?:x)*))`, 5 and 19 times slower than
    /// the VM at 1000 and 4000 `x` while the end scanned the stack),
    /// `((?2){0,1999}())?` and testinput2's PHP-variable lookahead (its
    /// `segment` group's end behind the `\g<indices>*` loop). The first
    /// three answer on their first pass, so the end runs once per attempt.
    /// The last is the reproducer anchored, with no start optimization,
    /// on a subject that misses: the attempt gives back every `x` of the
    /// loop and passes the called group's end once for each, at a depth
    /// that grows with the subject, which the old scan walked each time.
    /// Each answers as without the JIT. The calls share one match data
    /// block, as a caller's do, and four warming calls grow its frame
    /// region; then at each size every timed call ran native code and
    /// none bailed, with any status (`Regex::bt_bails`), so a VM fallback
    /// cannot pass the timing. Its best time over 8 times the subject is
    /// under 24 times that over 1 (1000 and 8000 units, the PHP subject's
    /// `[1]` 125 and 1000 times; best of 5, plus 250 us for timer noise;
    /// linear is 8, the old scan's quadratic 64). With the old scan put
    /// back (S2's end, the S3 route), the last case took 727 us at 1000
    /// and every call at 8000 bailed (its credit out) to the VM.
    #[cfg(not(miri))]
    #[test]
    fn the_end_behind_a_loop_stays_linear() {
        use cg_pcre2::options::NO_START_OPTIMIZE;
        let php: &[u8] = br#"(?=(?<regex>(?#simplesyntax)\$(?<name>[a-zA-Z_\x{7f}-\x{ff}][a-zA-Z0-9_\x{7f}-\x{ff}]*)(?:\[(?<index>[a-zA-Z0-9_\x{7f}-\x{ff}]+|\$\g<name>)\]|->\g<name>(\(.*?\))?)?|(?#simple syntax withbraces)\$\{(?:\g<name>(?<indices>\[(?:\g<index>|'(?:\\.|[^'\\])*'|"(?:\g<regex>|\\.|[^"\\])*")\])?|\g<complex>|\$\{\g<complex>\})\}|(?#complexsyntax)\{(?<complex>\$(?<segment>\g<name>(\g<indices>*|\(.*?\))?)(?:->\g<segment>)*|\$\g<complex>|\$\{\g<complex>\})\}))\{"#;
        type Subject = fn(usize) -> Vec<u8>;
        let end: &[u8] = br"(?1)[yz](?(DEFINE)((?:x)*))";
        let cases: [(&[u8], u32, Subject); 4] = [
            (end, 0, |n| format!("{}y", "x".repeat(n)).into_bytes()),
            (br"((?2){0,1999}())?", 0, |n| "x".repeat(n / 8).into_bytes()),
            (php, 0, |n| {
                format!("{{$v{}}}{{", "[1]".repeat(n / 8)).into_bytes()
            }),
            (end, ANCHORED | NO_START_OPTIMIZE, |n| {
                format!("{}q", "x".repeat(n)).into_bytes()
            }),
        ];
        for (p, opts, subject) in cases {
            stays_linear(p, opts, subject);
        }
    }

    /// The scaling check [`the_end_behind_a_loop_stays_linear`] and
    /// [`a_re_entered_condition_stays_linear`] make of `p` under `opts`
    /// over `subject(n)`: native code, the answers without the JIT, at 1000
    /// and 8000 units every timed call on native code with no bail of any
    /// status after four warming calls on one match data block, and the
    /// best of 5 at 8000 under 24 times that at 1000 plus 250 us.
    #[cfg(not(miri))]
    fn stays_linear(p: &[u8], opts: u32, subject: fn(usize) -> Vec<u8>) {
        use cg_pcre2::options::NO_JIT;
        let pat: String = String::from_utf8_lossy(p).chars().take(40).collect();
        let code = compile_with(p, opts);
        // SAFETY: live code until the free below.
        unsafe {
            let native = make_bt(code, &[subject(10)]);
            let mapped = maps_linear();
            if mapped {
                assert_eq!(native, Some(true), "{pat}: no native code");
            }
            let mut best = [std::time::Duration::MAX; 2];
            for (i, n) in [1000usize, 8000].into_iter().enumerate() {
                let s = subject(n);
                let want = run(pcre2_match_8, code, &s, 0, NO_JIT);
                // One match data block for every call, as a caller
                // reuses one: the frame region a deep subject's first
                // generic bail grew stays for the next call. The
                // warming calls grow it to what the subject needs.
                let md = pcre2_match_data_create_8(4, ptr::null_mut());
                let call = || {
                    let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                    let pairs = usize::try_from(rc).unwrap_or(0);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs);
                    (rc, ov.to_vec())
                };
                for _ in 0..4 {
                    assert_eq!(call(), want, "{pat}, n = {n}: got = JIT, wanted = no JIT");
                }
                let (r0, b0) = (Regex::bt_runs(), Regex::bt_bails());
                for _ in 0..5 {
                    let t0 = std::time::Instant::now();
                    let got = call();
                    best[i] = best[i].min(t0.elapsed());
                    assert_eq!(got, want, "{pat}, n = {n}: got = JIT, wanted = no JIT");
                }
                let (runs, bails) = (Regex::bt_runs() - r0, Regex::bt_bails() - b0);
                pcre2_match_data_free_8(md);
                if mapped {
                    // Every timed call ran the code and none bailed (a
                    // bail of any status is answered by the VM).
                    assert!(
                        runs >= 5,
                        "{pat}, n = {n}: native runs: got = {runs}, wanted >= 5"
                    );
                    assert_eq!(bails, 0, "{pat}, n = {n}: native bails");
                }
            }
            eprintln!(
                "{pat} ({opts:#x}): {:?} at 1000, {:?} at 8000",
                best[0], best[1]
            );
            assert!(
                best[1] < best[0] * 24 + std::time::Duration::from_micros(250),
                "{pat} ({opts:#x}): {:?} at 1000, {:?} at 8000",
                best[0],
                best[1]
            );
            pcre2_code_free_8(code);
        }
    }

    /// #1818's and #1823's recursion conditions, on native code since
    /// BT-link S4 (#2255), stay linear in the subject: each attempt is
    /// anchored with no start optimization on a subject that misses, so it
    /// reaches the condition again once for each unit it gives back, at a
    /// depth that grows with the subject, which the old scan walked each
    /// time (`(?1)?(?:x)*(?(R)y|w)(q){0}` ran 9 and 35 times slower than
    /// the VM at 1000 and 4000 `x`, and the extended `<` program 10 times
    /// at 1000 `a<1>`, while the route still took them). Behind a loop,
    /// behind a repeated item with the call after the condition, inside a
    /// repeat at level 0 (`btchain::condr_reentry_free` and `rec_end_once`
    /// refused them), each through [`stays_linear`]: native code with no
    /// bail, the answers without the JIT, best of 5 at 8000 units under 24
    /// times that at 1000 plus 250 us.
    #[cfg(not(miri))]
    #[test]
    fn a_re_entered_condition_stays_linear() {
        use cg_pcre2::options::{EXTENDED, NO_START_OPTIMIZE};
        type Subject = fn(usize) -> Vec<u8>;
        let cases: [(&[u8], u32, Subject); 3] = [
            (br"(?1)?(?:x)*(?(R)y|w)(q){0}", 0, |n| {
                format!("{}q", "x".repeat(n)).into_bytes()
            }),
            (br"x*(?(R)y|w)(q)(?1)", 0, |n| {
                format!("{}q", "x".repeat(n)).into_bytes()
            }),
            (
                br"((< (?: (?(R) \d++  | [^<>]*+) | (?2)) * >))",
                EXTENDED,
                |n| format!("<{}", "a<1>".repeat(n / 4)).into_bytes(),
            ),
        ];
        for (p, opts, subject) in cases {
            stays_linear(p, opts | ANCHORED | NO_START_OPTIMIZE, subject);
        }
    }

    /// The recursion conditions BT-link S4 (#2255) routes to native code
    /// keep the VM's limits: the condition now charges nothing past its
    /// head's charge (the old scan's repush charged a call per frame), so
    /// under the same lowered match, depth and heap limits `pcre2_match`
    /// and `pcre2_jit_match` must answer as with `PCRE2_NO_JIT` from every
    /// start: a condition behind a loop, inside a repeated called group
    /// and inside a repeat at level 0. Each gets native code, takes
    /// attempts under the limits that leave room, and the limits stop some
    /// calls of each.
    #[cfg(not(miri))]
    #[test]
    fn a_re_entered_condition_keeps_the_vm_s_limits() {
        // The last two carry a compare tree (`(?(R1)`, and `(?(R2)` under
        // mutual recursion), so the limits run over its `cmp`/`b.eq` pairs
        // too, not only the link's load and the `b`.
        let pats: [(&[u8], u32, u32); 5] = [
            (br"(?1)?(?:x)*(?(R)y|w)(q){0}", 0, 0),
            (br"((?(R)a|(?1)))*", 0, 0),
            (br"(?:(?(R)a|b)(?1)?)*(c)", 0, 0),
            (br"(x(a(?(R1)b|c))y)?(?1)", 0, 0),
            (br"(a(?2)(?(R2)x|y))(b(?(R2)c|d))?(?1)", 0, 0),
        ];
        let mut subjects: Vec<Vec<u8>> = Vec::new();
        for n in [3, 12, 40] {
            subjects.push("xacyxaby".repeat(n).into_bytes());
            subjects.push("abdyabcx".repeat(n).into_bytes());
            subjects.push(format!("{}w", "x".repeat(n)).into_bytes());
            subjects.push(format!("{}q", "x".repeat(n)).into_bytes());
            subjects.push(format!("{}c", "ba".repeat(n)).into_bytes());
            subjects.push("a".repeat(n).into_bytes());
            subjects.push(format!("{}x", "b".repeat(n)).into_bytes());
        }
        let (calls, limits, native) = keeps_the_vm_s_limits(&pats, &subjects);
        eprintln!(
            "re-entered condition limits: {calls} calls, {limits:?} limit errors, {native} native attempts"
        );
        for ((p, _, _), n) in pats.iter().zip(&limits) {
            assert!(
                *n > 0,
                "{}: limit errors: got = {n}, wanted > 0",
                String::from_utf8_lossy(p)
            );
        }
    }

    /// The programs BT-link S3 (#2231) routes to native code keep the VM's
    /// limits: a called group's end now charges nothing past the head's
    /// charge when no call is open, and a return charges `ret_cost_l`, so
    /// under the same lowered match, depth and heap limits `pcre2_match`
    /// and `pcre2_jit_match` must answer as with `PCRE2_NO_JIT` from every
    /// start: a call after a loop over a capture, #1823's reproducer (a
    /// called group's end behind a loop) and a nested self-call. Each gets
    /// native code, takes attempts under the limits that leave room, and
    /// the limits stop some calls of each.
    #[cfg(not(miri))]
    #[test]
    fn a_called_group_s_end_keeps_the_vm_s_limits() {
        let pats: [(&[u8], u32, u32); 3] = [
            (br"(?:(a)|b)*(?1)", 0, 0),
            (br"(?1)[yz](?(DEFINE)((?:x)*))", 0, 0),
            (br"(a(?1)?b)", 0, 0),
        ];
        let mut subjects: Vec<Vec<u8>> = Vec::new();
        for n in [3, 12, 40] {
            subjects.push(format!("{}a", "ab".repeat(n)).into_bytes());
            subjects.push(format!("{}y", "x".repeat(n)).into_bytes());
            subjects.push(format!("{}q", "x".repeat(n)).into_bytes());
            subjects.push(format!("{}{}", "a".repeat(n), "b".repeat(n)).into_bytes());
            subjects.push(format!("{}{}", "a".repeat(n), "b".repeat(n / 2)).into_bytes());
        }
        let (calls, limits, native) = keeps_the_vm_s_limits(&pats, &subjects);
        eprintln!(
            "called group end limits: {calls} calls, {limits:?} limit errors, {native} native attempts"
        );
        for ((p, _, _), n) in pats.iter().zip(&limits) {
            assert!(
                *n > 0,
                "{}: limit errors: got = {n}, wanted > 0",
                String::from_utf8_lossy(p)
            );
        }
    }

    /// testinput1's two false alarms of the recursion loop search, which
    /// `btchain::rec_loop_free` passes since BT-recurse-loop (#1862: it
    /// follows a call back only through a return from its group). The
    /// L1/L2 program, whose `(?P>L2)` always takes a `0`, gets native code,
    /// which takes the attempts; so does the RFC 2822 mailbox pattern since
    /// BT-vars-calls (#1875): it has more variables than
    /// `vm::bt::PUSH_VARS`, but every frame it pushes rides on a call
    /// (`vm::bt::many_pushed_vars_x`). Both answer as without the JIT, the
    /// whole ovector, from every start of testinput1's subjects (hits and
    /// misses), through `pcre2_match` and `pcre2_jit_match`.
    #[cfg(not(miri))]
    #[test]
    fn recursion_loop_false_alarms_answer_as_no_jit() {
        use cg_pcre2::options::NO_JIT;
        // testinput1's block for each pattern, with its subjects.
        let tf = cg_pcre2_testdata::load(1).unwrap();
        let block = |head: &[u8]| -> (Vec<u8>, Vec<Vec<u8>>) {
            let b = tf
                .blocks
                .iter()
                .find(|b| matches!(&b.pattern, Ok(p) if p.starts_with(head)))
                .unwrap();
            let subjects = b
                .subjects
                .iter()
                .filter_map(|s| s.parsed.as_ref().ok())
                .filter(|l| l.modifiers.is_empty())
                .map(|l| l.encode(false).unwrap())
                .collect();
            (b.pattern.clone().unwrap(), subjects)
        };
        let (l12, l12_subjects) = block(br"(?P<L1>(?P<L2>0)|(?P>L2)(?P>L1))");
        let (mailbox, mailbox_subjects) = block(b"(?ix)(?(DEFINE)\n(?<addr_spec>");
        assert_eq!(
            (l12_subjects.len(), mailbox_subjects.len()),
            (3, 11),
            "testinput1's subjects"
        );
        for (p, subjects, want_native) in
            [(l12, l12_subjects, true), (mailbox, mailbox_subjects, true)]
        {
            let p = p.as_slice();
            let pat = String::from_utf8_lossy(&p[..p.len().min(24)]).into_owned();
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, 0);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in &subjects {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if want_native && maps_linear() {
                        assert_eq!(native, Some(true), "{pat}: native code");
                    } else {
                        assert_ne!(native, Some(true), "{pat}: native code");
                    }
                    let r0 = Regex::bt_runs() + Regex::bt_search_runs();
                    for s in &subjects {
                        for at in 0..=s.len() {
                            assert_eq!(
                                run_all(f, code, s, at, 0, 27),
                                run_all(pcre2_match_8, code, s, at, NO_JIT, 27),
                                "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    if native == Some(true) {
                        let runs = Regex::bt_runs() + Regex::bt_search_runs() - r0;
                        assert!(runs >= 1, "{pat}, {name}: native attempts: got = {runs}");
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A call inside a lookbehind into a group that calls again gets no
    /// native code (`btchain::rec_loop_free`; one into a group that makes
    /// no further call gets native code since BT-recurse-lb).
    #[cfg(not(miri))]
    #[test]
    fn a_lookbehind_call_that_calls_again_stays_on_the_vm() {
        use cg_pcre2::options::NO_JIT;
        let (p, s) = (br"(a(?2))(?<=b(?1))(c)".as_slice(), b"bacbac".as_slice());
        let pat = String::from_utf8_lossy(p);
        let code = compile_with(p, 0);
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, s, 0, 0);
            }
            assert_eq!(
                run(pcre2_match_8, code, s, 0, 0),
                run(pcre2_match_8, code, s, 0, NO_JIT),
                "{pat}: got = JIT, wanted = no JIT"
            );
            let native = crate::code::resolve(code.cast_const())
                .unwrap()
                .regex()
                .bt_native();
            assert_ne!(native, Some(true), "{pat}: native code");
            pcre2_code_free_8(code);
        }
    }

    /// A `\K` a call inside a lookaround reaches gets native code
    /// (BT-recurse-bsk), which answers as without the JIT from every
    /// start on both entry points: a match where the start the `\K` set
    /// lies within the start offset and the match's end, and
    /// `PCRE2_ERROR_BAD_BACKSLASH_K` (the VM's check, which the state model
    /// does not take) where it lies past the end, through a lookahead, or
    /// before the start offset, through a lookbehind: there the native
    /// attempt bails (`vm::bt::copy_match_cold`) and the VM answers.
    /// testinput2's two programs, with its subjects, and one through a
    /// lookbehind.
    #[cfg(not(miri))]
    #[test]
    fn a_backslash_k_through_a_call_bails_to_the_vm() {
        use cg_pcre2::options::NO_JIT;
        // (pattern, subjects, (subject, start) pairs the VM answers -75 at).
        #[allow(clippy::type_complexity)]
        let rows: [(&[u8], &[&[u8]], &[(&[u8], usize)]); 3] = [
            (
                br"(?=.{5}(?1))\d*(\K){0}",
                &[b"1234567890", b"abcdefgh"],
                &[(b"abcdefgh", 0)],
            ),
            (
                br"(?=.{10}(?1))x(\K){0}",
                &[b"x1234567890", b"x123"],
                &[(b"x1234567890", 0)],
            ),
            (br"(?<=(?1)..)x(\K){0}", &[b"abx", b"x"], &[(b"abx", 2)]),
        ];
        for (p, subjects, errs) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, 0);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in subjects {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let r0 = Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
                    for s in subjects {
                        for at in 0..=s.len() {
                            assert_eq!(
                                run(f, code, s, at, 0),
                                run(pcre2_match_8, code, s, at, NO_JIT),
                                "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    let b0 = Regex::bt_start_bails();
                    for (s, at) in errs {
                        assert_eq!(
                            run(f, code, s, *at, 0).0,
                            codes::ERROR_BAD_BACKSLASH_K,
                            "{pat}, {name} at {at}: the VM's answer"
                        );
                    }
                    let bails = Regex::bt_start_bails() - b0;
                    let runs =
                        Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0 - r0;
                    pcre2_code_free_8(code);
                    if !maps_linear() {
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native runs: got = {runs}, wanted >= 1"
                    );
                    assert!(
                        bails >= 1,
                        "{pat}, {name}: start bails: got = {bails}, wanted >= 1"
                    );
                }
            }
        }
    }

    /// Under `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK` a `\K` written inside a
    /// lookaround compiles and its program gets native code, and a match
    /// whose start the `\K` set past its end (through a lookahead) or
    /// before the start offset (through a lookbehind) is the answer: the
    /// VM's check (`Machine::check_start`) passes it under the option. The
    /// native attempt reports it, with no bail (`vm::bt::copy_match_cold`
    /// checks the start only without the option), on both entry points,
    /// as without the JIT.
    #[cfg(not(miri))]
    #[test]
    fn a_backslash_k_in_a_lookaround_under_bsk_stays_native() {
        use cg_pcre2::options::{EXTRA_ALLOW_LOOKAROUND_BSK as BSK, NO_JIT};
        // (pattern, subject, start offset, the match's start and end).
        #[allow(clippy::type_complexity)]
        let rows: [(&[u8], &[u8], usize, [usize; 2]); 4] = [
            (br"(?=ab\K)", b"ab", 0, [2, 0]),
            (br"x(?=ab\K)", b"xab", 0, [3, 1]),
            (br"(?<=\Ka)b", b"ab", 1, [0, 2]),
            (br"(?<=\Kab)c", b"abc", 2, [0, 3]),
        ];
        for (p, s, at, want) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_extra(p, 0, BSK);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        let _ = run(f, code, s, at, 0);
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let r0 = Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
                    let b0 = Regex::bt_start_bails();
                    let got = run(f, code, s, at, 0);
                    let bails = Regex::bt_start_bails() - b0;
                    let runs =
                        Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0 - r0;
                    assert_eq!(
                        got,
                        run(pcre2_match_8, code, s, at, NO_JIT),
                        "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                    );
                    assert_eq!(got, (1, want.to_vec()), "{pat}, {name} at {at}: the match");
                    pcre2_code_free_8(code);
                    if !maps_linear() {
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native runs: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(bails, 0, "{pat}, {name}: start bails");
                }
            }
        }
    }

    /// An unnamed `(*ACCEPT)` beside recursion (BT-accept-rec, #1771):
    /// outside every lookaround it gets native code, which takes the
    /// driver's attempts and ran, and answers as without the JIT (the
    /// whole ovector) from every start on both entry points, with no match
    /// flag and under `PCRE2_NOTEMPTY`, `PCRE2_NOTEMPTY_ATSTART` and
    /// `PCRE2_ENDANCHORED`: the census's seven programs, the accept reached
    /// at different call depths and outside every call, beside a verb.
    /// Inside a lookaround (the shapes of #239 and #864), or where the
    /// calls return through different groups' ends, it gets none and no
    /// native run is made.
    #[cfg(not(miri))]
    #[test]
    fn an_accept_in_a_call_s_code_takes_the_attempts() {
        use cg_pcre2::options::{ENDANCHORED, EXTENDED, NO_JIT, NOTEMPTY, NOTEMPTY_ATSTART};
        fn whole(
            f: MatchFn,
            code: *mut Code,
            s: &[u8],
            at: usize,
            options: u32,
        ) -> (i32, Vec<usize>) {
            // SAFETY: live code, a fresh match data block of twelve pairs
            // (each `PCRE2_UNSET` until a match sets it), a valid subject.
            unsafe {
                let md = pcre2_match_data_create_8(12, ptr::null_mut());
                let rc = f(code, s.as_ptr(), s.len(), at, options, md, ptr::null_mut());
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 24).to_vec();
                pcre2_match_data_free_8(md);
                (rc, ov)
            }
        }
        // (pattern, options, subjects, native code expected).
        #[allow(clippy::type_complexity)]
        let rows: [(&[u8], u32, &[&[u8]], bool); 16] = [
            (
                br"(?:(?1)|B)(A(*ACCEPT)XX|C)D",
                0,
                &[b"AAD ACD BAD BCD", b"BAX ACX ABC"],
                true,
            ),
            (br"(?1)(?:(b(*ACCEPT))){0}", 0, &[b"b xb", b"x"], true),
            (br"(?1)(?:(b(*ACCEPT))){0}c", 0, &[b"bc xbc", b"b"], true),
            (br"(?1)(?:((*ACCEPT))){0}c", 0, &[b"c c4", b"x"], true),
            (
                br"(?1)c(?(DEFINE)((*ACCEPT)b))",
                0,
                &[b"c c4 xc", b"b"],
                true,
            ),
            (
                br"^ (?(DEFINE) (..(*ACCEPT)|...) ) (?1)$",
                EXTENDED,
                &[b"abc", b"ab", b"a"],
                true,
            ),
            (
                br"(?1)#(?(DEFINE)(a(.(*ACCEPT).)b))",
                0,
                &[b"abc# ab# abcb#", b"a# x"],
                true,
            ),
            (
                br"^(a(?1)|b(*ACCEPT)c)x",
                0,
                &[b"aabx", b"aabcx", b"ab"],
                true,
            ),
            (
                br"^(a(?1)(*ACCEPT)z|b)y",
                0,
                &[b"aby", b"aabzy", b"aab"],
                true,
            ),
            (br"(?1)(?1)(x(*ACCEPT)y)", 0, &[b"xyxyxy xx", b"x"], true),
            (br"(?1)(*ACCEPT)z(a){0}", 0, &[b"a az ba", b"b"], true),
            (
                br"(a(*COMMIT)b(*ACCEPT)|c)(?1)",
                0,
                &[b"cab ccab", b"ca cc"],
                true,
            ),
            // Left to the VM.
            (br"(?1)(?=(b(*ACCEPT)))", 0, &[b"bb ab", b"a"], false),
            (
                br"(?=..(a(b(*ACCEPT))))(?2)",
                0,
                &[b"xxab ab", b"ba"],
                false,
            ),
            (br"(?=(a(*ACCEPT)b))(?1)c", 0, &[b"ac abc", b"b"], false),
            (br"(?1)(?2)(a(*ACCEPT)b)(c)", 0, &[b"ac abc", b"b"], false),
        ];
        for (p, opts, subjects, made) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, opts);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in subjects {
                            let _ = whole(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let r0 = Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
                    for o in [0, NOTEMPTY, NOTEMPTY_ATSTART, ENDANCHORED] {
                        // `pcre2_jit_match` drops `PCRE2_ENDANCHORED`, as
                        // upstream's (`PUBLIC_JIT_MATCH_OPTIONS`).
                        let wo = if name == "pcre2_jit_match" {
                            o & !ENDANCHORED
                        } else {
                            o
                        };
                        for s in subjects {
                            for at in 0..=s.len() {
                                let want = whole(pcre2_match_8, code, s, at, NO_JIT | wo);
                                assert_eq!(
                                    whole(f, code, s, at, o),
                                    want,
                                    "{pat}, {name} at {at} under {o:#x}: got = JIT, wanted = no JIT"
                                );
                            }
                        }
                    }
                    let runs =
                        Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0 - r0;
                    pcre2_code_free_8(code);
                    if !maps_linear() {
                        continue;
                    }
                    if made {
                        assert_eq!(native, Some(true), "{pat}: native code");
                        assert!(
                            runs >= 1,
                            "{pat}, {name}: native runs: got = {runs}, wanted >= 1"
                        );
                    } else {
                        assert_eq!(native, Some(false), "{pat}: native code");
                        assert_eq!(runs, 0, "{pat}, {name}: native runs");
                    }
                }
            }
        }
    }

    /// A recursion condition beside recursion (BT-cond-R, #1794): `(?(R)`,
    /// `(?(Rn)` and `(?(R&name)` (over one group and over a duplicated
    /// name's list) get native code outside UTF mode, which takes the
    /// driver's attempts and ran, and answers as without the JIT (the
    /// whole ovector) from every start on both entry points, with no match
    /// flag and under `PCRE2_NOTEMPTY`, `PCRE2_NOTEMPTY_ATSTART` and
    /// `PCRE2_ENDANCHORED`: six of the census's seven programs and each
    /// kind holding and not, and the review rows of #1818 (a condition
    /// evaluated again in a call re-entered after its return, inside a
    /// lookahead and an atomic group in a call, false with no "no" branch,
    /// `(?(R&name)` into the second group of a duplicated name, two groups
    /// calling each other), whose answers `expect` pins; and in UTF mode
    /// (BT-condR-u, #1972) four of them over subjects with characters of
    /// two, three and four units. Since BT-link S4 (#2255) the census's
    /// seventh, whose condition the run reaches again inside a repeat
    /// (`btchain::rec_end_once` refused it), gets native code too, and so
    /// do the rows whose condition backtracking can reach again in its own
    /// call level, behind a choice, a repeat or a call
    /// (`btchain::condr_reentry_free` refused them, #1823: two of the
    /// kinds and four review rows, and two more, a loop before a top-level
    /// condition and a call into a group with a repeat before one). One
    /// with no recursion and one whose call at the entry position may
    /// loop get none and no native run is made; those answer as without
    /// the JIT all the same.
    #[cfg(not(miri))]
    #[test]
    fn a_recursion_condition_s_code_takes_the_attempts() {
        use cg_pcre2::options::{
            DUPNAMES, ENDANCHORED, EXTENDED, NO_JIT, NOTEMPTY, NOTEMPTY_ATSTART, UTF,
        };
        fn whole(
            f: MatchFn,
            code: *mut Code,
            s: &[u8],
            at: usize,
            options: u32,
        ) -> (i32, Vec<usize>) {
            // SAFETY: live code, a fresh match data block of twelve pairs
            // (each `PCRE2_UNSET` until a match sets it), a valid subject.
            unsafe {
                let md = pcre2_match_data_create_8(12, ptr::null_mut());
                let rc = f(code, s.as_ptr(), s.len(), at, options, md, ptr::null_mut());
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 24).to_vec();
                pcre2_match_data_free_8(md);
                (rc, ov)
            }
        }
        // (pattern, options, subjects, native code expected).
        #[allow(clippy::type_complexity)]
        let rows: [(&[u8], u32, &[&[u8]], bool); 30] = [
            (
                br"((< (?: (?(R) \d++  | [^<>]*+) | (?2)) * >))",
                EXTENDED,
                &[b"<abc <123> hij>", b"<abc <def> hij> <abc<>"],
                true,
            ),
            (br"(?(R)a+|(?R)b)", 0, &[b"aaaab ab", b"b aa"], true),
            (br"(?(R)a+|((?R))b)", 0, &[b"aaaab xab", b"b"], true),
            (br"((?(R)a+|(?1)b))", 0, &[b"aaaab ab", b"ba"], true),
            (br"((?(R1)a+|(?1)b))", 0, &[b"aaaab ab", b"ba"], true),
            (
                br"(?(R)(Sat)urday|(?R(1)),\1)",
                0,
                &[b"Saturday,Sat", b"Saturday,Sun"],
                true,
            ),
            (br"(a(?(R1)b|c))(?1)", 0, &[b"acab acac", b"abab"], true),
            (
                br"(x(a(?(R1)b|c))y)?(?1)",
                0,
                &[b"xacyxacy xaby", b"ab"],
                true,
            ),
            (
                br"(?<A> a (?(R&A)b|c)) (?1)",
                EXTENDED,
                &[b"acab", b"acac"],
                true,
            ),
            (
                br"(?<A>a(?(R&A)b|c))(?<A>x)?(?1)",
                DUPNAMES,
                &[b"acab acxab", b"acac x"],
                true,
            ),
            (
                br"(a(?2)(?(R2)x|y))(b(?(R2)c|d))?(?1)",
                0,
                &[b"abdyabcy abcyabcy", b"aby"],
                true,
            ),
            (br"(?(R)x|a(?R)?b)", 0, &[b"axb aaxbb", b"ab aab"], true),
            // testinput2's two forms whose call target `(?R)` and `(?1)`
            // share, which had no chain map (BT-rec-shared, #1843).
            (
                br"((abc (?(R) (?(R1)1) (?(R2)2) X  |  (?1)  (?2)   (?R) )))",
                EXTENDED,
                &[b"abcabc1Xabc2XabcXabcabc", b"abcabc2X abcX"],
                true,
            ),
            (
                br"(?<A> (?'B' abc (?(R) (?(R&A)1) (?(R&B)2) X  |  (?1)  (?2)   (?R) )))",
                EXTENDED,
                &[b"abcabc1Xabc2XabcXabcabc", b"abcab"],
                true,
            ),
            // The shared target with `(?1)` open inside `(?R)` (#1846's
            // review); `expect` pins upstream's answers.
            (
                br"((?(R1)c|(?:a(?R)|(?1)d)))",
                0,
                &[b"acd ac", b"xacdx acacd", b"ac"],
                true,
            ),
            // Review rows (#1818), with the answers `expect` pins below.
            (
                br"(?(DEFINE)((?:ab|a)(?(R1)|z)))(?1)bc",
                0,
                &[b"abc", b"abbc xabc"],
                true,
            ),
            (
                br"(a(?=(?(R1)b|c))\w)(?1)",
                0,
                &[b"acab", b"abab acac"],
                true,
            ),
            (br"(a(?>(?(R1)b|c)))(?1)", 0, &[b"acab", b"acac abab"], true),
            (br"(a(?(R1)b))(?1)", 0, &[b"aab", b"aa abab"], true),
            (
                br"(?<A>x)?(?<A>a(?(R&A)b|c))(?2)",
                DUPNAMES,
                &[b"acab xacab", b"acac"],
                true,
            ),
            (
                br"(?<A>a(?(R&A)b|c))(?<A>x(?(R&A)y|z))?(?2)",
                DUPNAMES,
                &[b"acxzxy acxy", b"axzxy"],
                true,
            ),
            (
                br"^(?1)$(?(DEFINE)(a(?(R1)1|0)(?(R2)2|_)(?2)?)(b(?(R1)1|0)(?(R2)2|_)(?1)?))",
                0,
                &[b"a1_b02a1_", b"a1_b12"],
                true,
            ),
            // In UTF mode (BT-condR-u, #1972), with characters of two,
            // three and four units in the subjects.
            (
                br"(?(R)a+|(?R)b)",
                UTF,
                &[
                    b"aaaab ab",
                    "aa\u{e9}aab \u{20ac}ab".as_bytes(),
                    "b a\u{1f600}a ab\u{e9}".as_bytes(),
                ],
                true,
            ),
            (
                br"((?(R1)a+|(?1)b))",
                UTF,
                &[
                    "aaaab \u{e9}ab".as_bytes(),
                    "\u{1f600}ba a\u{20ac}ab".as_bytes(),
                ],
                true,
            ),
            (
                br"(?(R)(Sat)urday|(?R(1)),\1)",
                UTF,
                &[
                    "Saturday,Sat \u{e9}".as_bytes(),
                    "\u{20ac}Saturday,Sat Satur\u{1f600}day,Sat".as_bytes(),
                ],
                true,
            ),
            (
                br"(?<A> a (?(R&A)b|c)) (?1)",
                EXTENDED | UTF,
                &[
                    "acab \u{1f600}acac".as_bytes(),
                    "a\u{e9}cab ac\u{20ac}ab".as_bytes(),
                ],
                true,
            ),
            // Taken since BT-link S4 (#2255): a condition behind a loop
            // at level 0, and one behind a call into a group with a
            // repeat (`btchain::condr_reentry_free` refused both).
            (br"(?1)?(?:x)*(?(R)y|w)(q){0}", 0, &[b"xxxw", b"xxxy"], true),
            (br"(?1)(?(R)y|w)(x*)", 0, &[b"xxw", b"wx"], true),
            // Left to the VM.
            (br"(?(R)a|b)", 0, &[b"ab", b"x"], false),
            (br"(?:|(?0).)(?(R)|\z)", 0, &[b"abc", b""], false),
        ];
        for (p, opts, subjects, made) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, opts);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in subjects {
                            let _ = whole(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let r0 = Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
                    for o in [0, NOTEMPTY, NOTEMPTY_ATSTART, ENDANCHORED] {
                        // `pcre2_jit_match` drops `PCRE2_ENDANCHORED`, as
                        // upstream's (`PUBLIC_JIT_MATCH_OPTIONS`).
                        let wo = if name == "pcre2_jit_match" {
                            o & !ENDANCHORED
                        } else {
                            o
                        };
                        for s in subjects {
                            for at in 0..=s.len() {
                                // In UTF mode a start inside a character is
                                // `pcre2_match`'s error, which
                                // `pcre2_jit_match` does not check for, as
                                // upstream's (BT-condR-u's rows).
                                if opts & UTF != 0 && at < s.len() && s[at] & 0xc0 == 0x80 {
                                    continue;
                                }
                                let want = whole(pcre2_match_8, code, s, at, NO_JIT | wo);
                                assert_eq!(
                                    whole(f, code, s, at, o),
                                    want,
                                    "{pat}, {name} at {at} under {o:#x}: got = JIT, wanted = no JIT"
                                );
                            }
                        }
                    }
                    let runs =
                        Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0 - r0;
                    pcre2_code_free_8(code);
                    if !maps_linear() {
                        continue;
                    }
                    if made {
                        assert_eq!(native, Some(true), "{pat}: native code");
                        assert!(
                            runs >= 1,
                            "{pat}, {name}: native runs: got = {runs}, wanted >= 1"
                        );
                    } else {
                        assert_eq!(native, Some(false), "{pat}: native code");
                        assert_eq!(runs, 0, "{pat}, {name}: native runs");
                    }
                }
            }
        }
        // The review rows' answers, upstream 10.49's (its interpreter and
        // its JIT agree): the whole match from offset 0 on both entry
        // points, and the native attempt at every start answers (status 0
        // or 1) and never bails.
        #[allow(clippy::type_complexity)]
        let expect: [(&[u8], u32, &[u8], Option<(usize, usize)>); 16] = [
            // The nested shared-target row (#1846's review), upstream
            // libpcre2-8 10.49's answers (interpreter and JIT agree).
            (br"((?(R1)c|(?:a(?R)|(?1)d)))", 0, b"acd", Some((0, 3))),
            (br"((?(R1)c|(?:a(?R)|(?1)d)))", 0, b"ac", None),
            (br"((?(R1)c|(?:a(?R)|(?1)d)))", 0, b"xacdx", Some((1, 4))),
            (br"((?(R1)c|(?:a(?R)|(?1)d)))", 0, b"acacd", Some((2, 5))),
            // Upstream's testoutput2 (BT-rec-shared, #1843).
            (
                br"((abc (?(R) (?(R1)1) (?(R2)2) X  |  (?1)  (?2)   (?R) )))",
                EXTENDED,
                b"abcabc1Xabc2XabcXabcabc",
                Some((0, 17)),
            ),
            (
                br"(?<A> (?'B' abc (?(R) (?(R&A)1) (?(R&B)2) X  |  (?1)  (?2)   (?R) )))",
                EXTENDED,
                b"abcabc1Xabc2XabcXabcabc",
                Some((0, 17)),
            ),
            (
                br"(?(DEFINE)((?:ab|a)(?(R1)|z)))(?1)bc",
                0,
                b"abc",
                Some((0, 3)),
            ),
            (
                br"(?(DEFINE)((?:ab|a)(?(R1)|z)))(?1)bc",
                0,
                b"xabc",
                Some((1, 4)),
            ),
            (br"(a(?=(?(R1)b|c))\w)(?1)", 0, b"acab", Some((0, 4))),
            (br"(a(?>(?(R1)b|c)))(?1)", 0, b"acac", None),
            (br"(a(?(R1)b))(?1)", 0, b"aab", Some((0, 3))),
            (br"(a(?(R1)b))(?1)", 0, b"aa", None),
            (
                br"(?<A>x)?(?<A>a(?(R&A)b|c))(?2)",
                DUPNAMES,
                b"xacab",
                Some((0, 5)),
            ),
            (
                br"(?<A>a(?(R&A)b|c))(?<A>x(?(R&A)y|z))?(?2)",
                DUPNAMES,
                b"acxy",
                Some((0, 4)),
            ),
            (
                br"^(?1)$(?(DEFINE)(a(?(R1)1|0)(?(R2)2|_)(?2)?)(b(?(R1)1|0)(?(R2)2|_)(?1)?))",
                0,
                b"a1_b02a1_",
                Some((0, 9)),
            ),
            (
                br"^(?1)$(?(DEFINE)(a(?(R1)1|0)(?(R2)2|_)(?2)?)(b(?(R1)1|0)(?(R2)2|_)(?1)?))",
                0,
                b"a1_b12",
                None,
            ),
        ];
        for (p, opts, s, want) in expect {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, opts);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    let _ = whole(pcre2_match_8, code, s, 0, 0);
                }
                for f in [pcre2_match_8 as MatchFn, pcre2_jit_match_8 as MatchFn] {
                    let (rc, ov) = whole(f, code, s, 0, 0);
                    let got = (rc > 0).then(|| (ov[0], ov[1]));
                    assert_eq!(got, want, "{pat} on {:?}", String::from_utf8_lossy(s));
                    // Upstream 10.49: group 1 is the whole match there.
                    if p == br"((?(R1)c|(?:a(?R)|(?1)d)))" && want.is_some() {
                        assert_eq!((rc, ov[2], ov[3]), (2, ov[0], ov[1]), "{pat}: group 1");
                    }
                    if want.is_none() {
                        assert_eq!(rc, codes::ERROR_NOMATCH, "{pat}: rc");
                    }
                }
                let resolved = crate::code::resolve(code.cast_const()).unwrap();
                let re = resolved.regex();
                let made = rows.iter().any(|r| r.0 == p && r.3);
                if maps_linear() {
                    assert_eq!(re.bt_native(), Some(made), "{pat}: native code");
                }
                if maps_linear() && made {
                    for at in 0..=s.len() {
                        let (st, _) = re.bt_attempt_raw(s, at, u32::MAX).unwrap();
                        assert!(st <= 1, "{pat} at {at}: native attempt bailed ({st})");
                    }
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// Recursion outside UTF mode, with no verb (BT-recurse; beside atomic
    /// groups and group lookarounds since BT-recurse-cut, beside
    /// `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` since BT-recurse-v, and beside
    /// `(*THEN)` with no `ThenBranch` marker since its second slice), gets native
    /// code, which takes the driver's attempts (no native search, no lean
    /// entry), the native code ran, and answers as without the JIT, from
    /// every start.
    #[cfg(not(miri))]
    #[test]
    fn a_recursion_s_code_takes_the_attempts() {
        use cg_pcre2::options::NO_JIT;
        let hit: &[u8] = b"(a(b)c) aabb abcba xabcabc bbax";
        let miss: &[u8] = b"(a q";
        let rows: [&[u8]; 15] = [
            br"(a(?1)?b)",
            br"\((?:[^()]|(?R))*\)",
            br"((.)(?1)\2|.)a",
            br"(abc)(?1)",
            br"(b(?1)?|a)x",
            br"(a(?>b(?1)?)c)",
            br"\((?>[^()]+|(?R))*\)",
            br"(?=(?1)x)(a|b)\w",
            br"(?<=a)(b(?1)?)",
            // Beside `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)`
            // (BT-recurse-v).
            br"(a(*COMMIT)b|x(?1)y)",
            br"(a(*PRUNE)b|c)(?1)",
            br"(a(*SKIP)b|c)(?1)x",
            // Beside `(*THEN)` with no `ThenBranch` marker and no
            // lookaround around it (BT-recurse-v's second slice).
            br".*?(?1)c(?(DEFINE)(a(*THEN)b))",
            br"(?:(a(*THEN)b)){0}(?:(?1)c|ab)",
            br"(a(?1)?(*THEN)b)",
        ];
        for p in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, 0);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in [hit, miss] {
                            let _ = run(f, code, s, 0, 0);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, s0, l0) = (
                        Regex::bt_runs(),
                        Regex::bt_search_runs(),
                        Regex::bt_leans().0,
                    );
                    for s in [hit, miss] {
                        for at in 0..=s.len() {
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    let searches = Regex::bt_search_runs() - s0;
                    let leans = Regex::bt_leans().0 - l0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert_eq!(
                        searches, 0,
                        "{pat}, {name}: native searches: got = {searches}, wanted = 0"
                    );
                    assert_eq!(
                        leans, 0,
                        "{pat}, {name}: lean calls: got = {leans}, wanted = 0"
                    );
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A call inside a lookbehind into a group that makes no further call
    /// (BT-recurse-lb, `btchain::lb_leaf`) gets native code, which takes
    /// the driver's attempts, and answers as without the JIT from every
    /// start, the whole ovector included, through `pcre2_match` and
    /// `pcre2_jit_match`. Each row's subject holds a match, and a place
    /// where the lookbehind's call runs and fails; the negative
    /// lookbehind's also holds `ba` before an `a`, where the body (and its
    /// call) succeeds so the assertion fails.
    #[cfg(not(miri))]
    #[test]
    fn calls_inside_a_lookbehind_take_native_code() {
        use cg_pcre2::options::NO_JIT;
        let rows: [(&[u8], &[u8]); 5] = [
            (br"(a)(?<=b(?1))", b"aa xba bb ba"),
            (br"(?<=b(?1))(a)", b"ba bba baa x"),
            (br"(?<X>a)(?<=b(?&X))", b"ab aba xba"),
            (br"(?<=b(?1)|zzz)(a)", b"zza bxa baa zzza"),
            (br"(?<!b(?1))(a)", b"baa bbb baca cca"),
        ];
        for (p, s) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, 0);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        let _ = run(f, code, s, 0, 0);
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let r0 = Regex::bt_runs();
                    let mut matched = 0;
                    for at in 0..=s.len() {
                        let want = run(pcre2_match_8, code, s, at, NO_JIT);
                        let got = run(f, code, s, at, 0);
                        assert_eq!(
                            got, want,
                            "{pat}, {name} at {at}: got = JIT, wanted = no JIT"
                        );
                        if got.0 > 0 {
                            matched += 1;
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    assert!(
                        runs >= 1,
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    assert!(matched >= 1, "{pat}, {name}: no start matched");
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A caseless backreference in UTF mode (BT-ref-iU) gets native code,
    /// which takes the driver's attempts and bails to the VM at a group's
    /// unit at or above 0x80, or at a subject's unit at or above 0x80
    /// against `K`, `k`, `S` or `s`; any other ASCII group unit against a
    /// subject's unit at or above 0x80 is a mismatch the code backtracks on
    /// natively (#1440): every call from every start that begins a
    /// character, through `pcre2_match` and `pcre2_jit_match`, answers as
    /// with `PCRE2_NO_JIT`, over the Kelvin sign and the long s (whose
    /// caseless sets hold `k` and `s`), Latin-1 letters in two units, and
    /// under `PCRE2_MATCH_INVALID_UTF` malformed units. UCP and
    /// `(*CASELESS_RESTRICT)` get no native code, and answer as the VM;
    /// Turkish casing gets it through the wide view (BT-ref-tk, #2095).
    #[cfg(not(miri))]
    #[test]
    fn a_caseless_reference_in_utf_s_code_bails_at_wide_units() {
        use cg_pcre2::options::{CASELESS, MATCH_INVALID_UTF, NO_JIT, UCP, UTF};
        let subjects: [&[u8]; 7] = [
            b"Hello hELLO, the THE bat BAT",
            "kirk KIRK \u{212a}irk Kirk".as_bytes(),
            "less LE\u{17f}\u{17f} less".as_bytes(),
            "caf\u{e9} CAF\u{c9} caf\u{e9}".as_bytes(),
            "I i \u{130} \u{131} ii II".as_bytes(),
            b"abc ABC ab\xff ABC aBc",
            b"\xc3 \xc3 a\x80 A\x80 xx XX",
        ];
        let rows: [(&[u8], u32, bool); 12] = [
            (br"(\w+) \1", UTF | CASELESS, true),
            (br"(.)\1", UTF | CASELESS, true),
            (br"(.+) \1", UTF | CASELESS, true),
            (br"(\w+) \1", UTF | CASELESS | MATCH_INVALID_UTF, true),
            (br"(.) \1", UTF | CASELESS | MATCH_INVALID_UTF, true),
            (br"(*TURKISH_CASING)(.) \1", UTF | CASELESS, true),
            (br"(.)\1", UTF | UCP | CASELESS, false),
            (br"(*CASELESS_RESTRICT)(.)\1", UTF | CASELESS, false),
            // Turkish forms that stay on the VM past `utf_looks_x`: the
            // wide view declines under MATCH_INVALID_UTF (`wview_route`),
            // `refu_ascii_t_x` refuses UCP, `refw_bails_x` a body that
            // may bail, and a repeated reference stays a `Backref`.
            (
                br"(*TURKISH_CASING)(.) \1",
                UTF | CASELESS | MATCH_INVALID_UTF,
                false,
            ),
            (br"(*TURKISH_CASING)(.) \1", UTF | UCP | CASELESS, false),
            (br"(*TURKISH_CASING)(\w+)\s+\1", UTF | CASELESS, false),
            (br"(*TURKISH_CASING)(i)\1+", UTF | CASELESS, false),
        ];
        let (mut calls, mut bails) = (0, 0);
        for (p, o, native_ok) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, o);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    let warm = subjects[0];
                    for _ in 0..2 {
                        let _ = run(f, code, warm, 0, 0);
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    if native_ok {
                        assert_eq!(native, Some(true), "{pat}: native code");
                    } else {
                        assert_ne!(native, Some(true), "{pat}: no native code");
                    }
                    let (r0, b0) = (Regex::bt_runs(), Regex::bt_bail3s());
                    for s in subjects {
                        let valid = std::str::from_utf8(s).is_ok();
                        if !valid && o & MATCH_INVALID_UTF == 0 {
                            continue;
                        }
                        for at in 0..=s.len() {
                            if at < s.len() && valid && s[at] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} on {:?} at {at}: got = JIT, wanted = no JIT",
                                String::from_utf8_lossy(s)
                            );
                            calls += 1;
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    if native_ok {
                        assert!(
                            runs >= 1,
                            "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                        );
                        bails += Regex::bt_bail3s() - b0;
                    } else {
                        assert_eq!(runs, 0, "{pat}, {name}: native attempts");
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
        eprintln!("UTF caseless reference calls: {calls}, native bails: {bails}");
        assert!(
            !maps_linear() || (calls > 500 && bails > 20),
            "calls = {calls}, bails = {bails}"
        );
    }

    /// A program with an item no unit passes (BT-nounit, #1717): in UTF
    /// mode a caseless character above U+00FF, or a class whose every
    /// member is above U+00FF (one inside a negative lookahead too),
    /// outside it a class no character is in (`[^\S\W]`), is one the
    /// emitter takes. Outside UTF mode it gets native code, which fails
    /// that item on every unit. A UTF program with such an item gets
    /// none (`vm::bt::any_no_unit_x`, #1724), and the VM takes every call,
    /// since a native attempt that reached the item at a unit at or above
    /// 0x80 would bail and run again; so no call bails. A plain program whose
    /// wide items are caseless characters and caseless backreferences takes
    /// its wide view's code instead (BT-wide, BT-refu-wide, #1825), which
    /// compares the wide characters, so no call bails; with
    /// `(\x{10a}|a)b\1` and `(a\x{10a}b|ab)\1` too, whose ASCII items are
    /// narrow and fail, not bail, at a wide unit (BT-narrow, #1936;
    /// `btwide::wview_route`), and with a one-step lookahead whose body
    /// is such a character, `a(?!\x{42f})` and `(?=\x{42f})`, which the
    /// view takes as a lookahead group (K-look, #2195). Every call from
    /// every start
    /// that begins a character, through `pcre2_match` and
    /// `pcre2_jit_match`, answers as with `PCRE2_NO_JIT`, native attempts
    /// taken where there is code and none where there is not. The wide
    /// backreference's rows include one under `PCRE2_MATCH_UNSET_BACKREF`
    /// and a four-unit key (U+10400, U+10428), and every row also runs on
    /// malformed subjects under `PCRE2_NO_UTF_CHECK` from every start,
    /// against this library's VM (PCRE2 leaves those answers undefined).
    #[cfg(not(miri))]
    #[test]
    fn an_item_no_unit_passes_gets_native_code() {
        use cg_pcre2::options::{CASELESS, MATCH_UNSET_BACKREF, NO_JIT, NO_UTF_CHECK, UTF};
        let subjects: [&[u8]; 6] = [
            b"abab xy aXa ABab bXb xyxy ab axbaxb",
            "\u{23a}\u{23a}\u{23a}\u{2c65}\u{2c65}\u{2c65} \u{23a}\u{2c65}".as_bytes(),
            "\u{10a}\u{10b} a\u{10b}b ab \u{10a}\u{10a}".as_bytes(),
            "a\u{44f} a\u{42f} ab \u{42f}".as_bytes(),
            "x\u{100}y\u{100} xy \u{100}X \u{200}X aX".as_bytes(),
            "\u{10400}\u{10428} \u{10428}\u{10400} \u{10400}\u{10400}".as_bytes(),
        ];
        // Malformed subjects under `PCRE2_NO_UTF_CHECK` (a cut lead byte,
        // a stray continuation byte, 0xFF, a four-unit character cut
        // short), from every start: PCRE2 leaves the answer undefined, so
        // the check is that the code answers as this library's VM does.
        let malformed: [&[u8]; 3] = [
            b"\xc8\xba\xc8 \xc8\xba\x8a\xc8\xba\xe2\xb1\xa5 \xff\xc4\x8a\xc4\x8b",
            b"\xc4\x8a\xc4 \xc4\x8a\xc4\x8b\xc4\x8a\xc4\x8b\xc4",
            b"\xf0\x90\x90\x80\xf0\x90\x90 \xf0\x90\x90\x80\xf0\x90\x90\xa8\xf0",
        ];
        // The pattern, its options, and whether it gets native code.
        // `(?<=[\x{100}\x{200}])X` gets code with the lookbehind's guard
        // since BT-propl (#2093): its rows are
        // `a_property_in_a_guarded_lookbehind_gets_native_code`'s.
        let rows: [(&[u8], u32, bool); 11] = [
            (br"a(?!\x{42f})", UTF | CASELESS, true),
            (br"(a[^\S\W]?b)\1", 0, true),
            (
                "(\u{23a}\u{23a}\u{23a})\\1".as_bytes(),
                UTF | CASELESS,
                true,
            ),
            (
                "(\u{23a}\u{23a}\u{23a})?\\1".as_bytes(),
                UTF | CASELESS,
                true,
            ),
            (br"(\x{10a})\1", UTF | CASELESS, true),
            ("(?=\u{42f})".as_bytes(), UTF | CASELESS, true),
            (br"(a\x{10a}b|ab)\1", UTF | CASELESS, true),
            (br"x([\x{100}-\x{200}]?)y\1", UTF, false),
            (br"(\x{10a}|a)b\1", UTF | CASELESS, true),
            (
                "(\u{23a}\u{23a}\u{23a})?\\1".as_bytes(),
                UTF | CASELESS | MATCH_UNSET_BACKREF,
                true,
            ),
            (br"(\x{10400})\1", UTF | CASELESS, true),
        ];
        let (mut calls, mut bails, mut bad) = (0, 0, 0);
        for (p, o, made) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, o);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    let warm = subjects[0];
                    for _ in 0..2 {
                        let _ = run(f, code, warm, 0, 0);
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(made), "{pat}: native code");
                    let (r0, b0) = (Regex::bt_runs(), Regex::bt_bail3s());
                    for s in subjects {
                        for at in 0..=s.len() {
                            if at < s.len() && s[at] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} on {:?} at {at}: got = JIT, wanted = no JIT",
                                String::from_utf8_lossy(s)
                            );
                            calls += 1;
                        }
                    }
                    for s in malformed {
                        for at in 0..=s.len() {
                            let want = run(pcre2_match_8, code, s, at, NO_JIT | NO_UTF_CHECK);
                            assert_eq!(
                                run(f, code, s, at, NO_UTF_CHECK),
                                want,
                                "{pat}, {name} on {s:?} at {at}: got = JIT, wanted = no JIT"
                            );
                            bad += 1;
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    if made {
                        assert!(
                            runs >= 1,
                            "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                        );
                    } else {
                        assert_eq!(runs, 0, "{pat}, {name}: native attempts");
                    }
                    bails += Regex::bt_bail3s() - b0;
                    pcre2_code_free_8(code);
                }
            }
        }
        eprintln!("no-unit item calls: {calls} ({bad} malformed), native bails: {bails}");
        assert!(
            !maps_linear() || (calls > 500 && bails == 0),
            "calls = {calls}, bails = {bails}"
        );
    }

    /// A one-step lookahead's wide caseless body (K-look, #2195) keeps the
    /// VM's limits: in the view the lookahead is a group (a look mark
    /// pushed, then cut or backtracked onto), where the VM's one-step
    /// lookahead pushes nothing, so the native attempt's charges differ
    /// from the VM's. Under lowered match, depth and heap limits,
    /// `pcre2_match` and `pcre2_jit_match` answer as with `PCRE2_NO_JIT`,
    /// limit errors included, from every character start (the subjects
    /// hold wide characters, and `pcre2_jit_match` checks no start offset,
    /// as upstream's, so `keeps_the_vm_s_limits`'s every-byte sweep does
    /// not apply).
    #[cfg(not(miri))]
    #[test]
    fn a_wide_lookahead_body_keeps_the_vm_s_limits() {
        use crate::context::{pcre2_set_depth_limit_8, pcre2_set_heap_limit_8};
        use cg_pcre2::options::{CASELESS, NO_JIT, UTF};
        let pats: [&[u8]; 3] = [br"a(?!\x{42f})", br"(?=\x{42f})\w", br"(?!\x{2c65})x"];
        let mut subjects: Vec<Vec<u8>> = Vec::new();
        for n in [3, 12, 40] {
            subjects.push("a\u{42f}a\u{44f}ab".repeat(n).into_bytes());
            subjects.push("\u{42f}x\u{44f}w".repeat(n).into_bytes());
            subjects.push("\u{23a}x\u{2c65}xx".repeat(n).into_bytes());
            subjects.push("ab".repeat(n).into_bytes());
        }
        // (match limit, depth limit, heap limit in KiB, whether native
        // attempts must run): `u32::MAX` leaves a limit at its default.
        let limits: [(u32, u32, u32, bool); 9] = [
            (1, u32::MAX, u32::MAX, false),
            (3, u32::MAX, u32::MAX, false),
            (10, u32::MAX, u32::MAX, false),
            (100, u32::MAX, u32::MAX, false),
            (u32::MAX, 1, u32::MAX, false),
            (u32::MAX, 4, u32::MAX, false),
            (u32::MAX, u32::MAX, 0, false),
            (5_000, 5_000, u32::MAX, true),
            (100_000, 1_000, 1_000, true),
        ];
        let (mut calls, mut limited, mut native) = (0, 0, 0);
        for p in pats {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, UTF | CASELESS);
                // SAFETY: live objects until freed below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        let _ = run(f, code, &subjects[0], 0, 0);
                    }
                    let mapped = maps_linear();
                    if mapped {
                        let native_code = crate::code::resolve(code.cast_const())
                            .unwrap()
                            .regex()
                            .bt_native();
                        assert_eq!(native_code, Some(true), "{pat}: native code");
                    }
                    for (ml, dl, hl, must) in limits {
                        let mc = pcre2_match_context_create_8(ptr::null_mut());
                        if ml != u32::MAX {
                            pcre2_set_match_limit_8(mc, ml);
                        }
                        if dl != u32::MAX {
                            pcre2_set_depth_limit_8(mc, dl);
                        }
                        if hl != u32::MAX {
                            pcre2_set_heap_limit_8(mc, hl);
                        }
                        let r0 = Regex::bt_runs();
                        for s in &subjects {
                            for at in 0..=s.len() {
                                if at < s.len() && s[at] & 0xc0 == 0x80 {
                                    continue;
                                }
                                let want = run_in(pcre2_match_8, code, s, at, NO_JIT, mc);
                                let got = run_in(f, code, s, at, 0, mc);
                                assert_eq!(
                                    got,
                                    want,
                                    "{pat} on {:?} at {at}, {name}, limits {ml} {dl} {hl}: got = JIT, wanted = no JIT",
                                    String::from_utf8_lossy(s)
                                );
                                calls += 1;
                                limited += usize::from(
                                    want.0 == codes::ERROR_MATCHLIMIT
                                        || want.0 == codes::ERROR_DEPTHLIMIT
                                        || want.0 == codes::ERROR_HEAPLIMIT,
                                );
                            }
                        }
                        let runs = Regex::bt_runs() - r0;
                        native += runs;
                        if mapped && must {
                            assert!(
                                runs >= 1,
                                "{pat}, {name}, limits {ml} {dl} {hl}: native attempts: got = {runs}, wanted >= 1"
                            );
                        }
                        pcre2_match_context_free_8(mc);
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
        eprintln!("K-look limits: {calls} calls, {limited} limit errors, {native} native attempts");
        assert!(limited > 100, "limit errors: got = {limited}, wanted > 100");
    }

    /// A property or an item no unit passes inside a UTF lookbehind of one
    /// length, with no lookahead between (BT-propl, #2093), gets native
    /// code (`vm::bt::any_no_unit_x`, `behind_guarded_x`): the
    /// lookbehind's start bails at a unit at or above 0x80 among those it
    /// walks back over (the wide guard, BT-lbu-c), so the item reads only
    /// units below 0x80. A property inside a lookahead inside a
    /// lookbehind, or outside any lookaround (a greedy repeat's; a
    /// possessive repeat's is the wide view's, BT-propw S2b), keeps the
    /// VM. Every call
    /// from every start that begins a character, through `pcre2_match`
    /// and `pcre2_jit_match`, answers as with `PCRE2_NO_JIT`, on ASCII
    /// and wide subjects, and on malformed ones under `PCRE2_NO_UTF_CHECK`
    /// from every start against this library's VM; native attempts are
    /// taken where there is code, and the guard bails at the wide units.
    /// The same holds under `UTF | PCRE2_MATCH_INVALID_UTF` (the lazy
    /// cut), from every start of every subject, the malformed ones
    /// (`\xc8XYZ`, `A\xd9XYZ`, a cut four-unit character, stray
    /// continuation units) passed as they are.
    #[cfg(not(miri))]
    #[test]
    fn a_property_in_a_guarded_lookbehind_gets_native_code() {
        use cg_pcre2::options::{MATCH_INVALID_UTF, NO_JIT, NO_UTF_CHECK, UTF};
        let subjects: [&[u8]; 6] = [
            b"A3XYZ abc XYZ AXYZ A12XYZ 1XYZ XYZ aX bX",
            "A\u{663}XYZ \u{e9}XYZ \u{3b1}XYZ \u{663}XYZ".as_bytes(),
            "x\u{100}y\u{100} xy \u{100}X \u{200}X aX".as_bytes(),
            "\u{100}\u{200}\u{100}X \u{100}\u{100}X a\u{200}\u{100}X abcX".as_bytes(),
            "\u{10400}XYZ \u{2c65}X \u{1f600}X".as_bytes(),
            b"9X 99X a9X aaX XYZXYZ",
        ];
        let malformed: [&[u8]; 3] = [
            b"\xc8XYZ \x8aXYZ A\xd9XYZ \xffX",
            b"\xc4\x80\xc8X \xc4X \xc8\x80\xc4\x80X",
            b"\xf0\x90\x90XYZ \xe2\xb1X \x80\x80\x80X",
        ];
        // The pattern and whether it gets native code.
        let rows: [(&[u8], bool); 10] = [
            (br"(?<=A\p{Nd})XYZ", true),
            (br"(?<!\pL)XYZ", true),
            (br"(?<=[\x{100}\x{200}])X", true),
            (br"(?<=[\x{100}\x{200}]{3})X", true),
            (br"(?<=\pL|\pL\pL)X", true),
            (br"(?<!\p{Nd}{2})X", true),
            (br"(?<=a(?=\pL))X", false),
            (br"(?<=(?=\pL)a)X", false),
            (br"(?=\pL)X", false),
            (br"(.)\p{Nd}*\1", false),
        ];
        // Per mode: calls on valid subjects, calls on malformed ones,
        // native attempts, native bails.
        let mut tally = [[0u32; 4]; 2];
        for (m, o) in [UTF, UTF | MATCH_INVALID_UTF].into_iter().enumerate() {
            let invalid = o & MATCH_INVALID_UTF != 0;
            // Malformed subjects run under `PCRE2_NO_UTF_CHECK` in UTF mode
            // (PCRE2 leaves the answer undefined; the check is this
            // library's VM) and as they are under `PCRE2_MATCH_INVALID_UTF`.
            let bad_opts = if invalid { 0 } else { NO_UTF_CHECK };
            for (p, made) in rows {
                let pat = String::from_utf8_lossy(p);
                for (name, f) in [
                    ("pcre2_match", pcre2_match_8 as MatchFn),
                    ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
                ] {
                    let code = compile_with(p, o);
                    // SAFETY: live code until the free below.
                    unsafe {
                        assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                        for _ in 0..2 {
                            let _ = run(f, code, subjects[0], 0, 0);
                        }
                        let native = crate::code::resolve(code.cast_const())
                            .unwrap()
                            .regex()
                            .bt_native();
                        if !maps_linear() {
                            pcre2_code_free_8(code);
                            continue;
                        }
                        assert_eq!(native, Some(made), "{pat} ({o:#x}): native code");
                        let (r0, b0) = (Regex::bt_runs(), Regex::bt_bail3s());
                        for s in subjects {
                            for at in 0..=s.len() {
                                // Every start under `PCRE2_MATCH_INVALID_UTF`;
                                // the starts that begin a character otherwise.
                                if !invalid && at < s.len() && s[at] & 0xc0 == 0x80 {
                                    continue;
                                }
                                let want = run(pcre2_match_8, code, s, at, NO_JIT);
                                assert_eq!(
                                    run(f, code, s, at, 0),
                                    want,
                                    "{pat} ({o:#x}), {name} on {:?} at {at}: got = JIT, wanted = no JIT",
                                    String::from_utf8_lossy(s)
                                );
                                tally[m][0] += 1;
                            }
                        }
                        for s in malformed {
                            for at in 0..=s.len() {
                                let want = run(pcre2_match_8, code, s, at, NO_JIT | bad_opts);
                                assert_eq!(
                                    run(f, code, s, at, bad_opts),
                                    want,
                                    "{pat} ({o:#x}), {name} on {s:?} at {at}: got = JIT, wanted = no JIT"
                                );
                                tally[m][1] += 1;
                            }
                        }
                        let runs = Regex::bt_runs() - r0;
                        if made {
                            assert!(
                                runs >= 1,
                                "{pat} ({o:#x}), {name}: native attempts: got = {runs}, wanted >= 1"
                            );
                            tally[m][2] += runs;
                            tally[m][3] += Regex::bt_bail3s() - b0;
                        } else {
                            assert_eq!(runs, 0, "{pat} ({o:#x}), {name}: native attempts");
                        }
                        pcre2_code_free_8(code);
                    }
                }
            }
        }
        eprintln!(
            "guarded lookbehind (valid, malformed, native attempts, bails): UTF {:?}, UTF | MATCH_INVALID_UTF {:?}",
            tally[0], tally[1]
        );
        assert!(
            !maps_linear() || tally.iter().all(|t| t[0] > 1000 && t[1] > 300 && t[3] > 0),
            "tally = {tally:?}"
        );
    }

    /// A greedy repeat of a wide literal beside the wide view's
    /// backreference or a condition (BT-rep-lit-2a, #2018) gets native
    /// code through the shipped route (`vm::bt::make`): the view holds the
    /// repeat's code (`btreplit::rlit_insns`, no bail compare), so every
    /// call from every start that begins a character, through
    /// `pcre2_match` and `pcre2_jit_match`, answers as with
    /// `PCRE2_NO_JIT`, native attempts taken, under Turkish casing too
    /// (`I`, `i`, U+0130 and U+0131 in a `(.)` group's place). A lazy
    /// repeat, and a repeat of a caseless wide character (a
    /// `CharCaseless`), keep the VM.
    #[cfg(not(miri))]
    #[test]
    fn a_wide_literal_repeat_beside_a_wide_reference_gets_native_code() {
        use cg_pcre2::options::{CASELESS, NO_JIT, UTF};
        let euros = "\u{20ac}".repeat(40);
        let subjects: [Vec<u8>; 6] = [
            format!("\u{10a}{euros}\u{10b} \u{10a}{euros}x").into_bytes(),
            // Turkish rows: `I`, `i`, U+0130 and U+0131 in the group's
            // place against each other in the backreference's.
            "I\u{20ac}\u{20ac}\u{131} i\u{20ac}\u{130} \u{130}\u{20ac}i \u{131}\u{20ac}I I\u{20ac}i i\u{20ac}I"
                .as_bytes()
                .to_vec(),
            "\u{130}\u{20ac}\u{131} \u{131}\u{20ac}\u{130} I\u{20ac}\u{130} i\u{20ac}\u{131} II ii \u{130}\u{130} \u{131}\u{131} Ii"
                .as_bytes()
                .to_vec(),
            "\u{10a}\u{20ac}\u{20ac}\u{10a} \u{10a}\u{10b} \u{10a}\u{20ac}z bz \u{10a}z"
                .as_bytes()
                .to_vec(),
            "a\u{10a}\u{20ad}\u{10a} \u{10b}\u{20ac}\u{10b} \u{20ac}\u{10a}\u{20ac}\u{10a}"
                .as_bytes()
                .to_vec(),
            b"abc xyz bz z".to_vec(),
        ];
        // The pattern, its options, and whether it gets native code.
        let rows: [(&[u8], u32, bool); 7] = [
            (br"(\x{10a})(?-i:\x{20ac}*)\1", UTF | CASELESS, true),
            // Beside the Turkish compare (BT-ref-tk, #2095).
            (
                br"(*TURKISH_CASING)(\x{10a})(?-i:\x{20ac}*)\1",
                UTF | CASELESS,
                true,
            ),
            (
                br"(*TURKISH_CASING)(.)(?-i:\x{20ac}*)\1",
                UTF | CASELESS,
                true,
            ),
            (br"(\x{10a})?(?(1)(?-i:\x{20ac}*)|b)z", UTF | CASELESS, true),
            (br"(?i:(\x{10a}))?(?(1)\x{20ac}*|b)z", UTF, true),
            (br"(\x{10a})(?-i:\x{20ac}*?)\1", UTF | CASELESS, false),
            (br"(\x{10a})\x{20ac}*\1", UTF | CASELESS, false),
        ];
        let mut calls = 0;
        for (p, o, made) in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, o);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    let r0 = Regex::bt_runs();
                    for s in &subjects {
                        for at in 0..=s.len() {
                            if at < s.len() && s[at] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} on {:?} at {at}: got = JIT, wanted = no JIT",
                                String::from_utf8_lossy(s)
                            );
                            calls += 1;
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    // Asked after the calls: the code is made at the first
                    // attempt the driver gives it, which for the
                    // conditions is past the warm-up calls.
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    assert_eq!(native, Some(made), "{pat}, {name}: native code");
                    if made {
                        assert!(
                            runs >= 1,
                            "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                        );
                    } else {
                        assert_eq!(runs, 0, "{pat}, {name}: native attempts");
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
        eprintln!("BT-rep-lit-2a calls: {calls}");
        assert!(!maps_linear() || calls > 500, "calls = {calls}");
    }

    /// A UTF program with a condition on the capture state, a counted
    /// group's test or an empty-iteration check (BT-u-cv, #1727) gets
    /// native code with the bail class, which takes the driver's attempts:
    /// every call from every start that begins a character, through
    /// `pcre2_match` and `pcre2_jit_match`, answers as with
    /// `PCRE2_NO_JIT`, native attempts taken, and each attempt that reads
    /// a unit at or above 0x80 bails to the VM. An attempt at a start whose
    /// unit is at or above 0x80 is the VM's (`vm::bt::native_attempt`), so
    /// `(\x{123})X...` runs no native attempt.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_condition_or_count_gets_native_code() {
        use cg_pcre2::options::{CASELESS, NO_JIT, UTF};
        let subjects: [&[u8]; 8] = [
            b"YXYYb YXYYYYYb xYXYYYb YXYb",
            "\u{23a}\u{23a}\u{23a}\u{23a} ab".as_bytes(),
            "\u{123}X\u{123}\u{123}b YX".as_bytes(),
            b"xxxxabcaaa abc ababab xyxyxy abABabx",
            "ab\u{e9}ab\u{e9}ab abd cd a\u{100}d".as_bytes(),
            "ababe abcde cdcdcde abe \u{100}cd ababd ab\u{100}cd".as_bytes(),
            "kkkk\u{212a}k ab\u{20ac}ab\u{20ac}ab ab\u{1f600}ab\u{1f600}ab".as_bytes(),
            "abdd cdd acdd abd\u{e9} cdd\u{e9}".as_bytes(),
        ];
        let rows: [(&[u8], u32); 15] = [
            (br"^(\x{23a})\1*(.)", UTF | CASELESS),
            (br"^(\x{23a})\1*(....)", UTF | CASELESS),
            (br"(Y)X\1{2,4}b", UTF),
            (br"(Y)X\1{2,4}?b", UTF),
            (br"(\x{123})X\1{2,4}b", UTF),
            (br"(\x{123})X\1{2,4}?b", UTF),
            (br"(a)bc\1*", UTF),
            (br"(..)\1{2,}", UTF),
            (br"(..)\1{2,}", UTF | CASELESS),
            (br"(..)\1{2,}?x", UTF | CASELESS),
            (br"(a)?(?(1)b|c)d", UTF),
            (br"(a)?(?(1)\x{100}|c)d", UTF),
            (br"(?:ab|cd){2,3}e", UTF),
            (br"(?:\x{100}c|ab){1,3}d", UTF),
            (br"(a)?(?(1)b|c)(.)\2", UTF),
        ];
        let (mut calls, mut bails, mut made) = (0, 0, 0);
        for (k, (p, o)) in rows.into_iter().enumerate() {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, o);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        let _ = run(f, code, subjects[0], 0, 0);
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    // The census's rows run on the VM; four of the others
                    // the linear engine takes (no VM program, `None`), but
                    // not the last, whose condition is followed by a
                    // backreference. The first two lead with a caseless
                    // U+023A, which no unit passes, so `vm::bt::make`
                    // builds them no code (BT-nounit, `any_no_unit_x`).
                    assert!(
                        native == Some(true)
                            || (native.is_none() && (10..14).contains(&k))
                            || (native == Some(false) && k < 2),
                        "{pat}: native code: {native:?}"
                    );
                    let (r0, b0) = (Regex::bt_runs(), Regex::bt_bail3s());
                    for s in subjects {
                        for at in 0..=s.len() {
                            if at < s.len() && s[at] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} on {:?} at {at}: got = JIT, wanted = no JIT",
                                String::from_utf8_lossy(s)
                            );
                            calls += 1;
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    if native == Some(true) && (k == 4 || k == 5) {
                        // Every start a match of `\x{123}` can begin is at a
                        // unit at or above 0x80, which the VM takes
                        // (`vm::bt::native_attempt`'s route, #1727), and the
                        // skip leaves the others to it too.
                        made += 1;
                        assert_eq!(runs, 0, "{pat}, {name}: native attempts at a wide start");
                    } else if native == Some(true) {
                        made += 1;
                        assert!(
                            runs >= 1,
                            "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                        );
                    }
                    bails += Regex::bt_bail3s() - b0;
                    pcre2_code_free_8(code);
                }
            }
        }
        eprintln!(
            "UTF condition and count calls: {calls}, native bails: {bails}, with code: {made}"
        );
        assert!(
            !maps_linear() || (calls > 1000 && bails > 20 && made >= 18),
            "calls = {calls}, bails = {bails}, made = {made}"
        );
    }

    /// A UTF program with recursion (BT-u-rec, #1727's second slice) gets
    /// native code with the bail class, which takes the driver's attempts:
    /// testinput4's `^(?'אABC'...)(?&אABC)(?P=אABC)` and
    /// `^(?'אABC'...)(?&אABC)` and a few more. Every call from every start
    /// that begins a character, through `pcre2_match` and
    /// `pcre2_jit_match`, answers as with `PCRE2_NO_JIT`, native attempts
    /// taken, and each attempt that reads a unit at or above 0x80 bails to
    /// the VM.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_recursion_gets_native_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let subjects: [&[u8]; 9] = [
            b"123123123456 abcabc aabb abcba",
            b"abac aaabbb ababd 12312",
            "12\u{e9}12\u{e9}12\u{e9} 123123".as_bytes(),
            "\u{e9}1x\u{e9}1x 123\u{e9}12".as_bytes(),
            "a\u{100}bb \u{100}b ab\u{e9}ba".as_bytes(),
            "aabc aa\u{e9}c abAbaB acac xabab".as_bytes(),
            "cababdcabababd cab\u{e9}bd abab".as_bytes(),
            b"aabc",
            b"",
        ];
        // Review round 1: a returned call re-entered by backtracking, and
        // a one-step lookahead, a caseless backreference, a condition and
        // a counted group beside a call.
        let rows: [&[u8]; 12] = [
            "^(?'\u{5d0}ABC'...)(?&\u{5d0}ABC)(?P=\u{5d0}ABC)".as_bytes(),
            "^(?'\u{5d0}ABC'...)(?&\u{5d0}ABC)".as_bytes(),
            br"^(a.)(?1)",
            br"(a(?1)?b)",
            br"(\x{100}(?1)?b)",
            br"^((.)(?1)\2|.)$",
            br"^(a|ab)(?1)c",
            br"^(a|a.)(?1)c",
            br"(a(?=b)b)(?1)",
            br"(?i)(a.)(?1)\1",
            br"(x)?(a(?(1)b|c))(?2)",
            br"(c(?:ab){2,3}d)(?1)",
        ];
        let (mut calls, mut bails, mut made) = (0, 0, 0);
        for p in rows {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, UTF);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    // Every subject: one without the pattern's required
                    // unit is turned away before either engine (#1882).
                    for s in subjects {
                        let _ = run(f, code, s, 0, 0);
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, b0) = (Regex::bt_runs(), Regex::bt_bail3s());
                    for s in subjects {
                        for at in 0..=s.len() {
                            if at < s.len() && s[at] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} on {:?} at {at}: got = JIT, wanted = no JIT",
                                String::from_utf8_lossy(s)
                            );
                            calls += 1;
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    made += 1;
                    // Every start a match of `\x{100}` can begin is at a
                    // unit at or above 0x80, which the VM takes
                    // (`vm::bt::native_attempt`'s route), and the skip
                    // leaves the others to it too.
                    assert!(
                        runs >= 1 || p == br"(\x{100}(?1)?b)",
                        "{pat}, {name}: native attempts: got = {runs}, wanted >= 1"
                    );
                    bails += Regex::bt_bail3s() - b0;
                    pcre2_code_free_8(code);
                }
            }
        }
        eprintln!("UTF recursion calls: {calls}, native bails: {bails}, with code: {made}");
        assert!(
            !maps_linear() || (calls > 500 && bails >= 1 && made == 24),
            "calls = {calls}, bails = {bails}, made = {made}"
        );
    }

    /// A UTF program with recursion (BT-u-rec) under
    /// `PCRE2_MATCH_INVALID_UTF`, on subjects with an invalid byte before
    /// an ASCII tail: every call from every start, through `pcre2_match`
    /// and `pcre2_jit_match`, answers as with `PCRE2_NO_JIT`.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_recursion_under_match_invalid_utf_answers_as_the_vm() {
        use cg_pcre2::options::{MATCH_INVALID_UTF, NO_JIT, UTF};
        let subjects: [&[u8]; 4] = [
            b"\xffaabb ab",
            b"aabb\xff ab",
            b"\xc3aabb",
            b"\xff\xfe abab aabb",
        ];
        let mut calls = 0;
        for p in [&br"(a(?1)?b)"[..], br"^(a|ab)(?1)c", br"(a.)(?1)"] {
            let pat = String::from_utf8_lossy(p);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let code = compile_with(p, UTF | MATCH_INVALID_UTF);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        let _ = run(f, code, b"aabb", 0, 0);
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let r0 = Regex::bt_runs();
                    for s in subjects {
                        for at in 0..=s.len() {
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{pat}, {name} on {s:?} at {at}: got = JIT, wanted = no JIT"
                            );
                            calls += 1;
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    eprintln!("{pat}, {name}: native {native:?}, native attempts {runs}");
                    if maps_linear() {
                        assert!(
                            native == Some(true) && runs >= 1,
                            "{pat}, {name}: native {native:?}, {runs} native attempts"
                        );
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
        assert!(calls > 100, "calls = {calls}");
    }

    /// The profile of a UTF program with a counted group (BT-u-cv,
    /// `vm::bt::note_wide`): while it counts, a call at an ASCII start runs
    /// native code; once more than one in eight of its first 64 attempts
    /// were at a start whose unit is at or above 0x80, the program's calls
    /// leave the code (no native attempt), answering as with `PCRE2_NO_JIT`.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_count_led_by_wide_starts_leaves_its_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        if !maps_linear() {
            return;
        }
        let code = compile_with(br"(..)\1{2,}", UTF);
        let wide = "\u{e9}a\u{e9}a\u{e9}a xy".as_bytes();
        let ascii: &[u8] = b"ababab xy";
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, ascii, 0, 0);
            }
            let r0 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, ascii, 0, 0),
                run(pcre2_match_8, code, ascii, 0, NO_JIT)
            );
            assert!(
                Regex::bt_runs() > r0,
                "an ASCII start runs native code while profiling"
            );
            for _ in 0..64 {
                assert_eq!(
                    run(pcre2_match_8, code, wide, 0, 0),
                    run(pcre2_match_8, code, wide, 0, NO_JIT)
                );
            }
            let r1 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, ascii, 0, 0),
                run(pcre2_match_8, code, ascii, 0, NO_JIT)
            );
            assert_eq!(Regex::bt_runs(), r1, "the profile turned the code off");
            pcre2_code_free_8(code);
        }
    }

    /// The profile decides again on each window of 64 attempts and counts
    /// a native bail (status 3) as a wide attempt (`vm::bt::note_wide`):
    /// a UTF counted group whose first window starts at ASCII units and
    /// runs native code keeps its code; later calls whose ASCII starts
    /// bail at a wide unit (`a` of `aéaéaé`) turn it off, and a call at an
    /// ASCII start then runs none. Every answer is `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_count_whose_ascii_starts_bail_leaves_its_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        if !maps_linear() {
            return;
        }
        let code = compile_with(br"(..)\1{2,}", UTF);
        // 100 ASCII starts and no match: more than one window, no bail.
        let warm = b"abcdefghij".repeat(10);
        let bails: &[u8] = "a\u{e9}a\u{e9}a\u{e9} xy".as_bytes();
        let ascii: &[u8] = b"ababab xy";
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                assert_eq!(
                    run(pcre2_match_8, code, &warm, 0, 0),
                    run(pcre2_match_8, code, &warm, 0, NO_JIT)
                );
            }
            let r0 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, ascii, 0, 0),
                run(pcre2_match_8, code, ascii, 0, NO_JIT)
            );
            assert!(Regex::bt_runs() > r0, "the first windows kept the code");
            let b0 = Regex::bt_bail3s();
            for _ in 0..64 {
                assert_eq!(
                    run(pcre2_match_8, code, bails, 0, 0),
                    run(pcre2_match_8, code, bails, 0, NO_JIT)
                );
            }
            assert!(Regex::bt_bail3s() > b0, "an ASCII start bailed");
            let r1 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, ascii, 0, 0),
                run(pcre2_match_8, code, ascii, 0, NO_JIT)
            );
            assert_eq!(Regex::bt_runs(), r1, "the profile turned the code off");
            pcre2_code_free_8(code);
        }
    }

    /// The profile of a UTF program of the plain route (BT-atomic-u,
    /// `vm::bt::note_wide`, #1945) counts native runs from a bail (status
    /// 3) on, wide when they bailed: runs at ASCII words keep the code;
    /// then calls over words that each end in `é`, where every attempt
    /// bails past its start, turn it off once more than half of a window
    /// bailed, and a call over ASCII words then runs none. Every answer is
    /// `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_plain_program_whose_runs_bail_leaves_its_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        if !maps_linear() {
            return;
        }
        let code = compile_with(br"(?>[a-z]+) ", UTF);
        let ascii: &[u8] = b"abc de ";
        let bails = "abcd\u{e9} ".repeat(100);
        let bails = bails.as_bytes();
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, ascii, 0, 0);
            }
            // More than a window's runs, none of them a bail.
            let r0 = Regex::bt_runs();
            for at in 0..1200 {
                let at = at % 4;
                assert_eq!(
                    run(pcre2_match_8, code, ascii, at, 0),
                    run(pcre2_match_8, code, ascii, at, NO_JIT)
                );
            }
            assert!(
                Regex::bt_runs() > r0 + 1024,
                "the first windows kept the code"
            );
            let b0 = Regex::bt_bail3s();
            for _ in 0..4 {
                assert_eq!(
                    run(pcre2_match_8, code, bails, 0, 0),
                    run(pcre2_match_8, code, bails, 0, NO_JIT)
                );
            }
            assert!(Regex::bt_bail3s() > b0 + 512, "the attempts bailed");
            let r1 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, ascii, 0, 0),
                run(pcre2_match_8, code, ascii, 0, NO_JIT)
            );
            assert_eq!(Regex::bt_runs(), r1, "the profile turned the code off");
            pcre2_code_free_8(code);
        }
    }

    /// The plain route's profile also counts a UTF memo program
    /// (`prog.memo_plan().points() != 0` in `vm::bt::attempt_in`; its
    /// attempts run through `native_memo`, #1945): an ASCII call runs
    /// native code; calls over subjects where every attempt bails at a
    /// wide unit turn it off, and an ASCII call then runs none (without
    /// the memo arm the code stays on: 6400 bails over the 16 calls). Every
    /// answer is `PCRE2_NO_JIT`'s. (The pattern's tail keeps the compile
    /// cache from sharing its profile with other tests' programs.)
    #[cfg(not(miri))]
    #[test]
    fn a_utf_memo_program_whose_runs_bail_leaves_its_code() {
        use cg_pcre2::options::{CG_PCRE2_EXTRA_NO_LINEAR, NO_JIT, UTF};
        if !maps_linear() {
            return;
        }
        let code = compile_extra(br"(a+|b+)*c1945", UTF, CG_PCRE2_EXTRA_NO_LINEAR);
        // The required `c1945` sits past a space, so no call matches and
        // the prefilter lets each through.
        let ascii: &[u8] = b"abab c1945";
        let bails = format!("{} c1945", "abab\u{e9}".repeat(100));
        let bails = bails.as_bytes();
        // SAFETY: live code until the free below.
        unsafe {
            let subs = vec![ascii.to_vec(), bails.to_vec()];
            assert!(memo_points(code, &subs), "memo points");
            assert_eq!(make_bt(code, &subs), Some(true), "native code");
            // An ASCII call runs native code.
            let r0 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, ascii, 0, 0),
                run(pcre2_match_8, code, ascii, 0, NO_JIT)
            );
            eprintln!("memo ascii: {} runs", Regex::bt_runs() - r0);
            assert!(Regex::bt_runs() > r0, "an ASCII call ran native code");
            // About 100 bails a call, until the profile decides.
            let b0 = Regex::bt_bail3s();
            for _ in 0..16 {
                assert_eq!(
                    run(pcre2_match_8, code, bails, 0, 0),
                    run(pcre2_match_8, code, bails, 0, NO_JIT)
                );
            }
            eprintln!("memo bails: {}", Regex::bt_bail3s() - b0);
            assert!(Regex::bt_bail3s() > b0 + 200, "the attempts bailed");
            let r1 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, ascii, 0, 0),
                run(pcre2_match_8, code, ascii, 0, NO_JIT)
            );
            assert_eq!(Regex::bt_runs(), r1, "the profile turned the code off");
            pcre2_code_free_8(code);
        }
    }

    /// The same profile keeps the code where fewer than half of the runs
    /// bail (#1945): one word in ten ending in `é` bails at each start
    /// inside it, about one run in three, and the code still gains there.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_plain_program_whose_runs_bail_a_third_keeps_its_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        if !maps_linear() {
            return;
        }
        let code = compile_with(br"(?>[a-z]+) ", UTF);
        let mut text = "abcd ".repeat(9);
        text.push_str("abcd\u{e9} ");
        let subject = text.repeat(40);
        let subject = subject.as_bytes();
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, b"abc ", 0, 0);
            }
            let b0 = Regex::bt_bail3s();
            for _ in 0..8 {
                let mut at = 0;
                while at <= subject.len() {
                    let got = run(pcre2_match_8, code, subject, at, 0);
                    assert_eq!(got, run(pcre2_match_8, code, subject, at, NO_JIT));
                    match got.1.get(1) {
                        Some(&end) if got.0 > 0 && end > at => at = end,
                        _ => break,
                    }
                }
            }
            assert!(Regex::bt_bail3s() > b0 + 1024, "the attempts bailed");
            let r1 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, b"abc ", 0, 0),
                run(pcre2_match_8, code, b"abc ", 0, NO_JIT)
            );
            assert!(Regex::bt_runs() > r1, "the profile kept the code");
            pcre2_code_free_8(code);
        }
    }

    /// The plain-route profile (#1945) leaves alone a UTF program that
    /// takes the native search (BT-F, no lookaround, atomic group or
    /// memoization): its searches are not counted, and the attempt after a
    /// search bailed bails again, so counting those alone would turn the
    /// code off after a window of wide characters in any subject. ASCII
    /// words with one wide character about every 250 units, over calls
    /// that read more than 1024 of them: later calls still search
    /// natively. Every answer is `PCRE2_NO_JIT`'s.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_search_program_with_sparse_wide_units_keeps_its_code() {
        use cg_pcre2::options::{NO_JIT, UTF};
        if !maps_linear() {
            return;
        }
        let mut seg = "abc def ghi ".repeat(20);
        seg.push_str("j\u{e9}k ");
        let subject = seg.repeat(40);
        let subject = subject.as_bytes();
        for p in [&br"(\w+) \1"[..], br"\b(\w+)\s+\1\b"] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let b0 = Regex::bt_bail3s();
                for _ in 0..40 {
                    assert_eq!(
                        run(pcre2_match_8, code, subject, 0, 0),
                        run(pcre2_match_8, code, subject, 0, NO_JIT),
                        "{pat}"
                    );
                }
                assert!(Regex::bt_bail3s() > b0 + 1024, "{pat}: the runs bailed");
                let s0 = Regex::bt_search_runs();
                assert_eq!(
                    run(pcre2_match_8, code, subject, 0, 0),
                    run(pcre2_match_8, code, subject, 0, NO_JIT),
                    "{pat}"
                );
                assert!(
                    Regex::bt_search_runs() > s0,
                    "{pat}: the profile kept the code"
                );
                pcre2_code_free_8(code);
            }
        }
    }

    /// A caseless backreference in a UTF counted group whose subject puts a
    /// wide unit with an ASCII case partner at the backreference (BT-u-cv):
    /// `(..)\1{2,}` under `/i` on `kkkk` U+212A `k`, where the Kelvin sign
    /// folds to `k`. The group and the first copy read only `k`s; the
    /// native attempt bails (status 3) in the second copy's compare, and
    /// the VM matches all 8 units, through `pcre2_match` and
    /// `pcre2_jit_match`.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_caseless_count_bails_at_a_wide_case_partner() {
        use cg_pcre2::options::{CASELESS, NO_JIT, UTF};
        if !maps_linear() {
            return;
        }
        let s = "kkkk\u{212a}k".as_bytes();
        for f in [pcre2_match_8 as MatchFn, pcre2_jit_match_8 as MatchFn] {
            let code = compile_with(br"(..)\1{2,}", UTF | CASELESS);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    let _ = run(f, code, b"ababab", 0, 0);
                }
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                assert_eq!(native, Some(true), "native code");
                let (r0, b0) = (Regex::bt_runs(), Regex::bt_bail3s());
                let got = run(f, code, s, 0, 0);
                assert_eq!(got, run(pcre2_match_8, code, s, 0, NO_JIT));
                assert_eq!(got.0, 2, "a match");
                assert_eq!(&got.1[..2], &[0, 8], "all 8 units");
                assert!(Regex::bt_runs() > r0, "a native attempt");
                assert!(Regex::bt_bail3s() > b0, "the attempt bailed");
                pcre2_code_free_8(code);
            }
        }
    }

    /// A caseless backreference's mapped code reads the pattern's own fold
    /// table (BT-ref-i): with tables `maketables::build` makes for a
    /// Latin-1 `<ctype.h>` (0xc0 to 0xde, but 0xd7, fold to 0xe0 to 0xfe;
    /// the default tables fold nothing at or above 0x80), the 576 bytes
    /// `exec::new_bt_map` lays out for x5 carry that map. Every call from
    /// every start, through `pcre2_match` and `pcre2_jit_match`, answers
    /// as with `PCRE2_NO_JIT`, native attempts taken; and the subjects are
    /// ones where the two tables' answers differ, so a mapper or layout
    /// that put the default map there would answer otherwise.
    #[cfg(not(miri))]
    #[test]
    fn a_caseless_reference_s_code_reads_the_pattern_s_tables() {
        use cg_pcre2::options::{CASELESS, NO_JIT};
        let latin1 = std::sync::Arc::new(cg_pcre2::maketables::build(&crate::exec::Latin1));
        let pats: [&[u8]; 3] = [br"([\xc0-\xff]+)-\1", br"(\w+)\s+\1", br"(\w)\1"];
        let subjects: [&[u8]; 6] = [
            b"\xc0\xc1-\xe0\xe1",
            b"x\xe9t\xe9 \xc9T\xc9 y",
            b"\xde\xfe-\xfe\xde \xd7-\xf7",
            b"\xc9\xe9 \xd7\xf7 aA",
            b"Ab ab \xe0-\xc0",
            b"\xf7\xd7-\xd7\xf7",
        ];
        let mut answers: Vec<Vec<Outcome>> = Vec::new();
        let (mut calls, mut matched) = (0, 0);
        for p in pats {
            let pat = String::from_utf8_lossy(p);
            for custom in [true, false] {
                let opts = CompileOptions {
                    options: CASELESS,
                    tables: custom.then(|| latin1.clone()),
                    ..CompileOptions::default()
                };
                let re = Regex::new_tiered_up(p, &opts).expect("pattern compiles");
                let code = Code::raw_for_tests(re);
                let mut rows: Vec<Outcome> = Vec::new();
                for (name, f) in [
                    ("pcre2_match", pcre2_match_8 as MatchFn),
                    ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
                ] {
                    // SAFETY: live code until the free below.
                    unsafe {
                        assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                        for _ in 0..2 {
                            for s in subjects {
                                let _ = run(f, code, s, 0, 0);
                            }
                        }
                        let native = crate::code::resolve(code.cast_const())
                            .unwrap()
                            .regex()
                            .bt_native();
                        let mapped = maps_linear();
                        if mapped {
                            assert_eq!(native, Some(true), "{pat} (custom {custom}): native code");
                        }
                        let r0 = Regex::bt_runs();
                        for s in subjects {
                            for at in 0..=s.len() {
                                let want = run(pcre2_match_8, code, s, at, NO_JIT);
                                let got = run(f, code, s, at, 0);
                                assert_eq!(
                                    got, want,
                                    "{pat} (custom {custom}) on {s:?} at {at}, {name}: got = JIT, wanted = no JIT"
                                );
                                calls += 1;
                                matched += usize::from(want.0 > 0);
                                if name == "pcre2_match" {
                                    rows.push(want);
                                }
                            }
                        }
                        let runs = Regex::bt_runs() - r0;
                        if mapped {
                            assert!(
                                runs >= 1,
                                "{pat} (custom {custom}), {name}: native attempts: got = {runs}, wanted >= 1"
                            );
                        }
                    }
                }
                // SAFETY: live code, freed once.
                unsafe { pcre2_code_free_8(code) };
                answers.push(rows);
            }
        }
        // Each pattern's answers under its own tables against the default
        // tables': the subjects tell the two fold maps apart.
        let differ: Vec<usize> = answers
            .chunks(2)
            .map(|c| c[0].iter().zip(&c[1]).filter(|(a, b)| a != b).count())
            .collect();
        eprintln!("custom tables: {calls} calls, {matched} matched, differing starts {differ:?}");
        assert_eq!(
            (calls, matched),
            (624, 80),
            "calls and matches: got = ({calls}, {matched}), wanted = (624, 80)"
        );
        assert_eq!(
            differ,
            [9, 4, 5],
            "starts whose answers the tables change: got = {differ:?}, wanted = [9, 4, 5]"
        );
    }

    /// A UTF program's one-step lookarounds (VS-look-U, #1350) get native
    /// code and answer as without the JIT, over ASCII and non-ASCII
    /// subjects, and over the malformed "ab\x80c", where the VM's walk back
    /// over the continuation unit lands two units back and `(?<=ab)` holds:
    /// the code's guard bails at the unit before the position, and the VM
    /// takes that attempt.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_lookaround_s_code_answers_as_the_vm() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let subs: [&[u8]; 6] = [
            b"xabc abc ab1 b2",
            "ab\u{e9}c \u{e9}abc a\u{e9}1 caf\u{e9}5".as_bytes(),
            "\u{e9}\u{e9}\u{e9}".as_bytes(),
            b"ab\x80c",
            b"\xc3abc\xa9b2",
            b"",
        ];
        let rows: [&[u8]; 5] = [
            br"(?<=ab)c",
            br"(?<![a-z])\d",
            br"(?<=[a-z])\d",
            br"(?=ab)\w+",
            br"(?<!ab)c",
        ];
        for (opts, mopts) in [(UTF, NO_UTF_CHECK), (UTF | MATCH_INVALID_UTF, 0)] {
            for p in rows {
                let pat = String::from_utf8_lossy(p);
                let code = compile_with(p, opts);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in subs {
                            let _ = run(pcre2_match_8, code, s, 0, mopts);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let r0 = Regex::bt_runs();
                    for s in subs {
                        for start in 0..=s.len() {
                            if start < s.len() && s[start] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run(pcre2_match_8, code, s, start, mopts | NO_JIT);
                            assert_eq!(
                                run(pcre2_match_8, code, s, start, mopts),
                                want,
                                "{pat} ({opts:#x}) at {start} of {s:?}: got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    if maps_linear() {
                        assert_eq!(native, Some(true), "{pat} ({opts:#x}): native code");
                        let runs = Regex::bt_runs() - r0;
                        assert!(
                            runs >= 1,
                            "{pat} ({opts:#x}): native runs: got = {runs}, wanted >= 1"
                        );
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
        // The case the guard is for: the VM's walk back from the `c` of
        // "ab\x80c" steps over "b\x80" as one character, then "a".
        let code = compile_with(br"(?<=ab)c", UTF);
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            let s: &[u8] = b"ab\x80c";
            let want = run(pcre2_match_8, code, s, 0, NO_UTF_CHECK | NO_JIT);
            assert_eq!(
                run(pcre2_match_8, code, s, 0, NO_UTF_CHECK),
                want,
                "ab\\x80c: got = JIT, wanted = no JIT"
            );
            assert_eq!(
                run(pcre2_match_8, code, s, 0, NO_UTF_CHECK),
                want,
                "ab\\x80c again: got = JIT, wanted = no JIT"
            );
            pcre2_code_free_8(code);
        }
    }

    /// A UTF program with an atomic group or a possessive group repeat
    /// on the plain route gets native code (BT-atomic-u, #1935) and
    /// answers as without the JIT at every start, over ASCII subjects and
    /// subjects with wide characters inside the group (where the code
    /// bails and the VM takes the attempt), with characters of two, three
    /// and four units. Every row runs native code: at upstream's limits
    /// ([`upstream_mc`]) and, in the hardened profile, at the defaults.
    /// A row with memo points ([`memo_points`]) runs it while memoization
    /// warms up (BT-memo): at upstream's limits its native attempts are
    /// granted match calls (`Regex::bt_memo_credit`).
    #[cfg(not(miri))]
    #[test]
    fn a_utf_atomic_group_answers_as_the_vm() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let subs: Vec<Vec<u8>> = [
            &b"aaabbbccc abc c /usr/local/foo"[..],
            "aa\u{e9}bbc \u{3b1}c /\u{e9}/foo".as_bytes(),
            b"one two  three\t four",
            "one t\u{e9}o three \u{3b1}\u{3b2}".as_bytes(),
            b"ababc x123y abc ac",
            b"abbbc abc ab abbx",
            "ab\u{20ac}c a\u{20ac}c x1\u{20ac}y \u{20ac}abc".as_bytes(),
            "abb\u{1f600}c x12\u{1f600}y \u{1f600}ab /\u{1f600}/foo".as_bytes(),
            b"",
        ]
        .iter()
        .map(|s| s.to_vec())
        .collect();
        // (pattern, whether it has memo points)
        let rows: [(&[u8], bool); 6] = [
            (br"(?>a+|b+|c+)*c", true),
            (br"^((?>\w+)|(?>\s+))*$", true),
            (br"(?>.*\/)foo", false),
            (br"(?:ab|a)++c", true),
            (br"x(?>\d+)y", false),
            (br"(?>a(?>b+)c|ab)", false),
        ];
        for (p, memo) in rows {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UTF);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(memo_points(code, &subs), memo, "{pat}: memo points");
                let native = make_bt(code, &subs);
                if !maps_linear() {
                    pcre2_code_free_8(code);
                    continue;
                }
                assert_eq!(native, Some(true), "{pat}: native code");
                let up = upstream_mc();
                let contexts: &[*mut MatchContext] = if LOWERED {
                    &[up, ptr::null_mut()]
                } else {
                    &[up]
                };
                for &mc in contexts {
                    let at_limits = if mc.is_null() {
                        "defaults"
                    } else {
                        "upstream limits"
                    };
                    let (r0, c0) = (Regex::bt_runs(), Regex::bt_memo_credit());
                    for s in &subs {
                        for start in 0..=s.len() {
                            if start < s.len() && s[start] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run_wide_in(pcre2_match_8, code, s, start, NO_JIT, mc);
                            assert_eq!(
                                run_wide_in(pcre2_match_8, code, s, start, 0, mc),
                                want,
                                "{pat} at {start} of {s:?} ({at_limits}): got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    let credit = Regex::bt_memo_credit() - c0;
                    assert!(
                        runs >= 1,
                        "{pat} ({at_limits}): native runs: got = {runs}, wanted >= 1"
                    );
                    if memo && !mc.is_null() {
                        assert!(
                            credit > 0,
                            "{pat} ({at_limits}): memo code's credit: got = 0, wanted > 0"
                        );
                    }
                }
                pcre2_match_context_free_8(up);
                pcre2_code_free_8(code);
            }
        }
    }

    /// A UTF atomic group beside a counted group's test, an empty-iteration
    /// check or a condition (BT-atomic-u-cv, #1942): possessive counted
    /// groups, atomic groups under a counted repeat, in a condition's
    /// branch, beside a lookahead or a caseless backreference, and the CSV
    /// pattern get native code and answer as without the JIT at every
    /// start, over ASCII subjects and subjects with wide characters of
    /// two, three and four units inside the groups and just past them
    /// (where the code bails and the VM takes the attempt). Every row runs
    /// native code: at upstream's limits ([`upstream_mc`]) and, in the
    /// hardened profile, at the defaults. A row with memo points
    /// ([`memo_points`]) runs it while memoization warms up (BT-memo): at
    /// upstream's limits its native attempts are granted match calls
    /// (`Regex::bt_memo_credit`).
    #[cfg(not(miri))]
    #[test]
    fn a_utf_atomic_cv_answers_as_the_vm() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let subs: Vec<Vec<u8>> = [
            &b"word cat dog otherword aaab aab a,\"b\"\"c\",d"[..],
            "word c\u{e9}t otherword a\u{e9}a \u{3b1},\"\u{e9}\"".as_bytes(),
            b"YXYYb YXYYYYYb x1x22y",
            "YXY\u{e9}b aa\u{3b1} x1\u{e9}x2y".as_bytes(),
            b"aaaac aa1 ababM",
            // 3-unit (U+20AC) and 4-unit (U+1F600) characters inside the
            // atomic and counted groups and just past them.
            "word c\u{20ac}t otherword word cat \u{1f600}therword YXY\u{20ac}b YXYY\u{1f600}"
                .as_bytes(),
            "x1\u{20ac}x2y x1x2\u{1f600}y aa\u{20ac} a\u{1f600}aa \u{20ac},\"\u{1f600}\""
                .as_bytes(),
            b"aac bc aaab aabab AABAB aAbab",
            "aa\u{20ac}c a\u{1f600}c aa\u{20ac}b aaa\u{1f600}b aab\u{20ac}b aAb\u{1f600}"
                .as_bytes(),
            b"",
        ]
        .iter()
        .map(|s| s.to_vec())
        .collect();
        // (pattern, whether it has memo points)
        let rows: [(&[u8], bool); 9] = [
            (br"word (?>[a-zA-Z0-9]+ ){0,30}otherword", false),
            (br"^(a){2,}+(\w)", false),
            (br#"\A(?:[^"]++|"(?:[^"]*+|"")*+")++"#, true),
            (br"(Y)X\1{2,4}+b", false),
            (br"(?>x\d+){2,3}y", false),
            (br"(?>a|)*\d", true),
            // An atomic group in a condition's branch, beside a one-step
            // lookahead and beside a caseless backreference.
            (br"(a)?(?(1)(?>a+)|b)c", false),
            (br"(?=a)(?>a+){2,3}b", false),
            (br"(?i)(a)(?>\1b){2}", false),
        ];
        for (p, memo) in rows {
            let pat = String::from_utf8_lossy(p);
            let up = upstream_mc();
            let contexts: &[*mut MatchContext] = if LOWERED {
                &[up, ptr::null_mut()]
            } else {
                &[up]
            };
            // Code compiled afresh for each context: a row whose attempts
            // start or bail at wide characters fills its wide profile
            // (`vm::bt::note_wide`, #1727), which turns the code off during
            // the first context's calls, so the same code would run nothing
            // in the next.
            for &mc in contexts {
                let at_limits = if mc.is_null() {
                    "defaults"
                } else {
                    "upstream limits"
                };
                let code = compile_with(p, UTF);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(memo_points(code, &subs), memo, "{pat}: memo points");
                    let native = make_bt(code, &subs);
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let (r0, c0) = (Regex::bt_runs(), Regex::bt_memo_credit());
                    for s in &subs {
                        for start in 0..=s.len() {
                            if start < s.len() && s[start] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run_wide_in(pcre2_match_8, code, s, start, NO_JIT, mc);
                            assert_eq!(
                                run_wide_in(pcre2_match_8, code, s, start, 0, mc),
                                want,
                                "{pat} at {start} of {s:?} ({at_limits}): got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    let credit = Regex::bt_memo_credit() - c0;
                    assert!(
                        runs >= 1,
                        "{pat} ({at_limits}): native runs: got = {runs}, wanted >= 1"
                    );
                    if memo && !mc.is_null() {
                        assert!(
                            credit > 0,
                            "{pat} ({at_limits}): memo code's credit: got = 0, wanted > 0"
                        );
                    }
                    pcre2_code_free_8(code);
                }
            }
            // SAFETY: the context made above, freed once.
            unsafe { pcre2_match_context_free_8(up) };
        }
    }

    /// Unnamed verbs in UTF mode with no boundary (BT-verbs-u, #1968):
    /// PHP's `/u` idiom `...(*SKIP)(*F)|...`, `(*COMMIT)`, `(*PRUNE)` and
    /// a `(*THEN)` outside an alternation get native code and answer as
    /// without the JIT at every start, over ASCII subjects and subjects
    /// with wide characters of two, three and four units (where the code
    /// bails and the VM takes the attempt). Every row runs native code:
    /// at upstream's limits ([`upstream_mc`]) and, in the hardened
    /// profile, at the defaults.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_verb_answers_as_the_vm() {
        let subs: Vec<Vec<u8>> = [
            &b"[ab] cd \"ef\" gh aaabcc aaab aac"[..],
            "[\u{e9}b] cd \"\u{3b1}\" g\u{e9}h aa\u{e9}bc".as_bytes(),
            "x[ab]\u{20ac}yz \"\u{1f600}\"q aab\u{1f600}c".as_bytes(),
            b"x ab c aaaaab aaaaac abc abd",
            "\u{e9} ab c \u{20ac}aaaaab a\u{1f600} abd".as_bytes(),
            "abd cd \u{e9}abd xab \u{20ac}ab aac aab a\u{e9}a aaaa".as_bytes(),
            b"",
        ]
        .iter()
        .map(|s| s.to_vec())
        .collect();
        let rows: [&[u8]; 10] = [
            br"\[[a-z]+\](*SKIP)(*F)|[a-z]+",
            br#""[^"]*"(*SKIP)(*F)|\w+"#,
            br"a+b?(*COMMIT)c+",
            br"a+(*PRUNE)b",
            br"^.*? (a(*THEN)b) c",
            br"(?>a(*COMMIT)b)c|abd",
            // Beside a verb: a condition on the capture state, a one-step
            // lookahead and lookbehind, a backreference (review of #1988).
            br"(a)?(?(1)b|c)(*COMMIT)d",
            br"(?=a)a+(*SKIP)b",
            br"(?<!x)a(*PRUNE)b",
            br"(a+)(*COMMIT)\1",
        ];
        utf_rows_answer_as_the_vm(&rows, &subs);
    }

    /// A `(*THEN)` inside an alternation in UTF mode (BT-verbs-u S2,
    /// #1989), its boundary its alternative's marker: alternatives of a
    /// group and of the whole pattern, nested alternations, inside an
    /// atomic group and a condition, get native code and answer as
    /// without the JIT at every start, as in
    /// [`a_utf_verb_answers_as_the_vm`].
    #[cfg(not(miri))]
    #[test]
    fn a_utf_then_answers_as_the_vm() {
        let subs: Vec<Vec<u8>> = [
            &b"aaaxxxxxx bbbxxxxx cccxxxx aaaxx ab x ab c abd ac"[..],
            "ccc\u{e9}xxx aaa\u{e9} \u{e9}bc bb\u{20ac} \u{e9} ab c".as_bytes(),
            "abx aby abz a\u{e9} abce abde abf ab\u{e9} \u{1f600}ad".as_bytes(),
            "acd ae \u{e9}aae aabd cd aa\u{e9} xay xaz xa\u{20ac}".as_bytes(),
            b"",
        ]
        .iter()
        .map(|s| s.to_vec())
        .collect();
        let rows: [&[u8]; 7] = [
            br"^(aaa(*THEN)\w{6}|bbb(*THEN)\w{5}|ccc(*THEN)\w{4}|\w{3})",
            br"^.*? (a(*THEN)b|(*F)) c",
            br"a(*THEN)b|a(*THEN)c|ad",
            br"(?:a(?:b(*THEN)c|bd)(*THEN)e|abf)",
            br"(?>a(*THEN)b|ac)d|ae",
            br"(a)?(?(1)a(*THEN)b|c)d|aae",
            br"\w+(*THEN)\d|\w(*SKIP)x",
        ];
        utf_rows_answer_as_the_vm(&rows, &subs);
        // A (*THEN) in the last alternative, one followed by another verb,
        // and one in a group with no `|` inside an alternative, over their
        // own subjects: these would turn the row above's code off while it
        // warms up (`vm::bt::note_wide`).
        let subs: Vec<Vec<u8>> = [
            &b"aaaaaac aaaaab aac xx aaaaaac"[..],
            "aaaaa\u{e9}c aaaaa\u{20ac}b".as_bytes(),
            b"CD AB AD CB",
            "C\u{e9}D \u{e9}CD".as_bytes(),
            b"abcccd",
            b"abccd",
            b"xyz",
            "abc\u{e9}cd".as_bytes(),
            b"",
        ]
        .iter()
        .map(|s| s.to_vec())
        .collect();
        let rows: [&[u8]; 5] = [
            br"^(A(*THEN)B|C(*THEN)D)",
            br"aaaaa(*THEN)(*PRUNE)b|a+c",
            br"aaaaa(*THEN)(*SKIP)b|a+c",
            br"aaaaa(*THEN)(*COMMIT)b|a+c",
            br"(?x)^(ab (c+(*THEN)cd) | xyz)",
        ];
        utf_rows_answer_as_the_vm(&rows, &subs);
    }

    /// Lookaround groups in UTF mode beside counted groups, conditions on
    /// the capture state, atomic groups and verbs outside them
    /// (BT-look-cond-u S1, #2016) get native code and answer as without
    /// the JIT at every start, as in [`a_utf_verb_answers_as_the_vm`].
    #[cfg(not(miri))]
    #[test]
    fn a_utf_look_cv_answers_as_the_vm() {
        let subs: Vec<Vec<u8>> = [
            &b"word a word b word word word ab ac abc acc"[..],
            "word \u{e9} word word \u{20ac}word ab\u{e9} a\u{20ac}c".as_bytes(),
            b"123xx yy 12x 999xy bc bbc abcc x1aab x2aac",
            "123x\u{e9}x 12\u{20ac}x y\u{1f600}y b\u{e9}c x\u{e9}aab".as_bytes(),
            b"ABCDEFGHIJKLMNOPQRSTUVWXYZ",
            "ABCDEFGHIJKLM\u{e9}NOPQRSTUVWXYZ".as_bytes(),
            b"",
        ]
        .iter()
        .map(|s| s.to_vec())
        .collect();
        let rows: [&[u8]; 8] = [
            br"\A(*pla:.*\b(\w++))(?>.*?\b\1\b){3}",
            br"^(?>.*?([A-Z])(?!.*\1)){26}",
            br"(?=ab|ac){2}c",
            br"(?:(?<=\d{3})x|y){2,}",
            br"(a)?(?(1)(?=b\w)|c)\w",
            br"(?!a.)(?:b|c){2,3}",
            br"(?!a.)(*SKIP)b|bc",
            br"(?<=x\d)a+(*PRUNE)b",
        ];
        utf_rows_answer_as_the_vm(&rows, &subs);
    }

    /// Lookahead assertion conditions in UTF mode (BT-look-cond-u S2a,
    /// #2022), with a capture in the assertion, inside a counted group and
    /// beside verbs outside them, get native code and answer as without
    /// the JIT at every start, as in [`a_utf_look_cv_answers_as_the_vm`].
    #[cfg(not(miri))]
    #[test]
    fn a_utf_look_cond_answers_as_the_vm() {
        let subs: Vec<Vec<u8>> = [
            &b"abc: xyz: 12 123 ab ba bb %aab% %ba% ccY cdY"[..],
            "ab\u{e9}: \u{e9}bc: 1\u{e9} a\u{e9} %a\u{e9}% c\u{e9}Y".as_bytes(),
            b"a1x b22 z aabxc abbc xbc xbd ab ac c",
            "\u{e9}1\u{e9}2 a\u{e9}bc \u{e9}bc \u{e9}ac a\u{20ac}b".as_bytes(),
            b"bxb abbxb aaxbbxb xabb",
            "aa\u{e9}bbxb \u{e9}abb\u{20ac}b aa\u{1f600}bbxb".as_bytes(),
            b"",
        ]
        .iter()
        .map(|s| s.to_vec())
        .collect();
        // The last row is a lookbehind condition whose alternatives differ
        // in length: a lookahead-kind condition around two lookbehind
        // groups (cg_pcre2's `look_c_u_corpus`).
        let rows: [&[u8]; 9] = [
            br"^(?(?=abc)\w{3}:|\d\d)",
            br"(?(?!a)b|a)",
            br"^%((?(?=[a])[^%])|b)*%$",
            br"(?(?=c)c|d)++Y",
            br"^(?(?=(a))abc|def)",
            br"(?:(?(?=a)a\w|b)){2,3}c",
            br"^.*?(?(?=a)a|b(*THEN)c)",
            br"(?(?=a)a(*COMMIT)b|c)",
            br"(?(?<=aa.b|ab)b).b",
        ];
        utf_rows_answer_as_the_vm(&rows, &subs);
    }

    /// Each UTF pattern of `rows` gets native code and answers as without
    /// the JIT at every start of each of `subs`, at upstream's limits
    /// ([`upstream_mc`]) and, in the hardened profile, at the defaults,
    /// running native code at least once in each.
    #[cfg(not(miri))]
    fn utf_rows_answer_as_the_vm(rows: &[&[u8]], subs: &[Vec<u8>]) {
        use cg_pcre2::options::{NO_JIT, UTF};
        for &p in rows {
            let pat = String::from_utf8_lossy(p);
            let up = upstream_mc();
            let contexts: &[*mut MatchContext] = if LOWERED {
                &[up, ptr::null_mut()]
            } else {
                &[up]
            };
            // Code compiled afresh for each context, as in
            // `a_utf_atomic_cv_answers_as_the_vm`: the wide profile.
            for &mc in contexts {
                let at_limits = if mc.is_null() {
                    "defaults"
                } else {
                    "upstream limits"
                };
                let code = compile_with(p, UTF);
                // SAFETY: live code until the free below.
                unsafe {
                    let native = make_bt(code, subs);
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    let r0 = Regex::bt_runs();
                    for s in subs {
                        for start in 0..=s.len() {
                            if start < s.len() && s[start] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run_wide_in(pcre2_match_8, code, s, start, NO_JIT, mc);
                            assert_eq!(
                                run_wide_in(pcre2_match_8, code, s, start, 0, mc),
                                want,
                                "{pat} at {start} of {s:?} ({at_limits}): got = JIT, wanted = no JIT"
                            );
                        }
                    }
                    let runs = Regex::bt_runs() - r0;
                    assert!(
                        runs >= 1,
                        "{pat} ({at_limits}): native runs: got = {runs}, wanted >= 1"
                    );
                    pcre2_code_free_8(code);
                }
            }
            // SAFETY: the context made above, freed once.
            unsafe { pcre2_match_context_free_8(up) };
        }
    }

    /// A call whose deep-frame profile (`vm::bt::note_deep`, #1739) turns
    /// the code off during the call runs no native attempt after that
    /// (#1964): a program with 52-word frames whose attempts start at
    /// each `q`, over blocks of `q` and 8000 units of `ab` that fill the
    /// frame region at its largest and bail (status 2), runs at most
    /// about the profile's window of 64 native attempts, not one per
    /// block, both when the window's last attempt bails (every block
    /// deep) and when it answers (40 deep blocks, then shallow ones).
    /// Every answer, the whole ovector, is `PCRE2_NO_JIT`'s, and the next
    /// call runs none (65 native runs in each deciding call; without the
    /// bail site's stop, row 1 runs 122, and without the answer site's,
    /// row 2 runs 202). Each row has its own literal tail (the compile
    /// cache shares the profile between compiles of one pattern).
    #[cfg(not(miri))]
    #[test]
    fn a_deep_profile_that_turns_the_code_off_ends_the_call_s_native_attempts() {
        use cg_pcre2::options::NO_JIT;
        let deep = [b"q".to_vec(), b"ab".repeat(4000)].concat();
        let shallow = b"qabab".to_vec();
        for (tail, deeps, shallows) in [(&b"1"[..], 120, 0), (&b"2"[..], 40, 160)] {
            // 15 groups and a choice point: 48 variables, 52-word frames.
            let mut p = br"q((?:a|b)*)c".to_vec();
            p.extend_from_slice(&b"(x)".repeat(14));
            // The backreference keeps the program off the linear tier
            // (braced, so the tail's digit is not read as part of it).
            p.extend_from_slice(br"\g{15}");
            p.extend_from_slice(tail);
            // The required literal is there, after a `z` no attempt
            // passes, so no call matches.
            let end = [b"zc".to_vec(), b"x".repeat(15), tail.to_vec()].concat();
            let mut big = deep.repeat(deeps);
            big.extend_from_slice(&shallow.repeat(shallows));
            big.extend_from_slice(&end);
            let first = [shallow.clone(), end.clone()].concat();
            let code = compile_with(&p, 0);
            // SAFETY: live code and match data until the frees below;
            // valid subjects.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let md = pcre2_match_data_create_8(16, ptr::null_mut());
                let check = |s: &[u8]| {
                    let want = run_all(pcre2_match_8, code, s, 0, NO_JIT, 16);
                    let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 32).to_vec();
                    assert_eq!((rc, ov), want, "{} units", s.len());
                };
                // The first call makes nothing; the next makes the code.
                check(&first);
                let runs = || Regex::bt_runs() + Regex::bt_search_runs() + Regex::bt_leans().0;
                let r0 = runs();
                check(&big);
                let r1 = runs();
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                eprintln!(
                    "deep row {}: native {native:?}, deciding call {} native runs over {} blocks",
                    String::from_utf8_lossy(tail),
                    r1 - r0,
                    deeps + shallows
                );
                check(&first);
                let r2 = runs();
                if maps_linear() {
                    assert_eq!(native, Some(true), "native code");
                    assert!(
                        r1 > r0 && r1 - r0 <= 66,
                        "deciding call: {} native runs, wanted 1 to 66",
                        r1 - r0
                    );
                    assert_eq!(r2, r1, "after the deciding call, no native run");
                }
                pcre2_match_data_free_8(md);
                pcre2_code_free_8(code);
            }
        }
    }

    /// A call whose wide profile (`vm::bt::note_wide`, #1727) turns a UTF
    /// program's code off during the call runs no native attempt after
    /// that (#1964): the code's first call over a subject where every
    /// attempt at an `a` reads to the U+00E9 and bails runs at most the
    /// profile's window of 64, not one per attempt, and answers as
    /// without the JIT; the next call runs none. The plain route's
    /// profile (#1945), over a subject where every attempt inside a word
    /// bails, ends its deciding call at its window of 1024 runs the same
    /// way. Each pattern has a literal tail no other test compiles, as
    /// the compile cache shares the profile between compiles of one
    /// pattern in the process.
    #[cfg(not(miri))]
    #[test]
    fn a_profile_that_turns_the_code_off_ends_the_call_s_native_attempts() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let p = br"(a)?(?(1)(?>a+)|b)c1964";
        let big = "aaaaaaaaaaaaaaaaaaaa\u{e9}c1964 ".repeat(200).into_bytes();
        let code = compile_with(p, UTF);
        // SAFETY: live code until the free below.
        unsafe {
            let native = make_bt(code, &[b"aac1964".to_vec()]);
            if !maps_linear() {
                pcre2_code_free_8(code);
                return;
            }
            assert_eq!(native, Some(true), "native code");
            let want = run(pcre2_match_8, code, &big, 0, NO_JIT);
            let r0 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, &big, 0, 0),
                want,
                "got = JIT, wanted = no JIT"
            );
            let runs = Regex::bt_runs() - r0;
            // 4000 attempts start at an `a`; the window decides at its 64th.
            assert!(
                (1..=64).contains(&runs),
                "native runs in the call: got = {runs}, wanted 1 to 64"
            );
            let r1 = Regex::bt_runs();
            assert_eq!(run(pcre2_match_8, code, &big, 0, 0), want, "next call");
            assert_eq!(Regex::bt_runs() - r1, 0, "native runs in the next call");
            pcre2_code_free_8(code);
        }
        // The plain route's profile (#1945) ends the deciding call's native
        // attempts the same way: every run bails past its start, so the
        // window opened by the first bail decides at its 1024th run.
        let code = compile_with(br"(?>[a-z]+) 1964", UTF);
        let bails = "abcd\u{e9} 1964 ".repeat(1000).into_bytes();
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, b"abc 1964", 0, 0);
            }
            let want = run(pcre2_match_8, code, &bails, 0, NO_JIT);
            let r0 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, &bails, 0, 0),
                want,
                "plain: got = JIT, wanted = no JIT"
            );
            let runs = Regex::bt_runs() - r0;
            // 4000 attempts start inside a word and bail.
            assert!(
                (1024..=1025).contains(&runs),
                "plain: native runs in the call: got = {runs}, wanted 1024 or 1025"
            );
            let r1 = Regex::bt_runs();
            assert_eq!(
                run(pcre2_match_8, code, &bails, 0, 0),
                want,
                "plain: next call"
            );
            assert_eq!(
                Regex::bt_runs() - r1,
                0,
                "plain: native runs in the next call"
            );
            pcre2_code_free_8(code);
        }
    }

    /// A UTF one-step lookaround whose body can match a character at or
    /// above U+0080, or must bail on one (`btutf::look1_utf_at`'s wider
    /// rows: a class body with a wide member, a negative lookahead, a
    /// caseless body and a UCP `\w`), gets native code and answers as
    /// without the JIT at every start, and a caseless `k`, where U+212A
    /// KELVIN SIGN folds to `k`, stays on the VM and answers the same,
    /// over subjects whose characters before and after the
    /// position are wide, and over subjects that end inside a character
    /// (passed with `PCRE2_NO_UTF_CHECK` as the test above does, and
    /// under `PCRE2_MATCH_INVALID_UTF`). The answers on wide characters
    /// rest on the body's bail compare (`btsim::lut_insns`' `bchk`).
    #[cfg(not(miri))]
    #[test]
    fn a_utf_lookaround_s_wide_body_answers_as_the_vm() {
        use cg_pcre2::options::{CASELESS, NO_JIT, UCP, UTF};
        let subs: [&[u8]; 9] = [
            "\u{e9}c".as_bytes(),
            "\u{212a}c".as_bytes(),
            "a\u{e9}c".as_bytes(),
            "kc ac \u{e9}c Kc \u{212a}c zc".as_bytes(),
            "\u{e9}a \u{e9}\u{e9} a\u{e9}".as_bytes(),
            "x\u{e9}".as_bytes(),
            b"ac\xc3",
            b"kc\xe2\x84",
            b"\xc3",
        ];
        // (pattern, compile options beyond UTF, whether it gets native
        // code). A caseless `k` in UTF mode compiles to a `CaselessSet`
        // (k, K, U+212A), which is not a local item (`spec::look1_at`), so
        // its lookarounds stay on the VM: those rows pin the refusal and
        // the answers. `(?i)(?<=a)c` is the caseless row that gets code.
        let rows: [(&[u8], u32, bool); 8] = [
            (br"(?=[\x{e9}a])\w", 0, true),
            (br"(?<=[\x{e9}a])c", 0, true),
            (br"(?![a-z])\w", 0, true),
            (br"(?<=\w)c", UCP, true),
            (br"(?i)(?<=a)c", 0, true),
            (br"(?i)(?<=k)c", 0, false),
            (br"(?<=k)c", CASELESS, false),
            (br"(?i)(?=k)\w", 0, false),
        ];
        for (opts, mopts) in [(UTF, NO_UTF_CHECK), (UTF | MATCH_INVALID_UTF, 0)] {
            for (p, extra, gets_code) in rows {
                let pat = String::from_utf8_lossy(p);
                let code = compile_with(p, opts | extra);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        for s in subs {
                            let _ = run(pcre2_match_8, code, s, 0, mopts);
                        }
                    }
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    let r0 = Regex::bt_runs();
                    for s in subs {
                        for start in 0..=s.len() {
                            if start < s.len() && s[start] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run(pcre2_match_8, code, s, start, mopts | NO_JIT);
                            assert_eq!(
                                run(pcre2_match_8, code, s, start, mopts),
                                want,
                                "{pat} ({:#x}) at {start} of {s:?}: got = JIT, wanted = no JIT",
                                opts | extra
                            );
                        }
                    }
                    if maps_linear() {
                        assert_eq!(
                            native,
                            Some(gets_code),
                            "{pat} ({:#x}): native code",
                            opts | extra
                        );
                        let runs = Regex::bt_runs() - r0;
                        if gets_code {
                            assert!(
                                runs >= 1,
                                "{pat} ({:#x}): native runs: got = {runs}, wanted >= 1",
                                opts | extra
                            );
                        } else {
                            assert_eq!(
                                runs,
                                0,
                                "{pat} ({:#x}): native runs: got = {runs}, wanted = 0",
                                opts | extra
                            );
                        }
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// Whether this host maps the linear profile's native code, which the
    /// native expectations below follow: on x86-64 Linux with the
    /// `x86-jit` feature, where the processor has BMI1 (`exec::pages_new`
    /// mints no x86-64 token without it). The backtracking JIT's code maps
    /// there too (`exec::Exec::map_bt`, its x86-64 bytes), so
    /// `bt_calls_answer_as_no_jit` follows this as well; the other
    /// backtracking tests here stay compiled for aarch64.
    #[cfg(all(
        target_arch = "x86_64",
        target_os = "linux",
        feature = "x86-jit",
        not(miri)
    ))]
    fn maps_linear() -> bool {
        std::arch::is_x86_feature_detected!("bmi1")
    }

    /// Whether this host maps the linear profile's native code: on
    /// aarch64, not under Miri (which compiles `make_native` out).
    #[cfg(not(all(
        target_arch = "x86_64",
        target_os = "linux",
        feature = "x86-jit",
        not(miri)
    )))]
    fn maps_linear() -> bool {
        cfg!(all(target_arch = "aarch64", not(miri)))
    }

    fn modes(code: *mut Code) -> u32 {
        // SAFETY: tests pass live code objects.
        unsafe { crate::code::resolve(code.cast_const()) }
            .unwrap()
            .jit_modes()
            .load(Ordering::Relaxed)
    }

    fn size(code: *mut Code) -> usize {
        // SAFETY: tests pass live code objects.
        jit_size(&unsafe { crate::code::resolve(code.cast_const()) }.unwrap())
    }

    /// The return code and the first `pairs` ovector pairs of one call.
    type Outcome = (c_int, Vec<usize>);

    type MatchFn = unsafe extern "C" fn(
        *const Code,
        *const u8,
        usize,
        usize,
        u32,
        *mut MatchData,
        *mut MatchContext,
    ) -> c_int;

    fn run(f: MatchFn, code: *mut Code, subject: &[u8], start: usize, options: u32) -> Outcome {
        run_in(f, code, subject, start, options, ptr::null_mut())
    }

    /// [`run`] with the match context `mc` (NULL for the defaults).
    fn run_in(
        f: MatchFn,
        code: *mut Code,
        subject: &[u8],
        start: usize,
        options: u32,
        mc: *mut MatchContext,
    ) -> Outcome {
        // SAFETY: live code, a fresh match data block, a valid subject, and a
        // live match context or NULL.
        unsafe {
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            let rc = f(
                code,
                subject.as_ptr(),
                subject.len(),
                start,
                options,
                md,
                mc,
            );
            let pairs = usize::try_from(rc).unwrap_or(0);
            let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs);
            let out = (rc, ov.to_vec());
            pcre2_match_data_free_8(md);
            out
        }
    }

    /// Instructions per call (a count, not a test): `exec::bt_tests::bt_bench_lines`
    /// through the C API, as a PHP caller makes the calls: `pcre2_jit_compile`
    /// and `pcre2_jit_match` when `BT_ARM` is `jit`, else `pcre2_match` of
    /// code never compiled, one match data block for every call.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    #[ignore = "a count: run with --release --ignored --nocapture"]
    fn bt_bench_lines_capi() {
        let leans0 = Regex::bt_leans().0;
        use crate::exec::bt_tests::{BENCH_LINES, bench_lines};
        let case = std::env::var("BT_CASE").unwrap();
        let rounds: usize = std::env::var("BT_ROUNDS").map_or(20, |r| r.parse().unwrap());
        let jit = std::env::var("BT_ARM").is_ok_and(|a| a == "jit");
        let p = BENCH_LINES.iter().find(|(c, _)| *c == case).unwrap().1;
        // ufall: one UTF buffer of ASCII words and non-ASCII letters, a
        // find-all over it as preg_match_all makes it, the first call
        // checking the UTF and the rest with PCRE2_NO_UTF_CHECK.
        let ufall = case == "ufall";
        let lines = if ufall {
            let mut buf = String::new();
            for l in bench_lines("kbar").iter().take(2000) {
                buf.push_str(core::str::from_utf8(l).unwrap());
                buf.push_str(" \u{e9}t\u{e9} \u{4e2d} ");
            }
            vec![buf.into_bytes()]
        } else {
            bench_lines(&case)
        };
        let code = compile_with(p.as_bytes(), if ufall { cg_pcre2::options::UTF } else { 0 });
        let (mut calls, mut hits) = (0usize, 0usize);
        // SAFETY: live code and match data until the frees below; each
        // subject a live slice.
        unsafe {
            if jit {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            }
            let f: MatchFn = if jit {
                pcre2_jit_match_8
            } else {
                pcre2_match_8
            };
            let md = pcre2_match_data_create_8(16, ptr::null_mut());
            for _ in 0..rounds {
                for s in &lines {
                    if !ufall {
                        let _ = f(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                        calls += 1;
                    }
                    let mut at = 0;
                    while at <= s.len() {
                        let opt = if ufall && at > 0 { NO_UTF_CHECK } else { 0 };
                        let rc = f(code, s.as_ptr(), s.len(), at, opt, md, ptr::null_mut());
                        calls += 1;
                        if rc <= 0 {
                            break;
                        }
                        hits += 1;
                        at = (*pcre2_get_ovector_pointer_8(md).add(1)).max(at + 1);
                    }
                }
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
        let lean = Regex::bt_leans().0 - leans0;
        eprintln!(
            "BENCH\t{case}\t{p}\tcode=capi\tjit={jit}\tcalls={calls}\thits={hits}\tlean={lean}"
        );
    }

    /// Instructions per call (a count, not a test): a find-all loop over
    /// one UTF buffer of `BT_COPIES` (64) copies of a 37-unit ASCII line,
    /// `\*\*(.+?)\*\*` from each match's end, `BT_ROUNDS` times, through
    /// `pcre2_jit_match` when `BT_ARM` is `jit` and `pcre2_match` of code
    /// never compiled otherwise: what the native search's check of a UTF
    /// subject costs a caller that walks one buffer.
    #[test]
    #[ignore = "a count: run with --release --ignored --nocapture"]
    fn bt_bench_utf_loop() {
        let rounds: usize = std::env::var("BT_ROUNDS").map_or(20, |r| r.parse().unwrap());
        let jit = std::env::var("BT_ARM").is_ok_and(|a| a == "jit");
        let copies: usize = std::env::var("BT_COPIES").map_or(64, |c| c.parse().unwrap());
        let s = "some text with **bold words** in it, ".repeat(copies);
        let vm = std::env::var("BT_VM").is_ok_and(|v| v == "1");
        let code = Code::raw_for_tests(
            Regex::new_tiered_up(
                br"\*\*(.+?)\*\*",
                &CompileOptions {
                    options: cg_pcre2::options::UTF,
                    extra_options: if vm {
                        cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR
                    } else {
                        0
                    },
                    ..CompileOptions::default()
                },
            )
            .unwrap(),
        );
        let (mut calls, mut hits) = (0usize, 0usize);
        // SAFETY: live code and match data until the frees below; the
        // subject a live slice.
        unsafe {
            if jit {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            }
            let f: MatchFn = if jit {
                pcre2_jit_match_8
            } else {
                pcre2_match_8
            };
            let md = pcre2_match_data_create_8(16, ptr::null_mut());
            for _ in 0..rounds {
                let mut at = 0;
                while at <= s.len() {
                    let opt = if at == 0 { 0 } else { NO_UTF_CHECK };
                    let rc = f(code, s.as_ptr(), s.len(), at, opt, md, ptr::null_mut());
                    calls += 1;
                    if rc <= 0 {
                        break;
                    }
                    hits += 1;
                    at = (*pcre2_get_ovector_pointer_8(md).add(1)).max(at + 1);
                }
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
        eprintln!("BENCH\tutfloop\tcode=capi\tjit={jit}\tcalls={calls}\thits={hits}");
    }

    #[test]
    fn compile_records_modes() {
        let code = compile(b"(a)(b)");
        // SAFETY: live code object until the free below.
        unsafe {
            assert_eq!(size(code), 0);
            assert_eq!(pcre2_jit_compile_8(code, 0), 0);
            assert_eq!((modes(code), size(code)), (0, 0));
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            assert_eq!(modes(code), JIT_COMPLETE);
            assert!(size(code) > 0);
            // Repeats and further modes add up.
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            assert_eq!(pcre2_jit_compile_8(code, JIT_PARTIAL_HARD), 0);
            assert_eq!(modes(code), JIT_COMPLETE | JIT_PARTIAL_HARD);
            // A copy is not JIT-compiled, as upstream.
            let copy = pcre2_code_copy_8(code);
            assert_eq!((modes(copy), size(copy)), (0, 0));
            pcre2_code_free_8(copy);
            pcre2_code_free_8(code);
        }
    }

    // Negative: undefined bits, TEST_ALLOC combined with anything, NULL and
    // foreign code objects get upstream's codes and record nothing.
    #[test]
    fn compile_rejects_bad_arguments() {
        let code = compile(b"abc");
        let mut dead = Code::with_magic(
            Regex::new_tiered_up(b"x", &CompileOptions::default()).unwrap(),
            0,
        );
        // SAFETY: NULL, a live code object, or a stack object with the
        // wrong magic word.
        unsafe {
            for bad in [
                0x8,
                0x10,
                0x80,
                0x400,
                0x8000_0000,
                !PUBLIC_JIT_COMPILE_OPTIONS,
            ] {
                assert_eq!(pcre2_jit_compile_8(code, bad), codes::ERROR_JIT_BADOPTION);
                assert_eq!(
                    pcre2_jit_compile_8(code, JIT_COMPLETE | bad),
                    codes::ERROR_JIT_BADOPTION
                );
            }
            assert_eq!(
                pcre2_jit_compile_8(code, JIT_TEST_ALLOC | JIT_COMPLETE),
                codes::ERROR_JIT_BADOPTION
            );
            assert_eq!(modes(code), 0);
            assert_eq!(pcre2_jit_compile_8(code, JIT_TEST_ALLOC), 0);
            assert_eq!(pcre2_jit_compile_8(ptr::null_mut(), JIT_TEST_ALLOC), 0);
            assert_eq!(modes(code), 0);
            assert_eq!(
                pcre2_jit_compile_8(ptr::null_mut(), JIT_COMPLETE),
                codes::ERROR_NULL
            );
            assert_eq!(pcre2_jit_compile_8(ptr::null_mut(), 0x8), codes::ERROR_NULL);
            assert_eq!(
                pcre2_jit_compile_8(&raw mut dead, JIT_COMPLETE),
                codes::ERROR_BADMAGIC
            );
            pcre2_code_free_8(code);
            assert_eq!(dead.jit_modes().load(Ordering::Relaxed), 0);
        }
    }

    // Negative: JIT_INVALID_UTF after a mode was compiled without it is
    // refused unless the pattern has MATCH_INVALID_UTF.
    #[test]
    fn compile_invalid_utf_rule() {
        // SAFETY: live code objects until freed.
        unsafe {
            let code = compile(b"a");
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            assert_eq!(
                pcre2_jit_compile_8(code, JIT_COMPLETE | JIT_INVALID_UTF),
                codes::ERROR_JIT_BADOPTION
            );
            pcre2_code_free_8(code);

            let code = compile(b"a");
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE | JIT_INVALID_UTF), 0);
            assert_eq!(
                pcre2_jit_compile_8(code, JIT_PARTIAL_SOFT | JIT_INVALID_UTF),
                0
            );
            pcre2_code_free_8(code);

            let code = compile_with(b"a", MATCH_INVALID_UTF);
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE | JIT_INVALID_UTF), 0);
            pcre2_code_free_8(code);
        }
    }

    /// A `(*NO_JIT)` pattern gets no mode and no mapper, as upstream
    /// compiles none for it; `PCRE2_JIT_INVALID_UTF` is still recorded,
    /// and with no mode compiled it is no error after a mode was asked for.
    #[test]
    fn compile_no_jit_records_no_mode() {
        // SAFETY: live code objects until freed.
        unsafe {
            for pattern in [
                &b"(*NO_JIT)abc"[..],
                b"(*NO_JIT)(a)(b)",
                b"(*UTF)(*NO_JIT)a+b",
            ] {
                let code = compile(pattern);
                let what = String::from_utf8_lossy(pattern);
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0, "{what}");
                assert_eq!(
                    pcre2_jit_compile_8(code, JIT_PARTIAL_SOFT | JIT_PARTIAL_HARD),
                    0,
                    "{what}"
                );
                assert_eq!(
                    (modes(code), size(code)),
                    (0, 0),
                    "{what}: modes and size: got = ({:#x}, {}), wanted = (0, 0)",
                    modes(code),
                    size(code)
                );
                let mapped = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .native_ready()
                    .mapped();
                assert!(!mapped, "{what}: mapped: got = true, wanted = false");
                assert_eq!(
                    pcre2_jit_compile_8(code, JIT_COMPLETE | JIT_INVALID_UTF),
                    0,
                    "{what}"
                );
                assert_eq!(
                    modes(code) & JIT_MODES,
                    0,
                    "{what}: modes after JIT_INVALID_UTF"
                );
                assert_eq!(size(code), 0, "{what}: size after JIT_INVALID_UTF");
                pcre2_code_free_8(code);
            }
        }
    }

    /// A pattern, a subject for it, and the one-pass entry's kind
    /// (`Linear::native_entry`) and whether it is decided after the window
    /// of asks (`ENTRY_WINDOW`), where the encoder makes code.
    struct EntryCase {
        pattern: &'static [u8],
        options: u32,
        subject: &'static [u8],
        entry: Option<u8>,
        decided: bool,
    }

    const ENTRY_CASES: [EntryCase; 7] = [
        EntryCase {
            pattern: br"(*UCP)\b(\w+)-(\d+)",
            options: 0,
            subject: b"ab-12",
            entry: None,
            decided: true,
        },
        EntryCase {
            pattern: br"^/api/v1/(\w+)/(\d+)$",
            options: 0,
            subject: b"/api/v1/x/1",
            entry: Some(1),
            decided: true,
        },
        EntryCase {
            pattern: br"\{\{\s*(\w+)\s*\}\}",
            options: 0,
            subject: b"a {{ x }} b",
            entry: Some(3),
            decided: true,
        },
        EntryCase {
            pattern: br"(\d+)-(\d+)",
            options: 0,
            subject: b"x12-345y",
            entry: Some(3),
            decided: true,
        },
        EntryCase {
            // UTF keeps it off kind 3: the entry takes `PCRE2_ANCHORED`
            // calls only.
            pattern: br"(\d+)-(\d+)",
            options: cg_pcre2::options::UTF,
            subject: b"12-345y",
            entry: Some(2),
            decided: true,
        },
        EntryCase {
            // Kind 2, but `PCRE2_MATCH_INVALID_UTF` refuses `PCRE2_ANCHORED`
            // (`assert_word`): the entry takes no call.
            pattern: br"(\d+)-(\d+)",
            options: MATCH_INVALID_UTF,
            subject: b"12-345y",
            entry: Some(2),
            decided: true,
        },
        EntryCase {
            pattern: br"EXPORT_SYMBOL(_GPL)?\(",
            options: 0,
            subject: b"static int f(void);",
            entry: None,
            decided: true,
        },
    ];

    /// The pattern's native-ready word (`Regex::native_ready`) agrees with
    /// the entry (`Regex::native_may`): it has a mapper exactly when
    /// `jitted`, and takes a call with options `o`, for the entry or its
    /// fast route but never both, exactly when it has one,
    /// the entry may take the call, and `o` is not partial matching, which
    /// the linear engine refuses, nor `PCRE2_ANCHORED` under
    /// `PCRE2_MATCH_INVALID_UTF` (`compiled`, the pattern's compile
    /// options), which it refuses too. Under Miri `make_native` records no
    /// mapper, so the word has none there.
    fn assert_word(re: &cg_pcre2::Regex, compiled: u32, jitted: bool, what: &str) {
        use cg_pcre2::options::{MatchOptions, NO_JIT, PARTIAL_SOFT};
        let jitted = jitted && !cfg!(miri);
        let word = re.native_ready();
        assert_eq!(
            word.mapped(),
            jitted,
            "{what}: word mapped: got = {}, wanted = {jitted}",
            !jitted
        );
        let refused = PARTIAL_SOFT
            | if compiled & MATCH_INVALID_UTF != 0 {
                ANCHORED
            } else {
                0
            };
        for o in [0, ANCHORED, NO_JIT, PARTIAL_SOFT, ANCHORED | NO_JIT] {
            let wanted =
                jitted && o & refused == 0 && re.native_may(&MatchOptions::with_options(o));
            assert_eq!(
                word.takes(o) || word.fast(o),
                wanted,
                "{what}: word takes {o:#x}: got = {}, wanted = {wanted}",
                !wanted
            );
            assert!(
                !(word.takes(o) && word.fast(o)),
                "{what}: word takes {o:#x} for both: got = true, wanted = false"
            );
        }
    }

    /// `pcre2_jit_compile` builds nothing, and the calls after it make no
    /// code before the window's last ask (`ENTRY_WINDOW`), so a pattern
    /// matched a few times (PHP's compile row) pays for none; that ask
    /// decides the one-pass entry (`Linear::ask_entry`) and the next call
    /// is the entry's. For unanchored patterns on subjects too short for
    /// the matcher's tries, which never run the table, the decision makes
    /// the unanchored search's code (JF1); an anchored pattern's searches
    /// in the window run its table without code, so the decision makes the
    /// code there too. A pattern the entry never takes (a leading UCP `\b`,
    /// ASCII-only) gets no table and no code, and neither does an
    /// unanchored one whose asks were all gate rejects.
    #[test]
    fn the_window_decides_the_entry() {
        // What the linear engine builds on the first calls, before TIER's window.
        cg_pcre2::linear::tier_off_for_tests();
        use cg_pcre2::linear::native::{ENTRY_WINDOW, entry_state, onepass_native};
        // Under Miri `make_native` records no mapper, so nothing asks; where
        // no code is mapped (`maps_linear`), no search opens the entry and
        // the window's last ask decides it.
        let native = maps_linear();
        for c in ENTRY_CASES {
            let name = String::from_utf8_lossy(c.pattern);
            let code = compile_with(c.pattern, c.options);
            let plain = compile_with(c.pattern, c.options);
            // SAFETY: live code until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let r = crate::code::resolve(code.cast_const()).unwrap();
                assert_eq!(
                    entry_state(r.regex()),
                    (None, false, false),
                    "{name}: after jit_compile: got = decided or built, wanted = neither"
                );
                assert_word(
                    r.regex(),
                    c.options,
                    true,
                    &format!("{name}: after jit_compile"),
                );
                let want = run(pcre2_match_8, plain, c.subject, 0, 0);
                for k in 1..=ENTRY_WINDOW {
                    assert_eq!(
                        run(pcre2_match_8, code, c.subject, 0, 0),
                        want,
                        "{name}: call {k}'s answer"
                    );
                    if k == 1 {
                        assert_eq!(
                            onepass_native(r.regex()),
                            None,
                            "{name}: code after one call: got = made, wanted = none"
                        );
                    }
                    if k < ENTRY_WINDOW {
                        assert!(
                            !entry_state(r.regex()).1,
                            "{name}: entry after {k} calls: got = decided, wanted = not"
                        );
                        assert_word(
                            r.regex(),
                            c.options,
                            true,
                            &format!("{name}: after {k} calls"),
                        );
                    }
                }
                let (entry, decided, _) = entry_state(r.regex());
                // A search that opened the entry (the table route's tries
                // make the unanchored search's code) leaves it to be decided
                // by the ask of a call the entry turns away; the calls it
                // takes ask nothing.
                let decided = decided || (native && entry.is_some());
                let wanted = if native {
                    (c.entry, c.decided)
                } else {
                    (None, !cfg!(miri))
                };
                assert_word(
                    r.regex(),
                    c.options,
                    true,
                    &format!("{name}: after the window"),
                );
                assert_eq!((entry, decided), wanted, "{name}: entry after the window");
                if c.entry.is_none() {
                    assert_eq!(
                        onepass_native(r.regex()),
                        None,
                        "{name}: code after the window: got = made, wanted = none"
                    );
                }
                assert_eq!(
                    run(pcre2_match_8, code, c.subject, 0, 0),
                    want,
                    "{name}: the entry's answer"
                );
                pcre2_code_free_8(code);
                pcre2_code_free_8(plain);
            }
        }
    }

    /// A pattern matched before `pcre2_jit_compile` has its automaton
    /// built without the mapper, which `pcre2_jit_compile` then gives it
    /// (`Linear::jit`): after the window of asks (`ENTRY_WINDOW`) the
    /// one-pass entry is as for a pattern JIT-compiled first, its code made
    /// by the window's last ask, and the next call is the entry's.
    #[test]
    fn jit_compile_after_a_match_opens_the_entry() {
        // What the linear engine builds on the first calls, before TIER's window.
        cg_pcre2::linear::tier_off_for_tests();
        use cg_pcre2::linear::native::{ENTRY_WINDOW, entry_state};
        // As in `the_window_decides_the_entry`.
        let native = maps_linear();
        for c in ENTRY_CASES {
            let name = String::from_utf8_lossy(c.pattern);
            let code = compile_with(c.pattern, c.options);
            // SAFETY: live code until freed below.
            unsafe {
                let r = crate::code::resolve(code.cast_const()).unwrap();
                let want = run(pcre2_match_8, code, c.subject, 0, 0);
                // A subject without the pattern's literal (the last case)
                // is turned away before the automaton is built, which then
                // takes the mapper from the Linear when it is.
                assert_eq!(
                    entry_state(r.regex()),
                    (None, false, want.0 > 0),
                    "{name}: after one call: got = decided or not built, wanted = built only"
                );
                assert_word(
                    r.regex(),
                    c.options,
                    false,
                    &format!("{name}: before jit_compile"),
                );
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                assert_word(
                    r.regex(),
                    c.options,
                    true,
                    &format!("{name}: after jit_compile"),
                );
                for k in 1..=ENTRY_WINDOW {
                    assert_eq!(
                        run(pcre2_match_8, code, c.subject, 0, 0),
                        want,
                        "{name}: call {k}'s answer after jit_compile"
                    );
                }
                let (entry, decided, _) = entry_state(r.regex());
                // A search that opened the entry (the table route's tries
                // make the unanchored search's code) leaves it to be decided
                // by the ask of a call the entry turns away; the calls it
                // takes ask nothing.
                let decided = decided || (native && entry.is_some());
                let wanted = if native {
                    (c.entry, c.decided)
                } else {
                    (None, !cfg!(miri))
                };
                assert_word(
                    r.regex(),
                    c.options,
                    true,
                    &format!("{name}: after the window"),
                );
                assert_eq!((entry, decided), wanted, "{name}: entry after the window");
                assert_eq!(
                    run(pcre2_match_8, code, c.subject, 0, 0),
                    want,
                    "{name}: the entry's answer"
                );
                pcre2_code_free_8(code);
            }
        }
    }

    /// An anchored pattern whose window of asks were all gate rejects
    /// (a router's patterns) opens its entry with no code (kind 4,
    /// `Linear::ask_entry`): the gate answers the calls it rules out, and
    /// they build nothing, those the entry turns away (`PCRE2_NO_JIT`)
    /// included. The first call past the gate makes the automaton, the
    /// table and its code, and when it makes no code (a pattern with no
    /// one-pass table, or no encoder) the entry closes. Every answer is
    /// the matcher's.
    #[test]
    fn rejects_open_the_entry_with_no_code() {
        // What the linear engine builds on the first calls, before TIER's window.
        cg_pcre2::linear::tier_off_for_tests();
        use cg_pcre2::linear::native::{ENTRY_WINDOW, entry_state, onepass_native};
        use cg_pcre2::options::{MatchOptions, NO_JIT};
        if cfg!(miri) {
            return;
        }
        let native = maps_linear();
        struct Case {
            pattern: &'static [u8],
            reject: &'static [u8],
            pass: &'static [u8],
            // Whether the first call past the gate makes code.
            code: bool,
        }
        let cases = [
            Case {
                pattern: br"^/api/v1/posts/(\d+)$",
                reject: b"/teams/team-1",
                pass: b"/api/v1/posts/12",
                code: native,
            },
            Case {
                pattern: br"^/api/v1/posts/(\d+)/edit$",
                reject: b"/static/js/app.1.js",
                pass: b"/api/v1/posts/7/edit",
                code: native,
            },
            Case {
                // Not one-pass: the build makes no table.
                pattern: br"^/api/(\w+)(\w+)$",
                reject: b"/teams/team-1",
                pass: b"/api/ab",
                code: false,
            },
        ];
        for c in cases {
            let name = String::from_utf8_lossy(c.pattern);
            let code = compile(c.pattern);
            let plain = compile(c.pattern);
            // SAFETY: live code until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let r = crate::code::resolve(code.cast_const()).unwrap();
                let check = |f: MatchFn, s: &[u8], o: u32, what: &str| {
                    assert_eq!(
                        run(f, code, s, 0, o),
                        run(pcre2_match_8, plain, s, 0, o),
                        "{name}: {what}'s answer"
                    );
                };
                for _ in 0..ENTRY_WINDOW {
                    check(pcre2_match_8, c.reject, 0, "a reject in the window");
                }
                assert_eq!(
                    entry_state(r.regex()),
                    (Some(4), false, false),
                    "{name}: after the window: got = built or decided, wanted = an entry with no code"
                );
                assert_word(
                    r.regex(),
                    0,
                    true,
                    &format!("{name}: kind 4 after the window"),
                );
                assert!(
                    r.regex().native_may(&MatchOptions::with_options(0)),
                    "{name}: the entry with no code is closed"
                );
                // The gate answers kind 4's rejects before any route.
                let mo = MatchOptions::with_options(0);
                assert!(
                    r.regex().native_ready_at(c.reject, 0, &mo).1,
                    "{name}: kind 4's reject before the routes"
                );
                assert!(
                    !r.regex().native_ready_at(c.pass, 0, &mo).1,
                    "{name}: kind 4's pass before the routes"
                );
                for f in [pcre2_match_8 as MatchFn, pcre2_jit_match_8 as MatchFn] {
                    for _ in 0..4 {
                        check(f, c.reject, 0, "a reject the gate answers");
                    }
                }
                check(
                    pcre2_match_8,
                    c.reject,
                    NO_JIT,
                    "a reject the entry turns away",
                );
                assert_eq!(
                    entry_state(r.regex()),
                    (Some(4), false, false),
                    "{name}: after rejects: got = built or decided, wanted = nothing built"
                );
                check(pcre2_match_8, c.pass, 0, "the first call past the gate");
                assert_eq!(
                    entry_state(r.regex()),
                    (Some(4), true, true),
                    "{name}: after the first call past the gate"
                );
                assert_eq!(
                    onepass_native(r.regex()) == Some(true),
                    c.code,
                    "{name}: code after the first call past the gate"
                );
                assert_eq!(
                    r.regex().native_may(&MatchOptions::with_options(0)),
                    c.code,
                    "{name}: the entry is open after the first call past the gate"
                );
                assert_word(
                    r.regex(),
                    0,
                    true,
                    &format!("{name}: kind 4 after the first call past the gate"),
                );
                for f in [pcre2_match_8 as MatchFn, pcre2_jit_match_8 as MatchFn] {
                    for s in [c.reject, c.pass] {
                        check(f, s, 0, "a call after the build");
                    }
                }
                pcre2_code_free_8(code);
                pcre2_code_free_8(plain);
            }
        }
    }

    /// A start-anchored pattern whose calls without `PCRE2_ANCHORED` go to
    /// the VM (`Linear::dollar_to_vm`) gets no entry with no code (kind 4)
    /// from a window of rejects: kind 4 takes every call once the first
    /// call past the gate makes the code, and the entry's kind is set
    /// once, so it could not become kind 2. It gets no entry, and after
    /// the build its calls answer the match limit as `pcre2_match` with no
    /// native code (JS6, #1582).
    #[test]
    fn rejects_open_no_gate_entry_under_a_cr_dollar() {
        cg_pcre2::linear::tier_off_for_tests();
        use cg_pcre2::linear::native::{ENTRY_WINDOW, entry_state};
        use cg_pcre2::options::{ANCHORED, NOTBOL};
        if cfg!(miri) {
            return;
        }
        // Each pattern, a subject its gate rejects, and one past the gate
        // that is `PCRE2_ERROR_MATCHLIMIT` at a match limit of 1.
        let cases: [(&[u8], &[u8], &[u8]); 2] = [
            (br"(*CR)^/api/(ab|cd)e$", b"/teams/team-1", b"/api/abe"),
            (br"(*NUL)\A/x(a|b)c$", b"/teams/team-1", b"/xbc"),
        ];
        for (p, reject, pass) in cases {
            let name = String::from_utf8_lossy(p);
            let code = compile(p);
            let plain = compile(p);
            // SAFETY: live code objects and a match context until the
            // frees below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let r = crate::code::resolve(code.cast_const()).unwrap();
                for _ in 0..ENTRY_WINDOW {
                    assert_eq!(
                        run(pcre2_match_8, code, reject, 0, 0),
                        run(pcre2_match_8, plain, reject, 0, 0)
                    );
                }
                // Decided, with no entry: not kind 4.
                assert_eq!(
                    entry_state(r.regex()).0,
                    None,
                    "{name}: after the window of rejects"
                );
                assert!(
                    entry_state(r.regex()).1,
                    "{name}: undecided after the window"
                );
                // The first call past the gate, which would make kind 4's code.
                assert_eq!(
                    run(pcre2_match_8, code, pass, 0, 0),
                    run(pcre2_match_8, plain, pass, 0, 0)
                );
                for f in [pcre2_match_8 as MatchFn, pcre2_jit_match_8 as MatchFn] {
                    let _ = run(f, code, pass, 0, 0);
                }
                let kind = entry_state(r.regex()).0;
                assert!(
                    matches!(kind, None | Some(2)),
                    "{name}: entry kind {kind:?} after the build"
                );
                let mc = pcre2_match_context_create_8(ptr::null_mut());
                for ml in [1, 2, cg_pcre2::defaults::MATCH_LIMIT] {
                    pcre2_set_match_limit_8(mc, ml);
                    for s in [pass, reject, b"/api/cde\r/api/abe", b"/xa\rc", b""] {
                        for at in 0..=s.len() {
                            for opt in [0, ANCHORED, NOTBOL] {
                                let want = run_in(pcre2_match_8, plain, s, at, opt, mc);
                                let want_jit =
                                    run_in(pcre2_match_8, plain, s, at, opt & !ANCHORED, mc);
                                for (what, f, want) in [
                                    ("pcre2_match", pcre2_match_8 as MatchFn, &want),
                                    ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn, &want_jit),
                                ] {
                                    assert_eq!(
                                        &run_in(f, code, s, at, opt, mc),
                                        want,
                                        "{what} {name} on {:?} at {at}, options {opt:#x}, match limit {ml}",
                                        String::from_utf8_lossy(s),
                                    );
                                }
                            }
                        }
                    }
                }
                pcre2_set_match_limit_8(mc, 1);
                assert_eq!(
                    run_in(pcre2_match_8, code, pass, 0, 0, mc).0,
                    cg_pcre2::codes::ERROR_MATCHLIMIT,
                    "{name} at a match limit of 1"
                );
                pcre2_match_context_free_8(mc);
                pcre2_code_free_8(code);
                pcre2_code_free_8(plain);
            }
        }
    }

    /// Once the window has decided the entry, `run_begun` answers a call the
    /// gate or the required unit rules out before any route
    /// (`Regex::native_ready_at`, #1260): only calls with no match, never
    /// one with an offset limit, and with the match data as the matcher
    /// leaves it (return code, ovector, start, mark, matched subject).
    #[test]
    fn the_gate_answers_before_the_routes() {
        cg_pcre2::linear::tier_off_for_tests();
        use crate::matching::{pcre2_get_mark_8, pcre2_get_startchar_8};
        use cg_pcre2::linear::native::ENTRY_WINDOW;
        use cg_pcre2::options::{COPY_MATCHED_SUBJECT, MatchOptions};
        if cfg!(miri) {
            return;
        }
        type Report = (c_int, Vec<usize>, usize, bool);
        // A call of `f` on `s` after one on `first`, on one match data, as
        // PHP's reuse of its match data: the ovector the second call leaves.
        // SAFETY (for callers): live code.
        unsafe fn report(f: MatchFn, code: *mut Code, first: &[u8], s: &[u8], o: u32) -> Report {
            // SAFETY: the caller's code, a fresh match data block, valid subjects.
            unsafe {
                let md = pcre2_match_data_create_8(4, ptr::null_mut());
                f(code, first.as_ptr(), first.len(), 0, 0, md, ptr::null_mut());
                let rc = f(code, s.as_ptr(), s.len(), 0, o, md, ptr::null_mut());
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 8).to_vec();
                let r = (
                    rc,
                    ov,
                    pcre2_get_startchar_8(md),
                    pcre2_get_mark_8(md).is_null(),
                );
                pcre2_match_data_free_8(md);
                r
            }
        }
        struct Case {
            pattern: &'static [u8],
            pass: &'static [u8],
            rejects: &'static [&'static [u8]],
            // Subjects that lack the required unit, which decide its profile.
            lacking: &'static [u8],
        }
        let cases = [
            Case {
                pattern: br"^/api/v1/posts/(\d+)$",
                pass: b"/api/v1/posts/12",
                rejects: &[b"/teams/team-1", b"/api", b""],
                lacking: b"",
            },
            Case {
                pattern: br"^(\d{4})-(0[1-9]|1[0-2])-(\d{2})$",
                pass: b"2024-05-17",
                rejects: &[b"user_4821", b"12"],
                lacking: b"",
            },
            Case {
                pattern: br"^[\w.+-]+@[\w-]+(?:\.[\w-]+)+$",
                pass: b"a.b@example.com",
                rejects: &[b"thecachevalue"],
                lacking: b"holmesstreetserver",
            },
        ];
        let mo = MatchOptions::with_options(0);
        let mut limited = MatchOptions::with_options(0);
        limited.limits.offset_limit = 100;
        for c in cases {
            let name = String::from_utf8_lossy(c.pattern);
            let code = compile(c.pattern);
            let plain = compile(c.pattern);
            // SAFETY: live code until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let r = crate::code::resolve(code.cast_const()).unwrap();
                for k in 0..2 * ENTRY_WINDOW {
                    let s = if k % 2 == 0 { c.pass } else { c.rejects[0] };
                    assert_eq!(
                        run(pcre2_jit_match_8, code, s, 0, 0),
                        run(pcre2_match_8, plain, s, 0, 0),
                        "{name}: window"
                    );
                }
                if !c.lacking.is_empty() {
                    // The required unit's profile: every call lacks it.
                    for _ in 0..64 {
                        assert_eq!(
                            run(pcre2_jit_match_8, code, c.lacking, 0, 0).0,
                            -1,
                            "{name}: profile"
                        );
                    }
                }
                let lacking: &[&[u8]] = if c.lacking.is_empty() {
                    &[]
                } else {
                    &[c.lacking]
                };
                for &s in c.rejects.iter().chain(lacking) {
                    let what = String::from_utf8_lossy(s);
                    if maps_linear() {
                        assert!(
                            r.regex().native_ready_at(s, 0, &mo).1,
                            "{name}: {what:?} is ruled out"
                        );
                    }
                    assert!(
                        !r.regex().native_ready_at(s, 0, &limited).1,
                        "{name}: {what:?} with an offset limit"
                    );
                }
                assert!(
                    !r.regex().native_ready_at(c.pass, 0, &mo).1,
                    "{name}: the pass is not ruled out"
                );
                for &s in [c.pass].iter().chain(c.rejects).chain(lacking) {
                    for o in [0, COPY_MATCHED_SUBJECT, NO_UTF_CHECK] {
                        let what = String::from_utf8_lossy(s);
                        assert_eq!(
                            report(pcre2_jit_match_8, code, c.pass, s, o),
                            report(pcre2_match_8, plain, c.pass, s, o),
                            "{name}: {what:?} with options {o:#x}"
                        );
                        assert_eq!(
                            report(pcre2_match_8, code, c.pass, s, o),
                            report(pcre2_match_8, plain, c.pass, s, o),
                            "{name}: {what:?} with options {o:#x} (pcre2_match)"
                        );
                    }
                }
                pcre2_code_free_8(code);
                pcre2_code_free_8(plain);
            }
        }
    }

    /// The route `run_begun` takes for `code` with match options `o`: `None`
    /// with no mapper, else 0 when the ready word turns the call away, 1
    /// when it takes it for the entry, 2 when the fast route takes it first
    /// (`Regex::native_ready`, `NativeWord::fast`).
    fn route(code: *mut Code, o: u32) -> Option<u8> {
        // SAFETY: tests pass live code objects.
        let code = unsafe { crate::code::resolve(code.cast_const()) }.unwrap();
        let regex = code.regex();
        let word = regex.native_ready();
        if !word.mapped() {
            None
        } else if word.fast(o) {
            Some(2)
        } else if word.takes(o) {
            Some(1)
        } else {
            Some(0)
        }
    }

    // The fast route (`run_begun`'s route 2, `fast_route`): an unanchored
    // pattern its find code (JF1) answers takes it once the entry opens,
    // answering as the matcher does (`native_entry_answers_as_the_matcher`
    // compares every call). A pattern with a synthetic group, and
    // `PCRE2_NO_JIT`, never take it.
    #[test]
    fn the_fast_route_takes_a_find_patterns_calls() {
        cg_pcre2::linear::tier_off_for_tests();
        use cg_pcre2::options::NO_JIT;
        let code = compile(br"\{\{\s*(\w+)\s*\}\}");
        let tail = compile(br"(a)$");
        let subject = b"a {{ x }} {{y}}";
        // SAFETY: live objects until freed below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            assert_eq!(pcre2_jit_compile_8(tail, JIT_COMPLETE), 0);
            for _ in 0..cg_pcre2::linear::native::ENTRY_WINDOW {
                run(pcre2_jit_match_8, code, subject, 0, 0);
                run(pcre2_jit_match_8, tail, b"xa", 0, 0);
            }
            if maps_linear() {
                assert_eq!(route(code, 0), Some(2));
                assert_eq!(route(code, NO_UTF_CHECK), Some(2));
                assert_eq!(route(code, NO_JIT), Some(0));
                assert_ne!(route(tail, 0), Some(2));
            }
            // An offset limit on a pattern compiled without
            // PCRE2_USE_OFFSET_LIMIT fails the call, on a subject the gate
            // rules out too, and leaves the route on.
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            crate::context::pcre2_set_offset_limit_8(mc, 0);
            for s in [&b""[..], &subject[..]] {
                let bad = run_in(pcre2_jit_match_8, code, s, 0, 0, mc);
                assert_eq!(bad, run_in(pcre2_match_8, code, s, 0, NO_JIT, mc));
                assert_eq!(bad.0, codes::ERROR_BADOFFSETLIMIT, "{s:?}: offset limit");
            }
            pcre2_match_context_free_8(mc);
            if maps_linear() {
                assert_eq!(route(code, 0), Some(2), "route after an offset limit");
            }
            assert_eq!(
                run(pcre2_jit_match_8, code, subject, 0, 0),
                (2, vec![2, 9, 5, 6])
            );
            assert_eq!(
                run(pcre2_jit_match_8, code, subject, 9, 0),
                (2, vec![10, 15, 12, 13])
            );
            assert_eq!(
                run(pcre2_jit_match_8, code, subject, 15, 0).0,
                codes::ERROR_NOMATCH
            );
            pcre2_code_free_8(code);
            pcre2_code_free_8(tail);
        }
    }

    // A pattern with no groups gets the dense route (kind 7, #1256) from
    // the window's last ask: its calls take the fast route to the dense
    // DFA, and answer as the matcher. A pattern with a tail `$` (its
    // synthetic group) and `PCRE2_NO_JIT` never take it.
    #[test]
    fn the_window_opens_the_dense_route() {
        cg_pcre2::linear::tier_off_for_tests();
        use cg_pcre2::linear::native::{ENTRY_WINDOW, entry_state};
        use cg_pcre2::options::NO_JIT;
        let code = compile(br"\s*[,;]\s*|\s+");
        let plain = compile(br"\s*[,;]\s*|\s+");
        let tail = compile(br"a\s+b$");
        let subject = b"the of, cache and ;  user";
        // SAFETY: live objects until freed below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            assert_eq!(pcre2_jit_compile_8(tail, JIT_COMPLETE), 0);
            for k in 1..=ENTRY_WINDOW {
                run(pcre2_jit_match_8, code, subject, 0, 0);
                run(pcre2_jit_match_8, tail, b"a b", 0, 0);
                if k < ENTRY_WINDOW && !cfg!(miri) {
                    assert_eq!(route(code, 0), Some(0), "route after {k} calls");
                }
            }
            if !cfg!(miri) {
                let r = crate::code::resolve(code.cast_const()).unwrap();
                assert_eq!(entry_state(r.regex()).0, Some(7));
                assert_word(r.regex(), 0, true, "the dense route");
                assert_eq!(route(code, 0), Some(2));
                assert_eq!(route(code, NO_UTF_CHECK), Some(2));
                assert_eq!(route(code, NO_JIT), Some(0));
                // Calls the route would give back go to the matcher at once.
                assert_eq!(route(code, ANCHORED), Some(0));
                assert_eq!(route(code, cg_pcre2::options::NOTBOL), Some(0));
                assert_ne!(route(tail, 0), Some(2));
            }
            let mut at = 0;
            let mut pieces = 0;
            loop {
                let got = run(pcre2_jit_match_8, code, subject, at, NO_UTF_CHECK);
                assert_eq!(
                    got,
                    run(pcre2_match_8, plain, subject, at, NO_UTF_CHECK),
                    "at {at}"
                );
                if got.0 < 0 {
                    break;
                }
                pieces += 1;
                at = got.1[1];
            }
            assert_eq!(pieces, 4);
            pcre2_code_free_8(code);
            pcre2_code_free_8(plain);
            pcre2_code_free_8(tail);
        }
    }

    // The dense route (kind 7, #1256) answers as the VM: rc, ovector and
    // startchar of every call on every rest and start, against the same
    // pattern compiled for the VM alone (`CG_PCRE2_EXTRA_NO_LINEAR`). The
    // starts that are no run walk the DFA unanchored on short rests; the
    // last pattern's DFA is past the build's limits, so its route's first
    // call turns the route off (`fast_dense`'s `fast_off`) and its calls go
    // to the matcher. Under Miri only each whole subject from its first two
    // starts, as every rest and start took over 7 minutes there
    // (ci/miri.sh).
    #[test]
    fn the_dense_route_answers_as_the_vm() {
        cg_pcre2::linear::tier_off_for_tests();
        use crate::matching::pcre2_get_startchar_8;
        use cg_pcre2::linear::native::{ENTRY_WINDOW, dense_built, entry_state};
        let miri = cfg!(miri);
        let long = b"Holmes street of, error and ;  value timeout the admin with server x";
        let cases: [(&[u8], &[&[u8]]); 6] = [
            (br"\s*[,;]\s*|\s+", &[b"the of, cache and ;  user", long]),
            (br"\bab\b|c", &[b"xab ab-c", b"abab"]),
            (br"[#@%&]z|\t+", &[b"a#z\t\tb&", b"aaaaaaaa"]),
            (br"x*", &[b"axxb", b""]),
            (br"(?i)^[a-z_][a-z0-9_]{2,31}\z", &[b"user_42", b"9ab"]),
            (br"[ab]*a[ab]{10}", &[b"xbbabababbabababx", b"aaaa"]),
        ];
        let mut compared = 0;
        for (i, (p, subjects)) in cases.into_iter().enumerate() {
            let name = String::from_utf8_lossy(p);
            let code = compile(p);
            let vm = Code::raw_for_tests(
                Regex::new_tiered_up(
                    p,
                    &CompileOptions {
                        extra_options: cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
                        ..CompileOptions::default()
                    },
                )
                .unwrap(),
            );
            // SAFETY: live objects until freed below; the subjects are live
            // slices of at least `len` units.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..=ENTRY_WINDOW {
                    run(pcre2_jit_match_8, code, subjects[0], 0, 0);
                }
                if !cfg!(miri) {
                    let r = crate::code::resolve(code.cast_const()).unwrap();
                    assert_eq!(entry_state(r.regex()).0, Some(7), "{name}: the route");
                    if i == cases.len() - 1 {
                        assert_eq!(dense_built(r.regex()), Some(false), "{name}: no DFA");
                        assert_eq!(route(code, 0), Some(0), "{name}: the route is off");
                    } else {
                        assert_eq!(route(code, 0), Some(2), "{name}: the route is on");
                    }
                }
                for s in subjects {
                    let lens = if miri { s.len()..=s.len() } else { 0..=s.len() };
                    for len in lens {
                        for start in 0..=if miri { len.min(1) } else { len } {
                            for o in [0, NO_UTF_CHECK] {
                                let mut got = Vec::new();
                                for (f, c) in
                                    [(pcre2_jit_match_8 as MatchFn, code), (pcre2_match_8, vm)]
                                {
                                    let md = pcre2_match_data_create_8(4, ptr::null_mut());
                                    let rc = f(c, s.as_ptr(), len, start, o, md, ptr::null_mut());
                                    let n = usize::try_from(rc).unwrap_or(0).min(4);
                                    let ov = core::slice::from_raw_parts(
                                        pcre2_get_ovector_pointer_8(md),
                                        2 * n,
                                    )
                                    .to_vec();
                                    let sc = if rc >= 0 {
                                        pcre2_get_startchar_8(md)
                                    } else {
                                        0
                                    };
                                    got.push((rc, ov, sc));
                                    pcre2_match_data_free_8(md);
                                }
                                assert_eq!(
                                    got[0],
                                    got[1],
                                    "{name} on {:?}[..{len}] at {start}, options {o:#x}: got = the route, wanted = the VM",
                                    String::from_utf8_lossy(s)
                                );
                                compared += 1;
                            }
                        }
                    }
                }
                pcre2_code_free_8(code);
                pcre2_code_free_8(vm);
            }
        }
        assert!(compared > if miri { 40 } else { 1000 });
    }

    /// PHP's router through one match data (#1337): routes taken in turn,
    /// each anchored with a lead, so the match data's cache keeps a copy
    /// of each route's gate (`code::md_quick`), which rules out most calls.
    /// Every call answers as the same route compiled for the VM alone, on
    /// a match data of its own. Another test thread's compile or free
    /// empties the cache, so the rounds repeat until the copy has ruled
    /// out calls.
    #[cfg(not(miri))]
    #[test]
    fn the_gate_copy_answers_as_the_vm() {
        use crate::matching::quick_rejections_for_tests;
        use cg_pcre2::linear::native::ENTRY_WINDOW;
        let mut pats = Vec::new();
        for a in ["users", "orders", "items"] {
            pats.push(format!("^/api/v1/{a}$"));
            pats.push(format!(r"^/api/v1/{a}/(?<id>\d+)$"));
            pats.push(format!(r"^/api/v1/{a}/(?<id>\d+)/(?<sub>[a-z]+)$"));
            pats.push(format!(r"^/{a}/(?<slug>[\w-]+)\.(?<fmt>html|json)$"));
        }
        let paths: [&[u8]; 9] = [
            b"/api/v1/users",
            b"/api/v1/orders/12",
            b"/api/v1/items/7/notes",
            b"/api/v1/items/7/notes/2",
            b"/users/the-cache.json",
            b"/nowhere/users/1",
            b"/api/v1/usersx",
            b"/api",
            b"",
        ];
        let no_linear = CompileOptions {
            extra_options: cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::default()
        };
        let codes: Vec<_> = pats.iter().map(|p| compile(p.as_bytes())).collect();
        let vms: Vec<_> = pats
            .iter()
            .map(|p| Code::raw_for_tests(Regex::new_tiered_up(p.as_bytes(), &no_linear).unwrap()))
            .collect();
        // SAFETY: live objects until freed below; the subjects are live
        // slices.
        unsafe {
            for &c in &codes {
                assert_eq!(pcre2_jit_compile_8(c, JIT_COMPLETE), 0);
                for _ in 0..=ENTRY_WINDOW {
                    run(pcre2_jit_match_8, c, b"/zzz/zzzzzzzzzzzzzzzz", 0, 0);
                }
            }
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            quick_rejections_for_tests();
            let mut ruled = 0;
            for _ in 0..50 {
                for s in paths {
                    for (k, (&c, &vm)) in codes.iter().zip(&vms).enumerate() {
                        let rc =
                            pcre2_jit_match_8(c, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                        let pairs = usize::try_from(rc).unwrap_or(0);
                        let ov =
                            core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                                .to_vec();
                        assert_eq!(
                            (rc, ov),
                            run(pcre2_match_8, vm, s, 0, 0),
                            "{} on {:?}",
                            pats[k],
                            String::from_utf8_lossy(s)
                        );
                    }
                }
                ruled += quick_rejections_for_tests();
                if ruled > 0 {
                    break;
                }
            }
            assert!(ruled > 0, "the copy ruled out no call");
            pcre2_match_data_free_8(md);
            for c in codes.into_iter().chain(vms) {
                pcre2_code_free_8(c);
            }
        }
    }

    /// httpd's mod_rewrite through one match data (#1281): the same routes
    /// as [`the_gate_copy_answers_as_the_vm`], never given to
    /// `pcre2_jit_compile`, through `pcre2_match`. The match data's cache
    /// keeps a copy of each route's gate once its program is final, which
    /// rules out most calls, and every call answers as the VM alone, also
    /// after a later `pcre2_jit_compile`.
    #[cfg(not(miri))]
    #[test]
    fn the_gate_copy_answers_as_the_vm_without_jit() {
        use crate::matching::quick_rejections_for_tests;
        let mut pats = Vec::new();
        for a in ["users", "orders", "items"] {
            pats.push(format!("^/api/v1/{a}$"));
            pats.push(format!(r"^/api/v1/{a}/(?<id>\d+)$"));
            pats.push(format!(r"^/{a}/(?<slug>[\w-]+)\.(?<fmt>html|json)$"));
        }
        let paths: [&[u8]; 7] = [
            b"/api/v1/users",
            b"/api/v1/orders/12",
            b"/users/the-cache.json",
            b"/nowhere/users/1",
            b"/api/v1/usersx",
            b"/api",
            b"",
        ];
        let no_linear = CompileOptions {
            extra_options: cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::default()
        };
        let d = CompileOptions::default();
        let tiered = |o: &CompileOptions| -> Vec<_> {
            pats.iter()
                .map(|p| Code::raw_for_tests(Regex::new_tiered_up(p.as_bytes(), o).unwrap()))
                .collect()
        };
        let (codes, vms) = (tiered(&d), tiered(&no_linear));
        // SAFETY: live objects until freed below; the subjects are live
        // slices.
        unsafe {
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            quick_rejections_for_tests();
            let mut ruled = 0;
            for _ in 0..50 {
                for s in paths {
                    for (k, (&c, &vm)) in codes.iter().zip(&vms).enumerate() {
                        let rc = pcre2_match_8(c, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                        let pairs = usize::try_from(rc).unwrap_or(0);
                        let ov =
                            core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                                .to_vec();
                        assert_eq!(
                            (rc, ov),
                            run(pcre2_match_8, vm, s, 0, 0),
                            "{} on {:?}",
                            pats[k],
                            String::from_utf8_lossy(s)
                        );
                    }
                }
                ruled += quick_rejections_for_tests();
                if ruled > 0 {
                    break;
                }
            }
            assert!(ruled > 0, "the copy ruled out no call");
            // A match context with an offset limit, through the same match
            // data: the copy leaves the call to the matcher
            // (`QuickGate::rejects` declines a set offset limit), which
            // refuses it, the patterns having no `PCRE2_USE_OFFSET_LIMIT`.
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            crate::context::pcre2_set_offset_limit_8(mc, 0);
            for &c in &codes {
                let rc = pcre2_match_8(c, b"x".as_ptr(), 1, 0, 0, md, mc);
                assert_eq!(
                    rc,
                    codes::ERROR_BADOFFSETLIMIT,
                    "an offset limit without USE_OFFSET_LIMIT"
                );
            }
            pcre2_match_context_free_8(mc);
            // `pcre2_jit_compile` after those calls: the match data keeps
            // the copies it made, which still rule calls out before any
            // native ask (`Regex::quick_gate`), and every call answers as
            // before, as through a match data made after it.
            for &c in &codes {
                assert_eq!(pcre2_jit_compile_8(c, JIT_COMPLETE), 0);
            }
            for s in paths {
                for (k, (&c, &vm)) in codes.iter().zip(&vms).enumerate() {
                    let rc = pcre2_match_8(c, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                    let pairs = usize::try_from(rc).unwrap_or(0);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                            .to_vec();
                    let want = run(pcre2_match_8, vm, s, 0, 0);
                    let at = format!("{} on {:?}", pats[k], String::from_utf8_lossy(s));
                    assert_eq!((rc, ov), want, "{at} after jit_compile");
                    assert_eq!(
                        run(pcre2_match_8, c, s, 0, 0),
                        want,
                        "{at}: a new match data"
                    );
                }
            }
            assert!(
                quick_rejections_for_tests() > 0,
                "the kept copies rule calls out after jit_compile"
            );
            // Patterns with no linear program have no entry to decide: after
            // `pcre2_jit_compile`, a new match data keeps their copies too.
            let md2 = pcre2_match_data_create_8(4, ptr::null_mut());
            for &vm in &vms {
                assert_eq!(pcre2_jit_compile_8(vm, JIT_COMPLETE), 0);
            }
            for s in paths {
                for (k, (&c, &vm)) in codes.iter().zip(&vms).enumerate() {
                    let rc = pcre2_match_8(vm, s.as_ptr(), s.len(), 0, 0, md2, ptr::null_mut());
                    let pairs = usize::try_from(rc).unwrap_or(0);
                    let ov =
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md2), 2 * pairs)
                            .to_vec();
                    let at = format!("{} on {:?}", pats[k], String::from_utf8_lossy(s));
                    assert_eq!(
                        (rc, ov),
                        run(pcre2_match_8, c, s, 0, 0),
                        "{at}: no linear program, jitted"
                    );
                }
            }
            assert!(
                quick_rejections_for_tests() > 0,
                "no copy for a jitted pattern with no linear program"
            );
            pcre2_match_data_free_8(md2);
            pcre2_match_data_free_8(md);
            for c in codes.into_iter().chain(vms) {
                pcre2_code_free_8(c);
            }
        }
    }

    // The lean routes (#1337) answer as the VM: rc, ovector and startchar
    // of every call on every rest and start, with every ovector size from
    // one pair to four (a match whose groups do not all fit returns 0),
    // against the same pattern compiled for the VM alone, and the text
    // each match inspected against the same call held to the matcher. The program
    // decides each pattern's facts once (`Regex::lean_facts`): a pattern
    // that sets a match limit of its own, or can match empty under
    // `(*NOTEMPTY)`, takes none, and its calls take `fast_find` as before.
    // Each case counts the calls the lean routes answered
    // (`lean_answers_for_tests`), so the comparisons are of their answers.
    #[test]
    fn the_lean_routes_answer_as_the_vm() {
        cg_pcre2::linear::tier_off_for_tests();
        use crate::matching::{
            NATIVE_OFF, cg_pcre2_get_leftchar_8, cg_pcre2_get_rightchar_8, pcre2_get_startchar_8,
        };
        use cg_pcre2::linear::lean_answers_for_tests;
        use cg_pcre2::linear::native::ENTRY_WINDOW;
        let miri = cfg!(miri);
        // (pattern, its lean facts (dense, find), subjects)
        type Case<'a> = (&'a [u8], (bool, bool), &'a [&'a [u8]]);
        let cases: [Case<'_>; 10] = [
            (
                br"\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}",
                (false, true),
                &[b"a {{ x|up }} {{y}} {{", b"{{z}}"],
            ),
            (
                br"^(\d{4})-(0[1-9]|1[0-2])-(\d{2})$",
                (false, false),
                &[b"2024-11-20", b"2024-13-01\n"],
            ),
            (
                br"^/api/(?<id>\d+)/(?<sub>[a-z]+)$",
                (false, false),
                &[b"/api/12/notes", b"/api/x"],
            ),
            (
                br"\s*[,;]\s*|\s+",
                (true, true),
                &[b"the of, cache and ;  user"],
            ),
            (
                br"(?i)^[a-z_][a-z0-9_]{2,31}\z",
                (true, true),
                &[b"user_42", b"9ab cd"],
            ),
            (
                br"(*LIMIT_MATCH=1000)\{\{(\w+)\}\}",
                (false, false),
                &[b"a {{x}} b"],
            ),
            (br"(*NOTEMPTY)(a*)b?", (false, false), &[b"xaab"]),
            (br"\bab\b|c", (true, true), &[b"xab ab-c", b"abab"]),
            (br"\b(\w+)=\b", (false, true), &[b"a=b cd=", b"=x"]),
            (br"\B(\w)=", (false, true), &[b"a=b cd=", b"=x"]),
        ];
        let mut compared = 0;
        for (p, facts, subjects) in cases {
            let name = String::from_utf8_lossy(p);
            let code = compile(p);
            let vm = Code::raw_for_tests(
                Regex::new_tiered_up(
                    p,
                    &CompileOptions {
                        extra_options: cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
                        ..CompileOptions::default()
                    },
                )
                .unwrap(),
            );
            // SAFETY: live objects until freed below; the subjects are live
            // slices of at least `len` units.
            unsafe {
                let r = crate::code::resolve(code.cast_const()).unwrap();
                assert_eq!(r.regex().lean_facts(), facts, "{name}: the lean facts");
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..=ENTRY_WINDOW {
                    run(pcre2_jit_match_8, code, subjects[0], 0, 0);
                }
                // The dense code made by the next walk that counts, so the
                // comparisons below run it from every start whose entry is
                // its own (`run_dense`): the `preg_split` pattern's, from
                // any start (#1337).
                cg_pcre2::linear::native::make_dense_next(r.regex());
                run(pcre2_jit_match_8, code, subjects[0], 0, 0);
                if p == br"\s*[,;]\s*|\s+" && maps_linear() {
                    assert_eq!(
                        cg_pcre2::linear::native::dense_made(r.regex()),
                        [true, false],
                        "{name}: the dense code"
                    );
                }
                lean_answers_for_tests();
                for s in subjects {
                    let lens = if miri { s.len()..=s.len() } else { 0..=s.len() };
                    for len in lens {
                        for start in 0..=if miri { len.min(1) } else { len } {
                            for (o, pairs) in [(0, 1), (NO_UTF_CHECK, 2), (0, 3), (NO_UTF_CHECK, 4)]
                            {
                                let mut got = Vec::new();
                                // The route, the VM, and the same call held
                                // to the matcher (`native_off`).
                                for (f, c, off) in [
                                    (pcre2_jit_match_8 as MatchFn, code, false),
                                    (pcre2_match_8, vm, false),
                                    (pcre2_jit_match_8, code, true),
                                ] {
                                    NATIVE_OFF.with(|n| n.set(off));
                                    let md = pcre2_match_data_create_8(pairs, ptr::null_mut());
                                    let rc = f(c, s.as_ptr(), len, start, o, md, ptr::null_mut());
                                    let n = if rc == 0 {
                                        pairs as usize
                                    } else {
                                        usize::try_from(rc).unwrap_or(0)
                                    };
                                    let ov = core::slice::from_raw_parts(
                                        pcre2_get_ovector_pointer_8(md),
                                        2 * n,
                                    )
                                    .to_vec();
                                    let sc = if rc >= 0 {
                                        (
                                            pcre2_get_startchar_8(md),
                                            cg_pcre2_get_leftchar_8(md),
                                            cg_pcre2_get_rightchar_8(md),
                                        )
                                    } else {
                                        (0, 0, 0)
                                    };
                                    got.push((rc, ov, sc));
                                    pcre2_match_data_free_8(md);
                                    NATIVE_OFF.with(|n| n.set(false));
                                }
                                let at = format!(
                                    "{name} on {:?}[..{len}] at {start}, options {o:#x}, {pairs} pairs",
                                    String::from_utf8_lossy(s)
                                );
                                // The inspected text is the linear engine's
                                // (ABI-013), so it is the matcher's.
                                assert_eq!(
                                    (&got[0].0, &got[0].1, got[0].2.0),
                                    (&got[1].0, &got[1].1, got[1].2.0),
                                    "{at}: got = the route, wanted = the VM"
                                );
                                assert_eq!(
                                    got[0], got[2],
                                    "{at}: got = the route, wanted = the matcher"
                                );
                                compared += 1;
                            }
                        }
                    }
                }
                // The calls compared above are the lean routes' answers: the
                // dense case's from `lean_dense`, a kind 5 case's from
                // `lean_find` where its find code maps, and none of a
                // pattern the record turns away.
                let lean = lean_answers_for_tests();
                if facts == (false, false) {
                    assert_eq!(lean, [0, 0], "{name}: no lean answers");
                } else if !miri && facts.0 {
                    assert!(lean[0] > 0, "{name}: lean_dense answered none");
                } else if !miri && maps_linear() {
                    assert!(lean[1] > 0, "{name}: lean_find answered none");
                }
                pcre2_code_free_8(code);
                pcre2_code_free_8(vm);
            }
        }
        assert!(compared > if miri { 20 } else { 1000 });
        // #2070: a heap limit below what the lowering's `Hir` takes sends
        // the call to the VM, built or not. After calls on the default
        // limit warmed a lean route, a call under such a limit takes
        // neither route and answers as the same call on a fresh code
        // object, which builds nothing. `lean_dense` is the route a small
        // limit reaches: `lean_find` also turns away any call whose heap
        // limit is below the meta engine's cache bound (at least about
        // 18,700 KiB, ABI-013), above what these patterns' `Hir` takes.
        {
            use crate::context::pcre2_set_heap_limit_8;
            let (p, s) = (&br"(?:ab|cd)*x"[..], &b"zzabcdx"[..]);
            let name = String::from_utf8_lossy(p);
            let code = compile(p);
            let fresh = compile(p);
            // SAFETY: live objects until freed below.
            unsafe {
                let r = crate::code::resolve(code.cast_const()).unwrap();
                assert_eq!(
                    r.regex().lean_facts(),
                    (true, true),
                    "{name}: the lean facts"
                );
                let kib = cg_pcre2::linear::lower_kib_for_tests(r.regex()).unwrap();
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                assert_eq!(pcre2_jit_compile_8(fresh, JIT_COMPLETE), 0);
                for _ in 0..=ENTRY_WINDOW {
                    run(pcre2_jit_match_8, code, s, 0, 0);
                }
                cg_pcre2::linear::native::make_dense_next(r.regex());
                run(pcre2_jit_match_8, code, s, 0, 0);
                lean_answers_for_tests();
                let warm = run(pcre2_jit_match_8, code, s, 0, 0);
                let lean = lean_answers_for_tests();
                // (Under Miri no native code runs, so no lean answer, as
                // above.)
                assert!(
                    miri || lean[0] > 0,
                    "{name}: default limit: got = {lean:?}, wanted = a lean answer"
                );
                let mc = pcre2_match_context_create_8(ptr::null_mut());
                assert_eq!(pcre2_set_heap_limit_8(mc, kib - 1), 0);
                for start in 0..=s.len() {
                    let got = run_in(pcre2_jit_match_8, code, s, start, 0, mc);
                    let lean = lean_answers_for_tests();
                    let want = run_in(pcre2_jit_match_8, fresh, s, start, 0, mc);
                    assert_eq!(
                        lean,
                        [0, 0],
                        "{name} at {start}, heap limit {} KiB: got = a lean answer, wanted = none",
                        kib - 1
                    );
                    assert_eq!(
                        got, want,
                        "{name} at {start}: got = the warm code, wanted = a fresh one"
                    );
                }
                assert_eq!(
                    run(pcre2_jit_match_8, code, s, 0, 0),
                    warm,
                    "{name}: default limit again"
                );
                pcre2_match_context_free_8(mc);
                pcre2_code_free_8(code);
                pcre2_code_free_8(fresh);
            }
        }
    }

    // #1775: a depth limit of 0 or 1 trips every attempt before its first
    // item, so after calls on the default limits warmed a lean route, a
    // call under such a limit takes neither route and gives
    // `PCRE2_ERROR_DEPTHLIMIT`, as the same call on a fresh code object
    // does. `lean_dense` answers the first pattern, `lean_find` the second.
    #[test]
    fn a_depth_limit_below_2_takes_no_lean_route() {
        cg_pcre2::linear::tier_off_for_tests();
        use crate::context::pcre2_set_depth_limit_8;
        use cg_pcre2::linear::lean_answers_for_tests;
        use cg_pcre2::linear::native::ENTRY_WINDOW;
        let miri = cfg!(miri);
        let cases: [(&[u8], &[u8], usize); 2] = [
            (br"(?:ab|cd)*x", b"zzabcdx", 0),
            (br"\b(\w+)=\b", b"a=b cd=", 1),
        ];
        for (p, s, route) in cases {
            let name = String::from_utf8_lossy(p);
            let code = compile(p);
            let fresh = compile(p);
            // SAFETY: live objects until freed below.
            unsafe {
                let r = crate::code::resolve(code.cast_const()).unwrap();
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                assert_eq!(pcre2_jit_compile_8(fresh, JIT_COMPLETE), 0);
                for _ in 0..=ENTRY_WINDOW {
                    run(pcre2_jit_match_8, code, s, 0, 0);
                }
                cg_pcre2::linear::native::make_dense_next(r.regex());
                run(pcre2_jit_match_8, code, s, 0, 0);
                lean_answers_for_tests();
                let warm = run(pcre2_jit_match_8, code, s, 0, 0);
                let lean = lean_answers_for_tests();
                assert!(
                    miri || (route == 1 && !maps_linear()) || lean[route] > 0,
                    "{name}: default limit: got = {lean:?}, wanted = a lean answer"
                );
                for depth in [0, 1] {
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    assert_eq!(pcre2_set_depth_limit_8(mc, depth), 0);
                    for f in [pcre2_jit_match_8 as MatchFn, pcre2_match_8] {
                        let got = run_in(f, code, s, 0, 0, mc);
                        let lean = lean_answers_for_tests();
                        let want = run_in(f, fresh, s, 0, 0, mc);
                        assert_eq!(
                            lean,
                            [0, 0],
                            "{name}, depth limit {depth}: got = a lean answer, wanted = none"
                        );
                        assert_eq!(
                            got,
                            (cg_pcre2::codes::ERROR_DEPTHLIMIT, Vec::new()),
                            "{name}, depth limit {depth}: the warm code"
                        );
                        assert_eq!(
                            got, want,
                            "{name}, depth limit {depth}: a fresh code object"
                        );
                    }
                    pcre2_match_context_free_8(mc);
                }
                assert_eq!(
                    run(pcre2_jit_match_8, code, s, 0, 0),
                    warm,
                    "{name}: default limit again"
                );
                pcre2_code_free_8(code);
                pcre2_code_free_8(fresh);
            }
        }
    }

    // A pattern with no groups whose calls never ask for the entry
    // (`pcre2_substitute`'s) waits for the window at most `ENTRY_WINDOW`
    // searches: then its dense DFA is built as without the route, so a
    // run start walks it (#1276).
    #[test]
    fn substitute_calls_wait_for_the_window_a_bounded_time() {
        cg_pcre2::linear::tier_off_for_tests();
        use crate::substitute::pcre2_substitute_8;
        use cg_pcre2::linear::native::{ENTRY_WINDOW, dense_built, entry_state};
        let code = compile(br"foo\d+");
        let subject = b"a foo12 b foo3";
        // SAFETY: live objects until freed below; `out` has `len` units.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            let md = pcre2_match_data_create_8(1, ptr::null_mut());
            let mut got = Vec::new();
            for _ in 0..=ENTRY_WINDOW {
                let mut out = [0u8; 64];
                let mut len = out.len();
                let rc = pcre2_substitute_8(
                    code,
                    subject.as_ptr(),
                    subject.len(),
                    0,
                    cg_pcre2::substitute::SUBSTITUTE_GLOBAL,
                    md,
                    ptr::null_mut(),
                    b"<$0>".as_ptr(),
                    4,
                    out.as_mut_ptr(),
                    &mut len,
                );
                got.push((rc, out[..len].to_vec()));
            }
            assert!(
                got.iter()
                    .all(|g| g == &(2, b"a <foo12> b <foo3>".to_vec()))
            );
            let r = crate::code::resolve(code.cast_const()).unwrap();
            assert_eq!(entry_state(r.regex()).0, None, "substitute asks nothing");
            if !cfg!(miri) {
                assert_eq!(dense_built(r.regex()), Some(true), "the DFA after the wait");
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
    }

    // A call the fast route's find arm (the entry's kind 5) gives to the
    // full path for the call's own reasons leaves the route on for the
    // pattern's later calls: a heap limit of 0, which the search's state
    // passes (`Cost::Heap`); a subject longer than the search's free work
    // under a match limit below its work at one position (`Cost::Vm`); and
    // a short rest once the required unit's profile kept the check. Each
    // call answers as the matcher, and the plain call after it takes the
    // route and answers as before.
    #[test]
    fn a_call_the_fast_route_gives_back_leaves_it_on() {
        cg_pcre2::linear::tier_off_for_tests();
        use cg_pcre2::options::NO_JIT;
        let pattern = br"\{\{\s*(\w+)\s*\}\}";
        let subject = b"a {{ x }} {{y}}";
        let long: Vec<u8> = b"{{ x }}"
            .iter()
            .copied()
            .chain(core::iter::repeat_n(
                b'a',
                if cfg!(miri) { 4000 } else { 2_000_000 },
            ))
            .collect();
        let open = |code: *mut Code| {
            // SAFETY: live code.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            }
            for _ in 0..cg_pcre2::linear::native::ENTRY_WINDOW {
                run(pcre2_jit_match_8, code, subject, 0, 0);
            }
            if maps_linear() {
                assert_eq!(route(code, 0), Some(2), "route once the entry opens");
            }
        };
        let after = |code: *mut Code, what: &str| {
            if maps_linear() {
                assert_eq!(route(code, 0), Some(2), "route after {what}");
            }
            assert_eq!(
                run(pcre2_jit_match_8, code, subject, 0, 0),
                (2, vec![2, 9, 5, 6]),
                "a plain call after {what}"
            );
        };
        // SAFETY: live objects until freed below.
        unsafe {
            let heap = compile(pattern);
            open(heap);
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            crate::context::pcre2_set_heap_limit_8(mc, 0);
            assert_eq!(
                run_in(pcre2_jit_match_8, heap, subject, 0, 0, mc),
                run_in(pcre2_match_8, heap, subject, 0, NO_JIT, mc),
                "a heap limit of 0"
            );
            pcre2_match_context_free_8(mc);
            after(heap, "a heap limit of 0");
            pcre2_code_free_8(heap);

            let vm = compile(pattern);
            open(vm);
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            crate::context::pcre2_set_match_limit_8(mc, 1);
            assert_eq!(
                run_in(pcre2_jit_match_8, vm, &long, 1, 0, mc),
                run_in(pcre2_match_8, vm, &long, 1, NO_JIT, mc),
                "a long subject under a match limit of 1"
            );
            pcre2_match_context_free_8(mc);
            after(vm, "a long subject under a match limit");
            pcre2_code_free_8(vm);

            // The profile's calls (`PCRE2_NO_JIT`, which the entry turns
            // away) lack the required `}`, so the check stays.
            let short = compile(pattern);
            for _ in 0..64 {
                assert_eq!(
                    run(pcre2_match_8, short, b"{{ xyz", 0, NO_JIT).0,
                    codes::ERROR_NOMATCH
                );
            }
            open(short);
            for s in [&b"{{ xyz"[..], &subject[..]] {
                assert_eq!(
                    run(pcre2_jit_match_8, short, s, 0, 0),
                    run(pcre2_match_8, short, s, 0, NO_JIT),
                    "{s:?}: a short rest with the check kept"
                );
                if maps_linear() {
                    assert_eq!(route(short, 0), Some(2), "{s:?}: route after a short rest");
                }
            }
            pcre2_code_free_8(short);
        }
    }

    // The fast route's anchored arm (the entry's kind 6): a pattern whose
    // matches all start at the start offset takes it once the entry opens,
    // a tail `$` (a synthetic group) among them, and answers as the
    // matcher; a call it gives to the full path for its subject (a heap
    // limit of 0) leaves it on, and under every small heap or match limit
    // it answers as the matcher. A UTF pattern and one whose groups need
    // the wide slot arrays, anchored or not, never take it.
    //
    // Under Miri the entry stays closed (`make_native` is compiled out), so
    // the calls compare the matcher with itself: it runs every third limit
    // and a huge subject of 4000 units, as the full set took minutes
    // there (ci/miri.sh).
    #[test]
    fn the_fast_route_takes_an_anchored_patterns_calls() {
        cg_pcre2::linear::tier_off_for_tests();
        use cg_pcre2::options::{NO_JIT, UTF};
        let miri = cfg!(miri);
        let anchored = compile(br"^(\d+)-(\w+)");
        let tail = compile(br"^(\w+)=(\d+)$");
        let utf = compile_with(br"^(\d+)-(\w+)", UTF);
        let wide = compile(br"^(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)");
        let wide_find = compile(br"(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)");
        let cases: [(*mut Code, &[u8], &[u8]); 5] = [
            (anchored, b"12-ab", b"x12-ab"),
            (tail, b"key=42\n", b"key=4x"),
            (utf, b"12-ab", b"x12-ab"),
            (wide, b"abcdefghij", b"abcdefghix"),
            (wide_find, b"xabcdefghij", b"xabcdefghix"),
        ];
        // SAFETY: live objects until freed below.
        unsafe {
            for &(code, hit, _) in &cases {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..cg_pcre2::linear::native::ENTRY_WINDOW {
                    run(pcre2_jit_match_8, code, hit, 0, 0);
                }
            }
            if maps_linear() {
                assert_eq!(route(anchored, 0), Some(2), "anchored: route");
                assert_eq!(route(tail, 0), Some(2), "tail: route");
                assert_ne!(route(utf, 0), Some(2), "utf: route");
                assert_ne!(route(wide, 0), Some(2), "wide: route");
                assert_ne!(route(wide_find, 0), Some(2), "wide_find: route");
            }
            for &(code, hit, miss) in &cases {
                for subject in [hit, miss] {
                    for start in 0..=subject.len() {
                        assert_eq!(
                            run(pcre2_jit_match_8, code, subject, start, 0),
                            run(pcre2_match_8, code, subject, start, NO_JIT),
                            "{subject:?} from {start}"
                        );
                    }
                }
            }
            // An offset limit on a pattern compiled without
            // PCRE2_USE_OFFSET_LIMIT fails the call, on a subject the lead
            // rules out too (`led`: `anchored`'s lead is a class, which the
            // lead does not hold), and leaves the route on.
            let led = compile(br"^id=(\d+)-(\w+)");
            assert_eq!(pcre2_jit_compile_8(led, JIT_COMPLETE), 0);
            for _ in 0..cg_pcre2::linear::native::ENTRY_WINDOW {
                run(pcre2_jit_match_8, led, b"id=12-ab", 0, 0);
            }
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            crate::context::pcre2_set_offset_limit_8(mc, 0);
            for (code, s) in [
                (led, &b"x"[..]),
                (led, &b""[..]),
                (led, &b"id=12-ab"[..]),
                (anchored, &b"x"[..]),
                (anchored, &b"12-ab"[..]),
            ] {
                let bad = run_in(pcre2_jit_match_8, code, s, 0, 0, mc);
                assert_eq!(bad, run_in(pcre2_match_8, code, s, 0, NO_JIT, mc));
                assert_eq!(bad.0, codes::ERROR_BADOFFSETLIMIT, "{s:?}: offset limit");
            }
            pcre2_match_context_free_8(mc);
            if maps_linear() {
                assert_eq!(route(led, 0), Some(2), "led after an offset limit: route");
                assert_eq!(
                    route(anchored, 0),
                    Some(2),
                    "anchored after an offset limit: route"
                );
            }
            pcre2_code_free_8(led);
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            crate::context::pcre2_set_heap_limit_8(mc, 0);
            assert_eq!(
                run_in(pcre2_jit_match_8, anchored, b"12-ab", 0, 0, mc),
                run_in(pcre2_match_8, anchored, b"12-ab", 0, NO_JIT, mc)
            );
            if maps_linear() {
                assert_eq!(
                    route(anchored, 0),
                    Some(2),
                    "anchored after a heap limit: route"
                );
            }
            // A long subject, whose search's worst case the match limit can
            // be below.
            let long: Vec<u8> = b"12-"
                .iter()
                .copied()
                .chain(core::iter::repeat_n(b'a', 4000))
                .collect();
            for limit in (0..=64u32).step_by(if miri { 32 } else { 1 }) {
                for (code, subject) in [
                    (anchored, &b"12-ab"[..]),
                    (anchored, &long[..]),
                    (tail, &b"key=42\n"[..]),
                ] {
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    crate::context::pcre2_set_heap_limit_8(mc, limit);
                    assert_eq!(
                        run_in(pcre2_jit_match_8, code, subject, 0, 0, mc),
                        run_in(pcre2_match_8, code, subject, 0, NO_JIT, mc),
                        "heap limit {limit}"
                    );
                    crate::context::pcre2_set_heap_limit_8(mc, 20_000_000);
                    crate::context::pcre2_set_match_limit_8(mc, limit.max(1));
                    assert_eq!(
                        run_in(pcre2_jit_match_8, code, subject, 0, 0, mc),
                        run_in(pcre2_match_8, code, subject, 0, NO_JIT, mc),
                        "match limit {limit}"
                    );
                    pcre2_match_context_free_8(mc);
                }
            }
            // A subject long enough that the search's worst case passes the
            // free work, under a match limit below its work at a position:
            // the route gives the call to the full path (`Cost::Vm`), which
            // answers it.
            let huge: Vec<u8> = b"12-"
                .iter()
                .copied()
                .chain(core::iter::repeat_n(
                    b'a',
                    if miri { 4000 } else { 2_000_000 },
                ))
                .collect();
            for limit in [1u32, 4, 16] {
                let mc = pcre2_match_context_create_8(ptr::null_mut());
                crate::context::pcre2_set_match_limit_8(mc, limit);
                assert_eq!(
                    run_in(pcre2_jit_match_8, anchored, &huge, 0, 0, mc),
                    run_in(pcre2_match_8, anchored, &huge, 0, NO_JIT, mc),
                    "huge, match limit {limit}"
                );
                pcre2_match_context_free_8(mc);
            }
            pcre2_match_context_free_8(mc);
            for (code, _, _) in cases {
                pcre2_code_free_8(code);
            }
        }
    }

    /// The native code's entry (`matching::try_native`)
    /// answers as the matcher: `pcre2_jit_match` and `pcre2_match`, with
    /// and without it, on anchored one-pass patterns (`^`, a tail `$`,
    /// `PCRE2_ANCHORED` at compile time, a UTF pattern, a multiline `$`
    /// under `PCRE2_NEWLINE_CR`) and others, every prefix of each subject
    /// at every start offset, under the match options the entry takes and
    /// those it refuses (`PCRE2_NO_JIT` among them), default and tight
    /// match, depth and heap limits (PHP's match limit among them), with
    /// match data of 1, 2 and every pair: the return code, the ovector and
    /// `startchar`. Each `pcre2_match` also answers as `pcre2_match` on the
    /// same pattern compiled again and never passed to `pcre2_jit_compile`,
    /// the baseline with no native code at all (JIT1.md's JS6): with the
    /// entry off, the table's and the dense tables' code still run, and
    /// `PCRE2_NO_JIT` turns off neither.
    ///
    /// The entry is open only where code is mapped (`maps_linear`: aarch64,
    /// and x86-64 Linux with `x86-jit` and BMI1), and not under Miri,
    /// which compiles `make_native` out: elsewhere this
    /// compares the matcher with itself. Under Miri it makes a few calls
    /// per pattern and option, through the closed entry, as every call
    /// there would take minutes in all (ci/miri.sh).
    #[test]
    #[allow(clippy::type_complexity)]
    fn native_entry_answers_as_the_matcher() {
        // What the linear engine builds on the first calls, before TIER's window.
        cg_pcre2::linear::tier_off_for_tests();
        use crate::context::{
            pcre2_set_depth_limit_8, pcre2_set_heap_limit_8, pcre2_set_match_limit_8,
        };
        use crate::matching::{NATIVE_OFF, pcre2_get_startchar_8};
        use cg_pcre2::options::{NO_JIT, NOTBOL, NOTEOL, UTF};
        let cases: [(&[u8], u32, &[&[u8]]); 19] = [
            (
                br"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$",
                0,
                &[
                    b"https://www.example.org:8080/p/q?x=1",
                    b"http://a\n",
                    b"https:/x",
                ],
            ),
            (
                br"^/api/v1/(\w+)/(\d+)(?:/(\w+))?$",
                0,
                &[
                    b"/api/v1/orders/42/items",
                    b"/api/v1/orders/42\n",
                    b"/api/v2/x",
                ],
            ),
            (br"(\w+)=(\d*)", ANCHORED, &[b"key=123&b=", b"=1", b"k="]),
            (br"(a)(?:\B|c)", ANCHORED, &[b"ac", b"ab"]),
            (
                br"^([0-9a-f]{8})-([0-9a-f]{4})$",
                0,
                &[b"123e4567-e89b", b"123e4567-e89"],
            ),
            // The entry takes it under `PCRE2_ANCHORED` at match time, and by
            // its find code (JF1) without.
            (
                br"(\d+)-(\d+)",
                0,
                &[b"x12-345y", b"1-", b"12-345y", b"7-x 8-y"],
            ),
            (br"^(\w+) (\w+)$", 0, &[b"ab cd", b"ab cd\n"]),
            // The UTF check's error and its offset, and a start offset on a
            // continuation unit under `PCRE2_NO_UTF_CHECK`.
            (
                br"^(\w+)-(\d+)",
                UTF,
                &[b"ab-12", "\u{e9}a-1".as_bytes(), b"a-\xff1", b"\xc3-1"],
            ),
            // A multiline `$` under another newline, which `exec` leaves to
            // the VM for a search without `PCRE2_ANCHORED`: the entry is
            // kind 2 and takes only `PCRE2_ANCHORED` calls (#1582).
            (br"(*CR)^(\w+)(?m:$)", 0, &[b"ab\rcd", b"ab\ncd", b"ab\r"]),
            // Unanchored ones the find code (JF1) answers: PHP's template,
            // tokenize and logparse shapes, GNU grep's, one whose tries fail
            // often enough to resume, and one that matches at the end.
            (
                br"\{\{\s*(\w+)\s*\}\}",
                0,
                &[b"a {{ x }} {{y}} {{ z", b"{{{{a}}"],
            ),
            (
                br"(\s+|[{}()\[\];,=>.$-])",
                0,
                &[b"f($a, $b) {\n x = 1;", b"abc"],
            ),
            (
                br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
                MULTILINE,
                &[b"x \"-\"\n1.2 - - [d] \"GET /a H\" 200 5 z\n"],
            ),
            (
                br"EXPORT_SYMBOL(_GPL)?\(",
                0,
                &[
                    b"\tEINVAL; EXPORT_SYMBOL_GPL(f);",
                    b"E E E E E EXPORT_SYMBOL(",
                ],
            ),
            (br"(a+)(b)", 0, &[b"aaaaaaab", b"a a a a a ab"]),
            (br"(x?)\z", 0, &[b"abx", b"ab"]),
            // No groups: the dense route (kind 7, #1256), on rests either
            // side of `DENSE_SHORT_REST`, one with a look before its start,
            // and an anchored one.
            (
                br"\s*[,;]\s*|\s+",
                0,
                &[
                    b"the of, cache and ;  user",
                    b"Holmes street of, error and ;  value timeout the admin with server x",
                ],
            ),
            (br"\bab\b|c", 0, &[b"xab ab-c", b"abab"]),
            (br"x*", 0, &[b"axxb", b""]),
            (
                br"(?i)^[a-z_][a-z0-9_]{2,31}\z",
                0,
                &[b"user_42", b"9ab", b"ab\n"],
            ),
        ];
        let all_limits: [(u32, u32, u32); 6] = [
            (u32::MAX, u32::MAX, u32::MAX),
            (1_000_000, 100_000, u32::MAX),
            (1, 1, 0),
            (5, 2, 1),
            (100, 10, 1),
            // A heap limit alone that the search's cost passes and the
            // automaton's search state bound does not: the entry turns the
            // call away (`exec_native`).
            (u32::MAX, u32::MAX, 64),
        ];
        let miri = cfg!(miri);
        let limits = if miri {
            &all_limits[..1]
        } else {
            &all_limits[..]
        };
        let pair_counts: &[u32] = if miri { &[8] } else { &[1, 2, 8] };
        let mut compared = 0;
        for (p, copts, subjects) in cases {
            let code = compile_with(p, copts);
            // The same pattern, never passed to `pcre2_jit_compile`: no native
            // code (JS6's baseline).
            let plain = compile_with(p, copts);
            // SAFETY: live objects until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                // The window's last call after `pcre2_jit_compile` makes the
                // code and opens the entry (`Linear::ask_entry`), if a search
                // has not.
                for _ in 0..cg_pcre2::linear::native::ENTRY_WINDOW {
                    run(pcre2_match_8, code, subjects[0], 0, 0);
                }
                // The entry is open for every case here: the `^` patterns by
                // their native code, the unanchored ones by their find code
                // (JF1), `(\d+)-(\d+)` both ways; never under `PCRE2_NO_JIT`
                // (`Linear::entry_may`). The dense route (kind 7) takes only
                // calls with no option but `PCRE2_NO_UTF_CHECK`, and the
                // multiline `$` under CR's entry only `PCRE2_ANCHORED` ones.
                if maps_linear() {
                    let r = crate::code::resolve(code.cast_const()).unwrap();
                    let may = |o| {
                        r.regex()
                            .native_may(&cg_pcre2::options::MatchOptions::with_options(o))
                    };
                    let name = String::from_utf8_lossy(p);
                    let dense = cg_pcre2::linear::native::entry_state(r.regex()).0 == Some(7);
                    if p == br"(*CR)^(\w+)(?m:$)" {
                        assert!(!may(0) && may(ANCHORED), "{name}: not kind 2");
                    } else {
                        assert!(
                            may(0) && may(ANCHORED) != dense,
                            "{name}: the entry is closed"
                        );
                    }
                    assert!(
                        !may(NO_JIT) && !may(ANCHORED | NO_JIT),
                        "{name}: the entry is open under NO_JIT"
                    );
                }
                for &(ml, dl, hl) in limits {
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    if ml != u32::MAX {
                        pcre2_set_match_limit_8(mc, ml);
                        pcre2_set_depth_limit_8(mc, dl);
                    }
                    if hl != u32::MAX {
                        pcre2_set_heap_limit_8(mc, hl);
                    }
                    for s in subjects {
                        let lens = if miri { s.len()..=s.len() } else { 0..=s.len() };
                        for len in lens {
                            for start in 0..=if miri { len.min(1) } else { len } {
                                for &pairs in pair_counts {
                                    for mopts in [
                                        0,
                                        ANCHORED,
                                        NOTBOL,
                                        NOTEOL,
                                        NOTEMPTY_ATSTART,
                                        NO_UTF_CHECK,
                                        NO_JIT,
                                    ] {
                                        for (is_match, f) in [
                                            (false, pcre2_jit_match_8 as MatchFn),
                                            (true, pcre2_match_8 as MatchFn),
                                        ] {
                                            let mut got = Vec::new();
                                            // The entry off, the entry on, and for
                                            // `pcre2_match` the code never JIT compiled.
                                            for (off, c) in
                                                [(true, code), (false, code), (false, plain)]
                                                    .into_iter()
                                                    .take(if is_match { 3 } else { 2 })
                                            {
                                                NATIVE_OFF.with(|n| n.set(off));
                                                let md = pcre2_match_data_create_8(
                                                    pairs,
                                                    ptr::null_mut(),
                                                );
                                                let rc =
                                                    f(c, s.as_ptr(), len, start, mopts, md, mc);
                                                let n = usize::try_from(rc)
                                                    .unwrap_or(0)
                                                    .min(pairs as usize);
                                                let ov = core::slice::from_raw_parts(
                                                    pcre2_get_ovector_pointer_8(md),
                                                    2 * n,
                                                )
                                                .to_vec();
                                                // A UTF error's offset is its startchar.
                                                let utf_error = (codes::ERROR_UTF8_ERR21
                                                    ..=codes::ERROR_UTF8_ERR1)
                                                    .contains(&rc);
                                                let sc = if rc >= 0 || utf_error {
                                                    pcre2_get_startchar_8(md)
                                                } else {
                                                    0
                                                };
                                                got.push((rc, ov, sc));
                                                pcre2_match_data_free_8(md);
                                            }
                                            NATIVE_OFF.with(|n| n.set(false));
                                            assert_eq!(
                                                got[1],
                                                got[0],
                                                "{} on {:?}[..{len}] at {start}, options {mopts:#x}, limits {ml} {dl} {hl}, {pairs} pairs",
                                                String::from_utf8_lossy(p),
                                                String::from_utf8_lossy(s)
                                            );
                                            if is_match {
                                                assert_eq!(
                                                    got[2],
                                                    got[1],
                                                    "{} on {:?}[..{len}] at {start}, options {mopts:#x}, limits {ml} {dl} {hl}, {pairs} pairs: got = pcre2_match after pcre2_jit_compile, wanted = pcre2_match never JIT compiled",
                                                    String::from_utf8_lossy(p),
                                                    String::from_utf8_lossy(s)
                                                );
                                            }
                                            compared += 1;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    pcre2_match_context_free_8(mc);
                }
                pcre2_code_free_8(code);
                pcre2_code_free_8(plain);
            }
        }
        let floor = if miri { 300 } else { 50_000 };
        assert!(
            compared > floor,
            "compared: got = {compared}, wanted > {floor}"
        );
    }

    /// What a call answers follows its own environment, never an earlier
    /// call's: one match data and one match context reused across calls,
    /// with `pcre2_set_match_limit`, `pcre2_set_depth_limit`,
    /// `pcre2_set_heap_limit` and `pcre2_set_offset_limit` changed between
    /// them, the NULL context among them, and patterns taking turns on the
    /// one context, through `pcre2_jit_match` and `pcre2_match`, against a
    /// fresh match data and context with the same settings for each call,
    /// and against the outcomes the limits give: past what a whole call may
    /// cost, a match limit of 1000 sends the catastrophic branch to the VM,
    /// which trips it, where the default lets the linear engine answer; a
    /// heap limit of 0 trips; an offset limit of 0 keeps a match from
    /// starting past 0.
    #[test]
    fn calls_answer_to_their_own_limits() {
        use crate::context::{
            pcre2_set_depth_limit_8, pcre2_set_heap_limit_8, pcre2_set_offset_limit_8,
        };
        use cg_pcre2::options::USE_OFFSET_LIMIT;
        // Miri runs only the steps on the small patterns (2 and 3); the
        // alternation and its catastrophic subject shrink to keep it in time.
        let miri = cfg!(miri);
        let words: Vec<String> = (0..if miri { 2 } else { 1000 })
            .map(|i| format!("word{i}"))
            .collect();
        let branch = format!("(?:(x+x+)+y|{})", words.join("|"));
        let anchored = format!("^{branch}");
        // The subject the catastrophic branch's worst case covers past what
        // a whole call may cost, as `many_alternatives_under_a_small_limit`.
        let xs = vec![
            b'x';
            if miri {
                8
            } else {
                usize::try_from(cg_pcre2::defaults::MATCH_LIMIT).unwrap() / 700
            }
        ];
        let pairs = br"(\w+)=(\d*)";
        let groups = "(a)".repeat(60);
        // (pattern, compile options, subject, what the default limits give; 0 for a match whose groups
        // do not all fit the 8 pairs)
        let patterns: [(&[u8], u32, &[u8], c_int); 4] = [
            (branch.as_bytes(), 0, &xs, codes::ERROR_NOMATCH),
            (anchored.as_bytes(), 0, &xs, codes::ERROR_NOMATCH),
            (pairs, USE_OFFSET_LIMIT, b" key=123", 3),
            (groups.as_bytes(), 0, &[b'a'; 60], 0),
        ];
        #[derive(Clone, Copy, Debug)]
        enum Set {
            Defaults,
            Match(u32),
            Depth(u32),
            Heap(u32),
            Offset(usize),
        }
        // (setting, which pattern, what it answers then, if the limits
        // decide it)
        let steps: &[(Set, usize, Option<c_int>)] = &[
            (Set::Defaults, 0, Some(codes::ERROR_NOMATCH)),
            (Set::Match(1000), 0, Some(codes::ERROR_MATCHLIMIT)),
            (Set::Match(1000), 2, Some(3)),
            (Set::Match(1000), 1, Some(codes::ERROR_MATCHLIMIT)),
            (Set::Match(10_000_000), 1, Some(codes::ERROR_NOMATCH)),
            (Set::Match(10_000_000), 0, Some(codes::ERROR_NOMATCH)),
            (Set::Match(1000), 3, Some(0)),
            (Set::Depth(1), 0, None),
            (Set::Match(1000), 0, Some(codes::ERROR_MATCHLIMIT)),
            (Set::Defaults, 0, Some(codes::ERROR_NOMATCH)),
            (Set::Heap(0), 3, Some(codes::ERROR_HEAPLIMIT)),
            (Set::Heap(0), 0, None),
            (Set::Defaults, 3, Some(0)),
            (Set::Heap(1), 3, None),
            (Set::Offset(0), 2, Some(codes::ERROR_NOMATCH)),
            (Set::Defaults, 2, Some(3)),
            (Set::Offset(1), 2, Some(3)),
            (Set::Match(0), 2, Some(codes::ERROR_MATCHLIMIT)),
            (Set::Defaults, 1, Some(codes::ERROR_NOMATCH)),
        ];
        let mut answered = 0;
        // SAFETY: live objects until freed below.
        unsafe {
            let codes_: Vec<*mut Code> = patterns
                .iter()
                .map(|&(p, o, _, _)| {
                    let c = compile_with(p, o);
                    assert_eq!(pcre2_jit_compile_8(c, JIT_COMPLETE), 0);
                    c
                })
                .collect();
            for f in [pcre2_jit_match_8 as MatchFn, pcre2_match_8 as MatchFn] {
                let kept_md = pcre2_match_data_create_8(8, ptr::null_mut());
                let kept_mc = pcre2_match_context_create_8(ptr::null_mut());
                // Applies `set` to `mc`, a context with the default limits
                // when `set` is the first since it was made.
                let apply = |mc: *mut MatchContext, set: Set| match set {
                    Set::Defaults => {
                        pcre2_set_match_limit_8(mc, cg_pcre2::defaults::MATCH_LIMIT);
                        pcre2_set_depth_limit_8(mc, cg_pcre2::defaults::DEPTH_LIMIT);
                        pcre2_set_heap_limit_8(mc, cg_pcre2::defaults::HEAP_LIMIT);
                        pcre2_set_offset_limit_8(mc, usize::MAX);
                    }
                    Set::Match(n) => {
                        pcre2_set_match_limit_8(mc, n);
                    }
                    Set::Depth(n) => {
                        pcre2_set_depth_limit_8(mc, n);
                    }
                    Set::Heap(n) => {
                        pcre2_set_heap_limit_8(mc, n);
                    }
                    Set::Offset(n) => {
                        pcre2_set_offset_limit_8(mc, n);
                    }
                };
                let call = |md: *mut MatchData, mc: *mut MatchContext, k: usize| {
                    let (_, _, s, _) = patterns[k];
                    let rc = f(codes_[k], s.as_ptr(), s.len(), 0, 0, md, mc);
                    let n = usize::try_from(rc).unwrap_or(0).min(8);
                    let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * n);
                    (rc, ov.to_vec())
                };
                for (round, &(set, k, wanted)) in steps.iter().enumerate() {
                    if miri && k < 2 {
                        continue;
                    }
                    // The kept context is reset to the defaults before each
                    // setting, so that a step's limits are its own alone.
                    apply(kept_mc, Set::Defaults);
                    apply(kept_mc, set);
                    let got = call(kept_md, kept_mc, k);
                    let fresh_md = pcre2_match_data_create_8(8, ptr::null_mut());
                    let fresh_mc = pcre2_match_context_create_8(ptr::null_mut());
                    apply(fresh_mc, set);
                    let fresh = call(fresh_md, fresh_mc, k);
                    // The defaults again with no context at all.
                    let null =
                        matches!(set, Set::Defaults).then(|| call(fresh_md, ptr::null_mut(), k));
                    pcre2_match_context_free_8(fresh_mc);
                    pcre2_match_data_free_8(fresh_md);
                    let name =
                        String::from_utf8_lossy(&patterns[k].0[..patterns[k].0.len().min(20)])
                            .into_owned();
                    assert_eq!(
                        got, fresh,
                        "step {round}: {set:?} on {name}: kept objects against fresh ones"
                    );
                    if let Some(n) = null {
                        assert_eq!(
                            got, n,
                            "step {round}: {set:?} on {name}: against the NULL context"
                        );
                        assert_eq!(
                            got.0, patterns[k].3,
                            "step {round}: {name} under the default limits"
                        );
                    }
                    if let Some(w) = wanted {
                        assert_eq!(
                            got.0, w,
                            "step {round}: {set:?} on {name}: rc: got = {}, wanted = {w}",
                            got.0
                        );
                        answered += 1;
                    }
                }
                pcre2_match_context_free_8(kept_mc);
                pcre2_match_data_free_8(kept_md);
            }
            for c in codes_ {
                pcre2_code_free_8(c);
            }
        }
        let least = if miri { 10 } else { 20 };
        assert!(
            answered > least,
            "steps checked: got = {answered}, wanted > {least}"
        );
    }

    /// A UTF program whose code has the bail class runs its attempts
    /// natively, as a program outside UTF mode does: when its native search
    /// bails (here on a tight match limit over a long subject), each start
    /// the VM takes runs the code again (`vm::bt::native_attempt`), with no
    /// check of the rest of the subject, the code bailing at the first unit
    /// at or above 0x80 it reads. Both answer as with no JIT.
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    #[test]
    fn a_utf_program_s_attempts_run_natively() {
        use crate::exec::bt_tests::opts;
        use cg_pcre2::options::{NO_JIT, UTF};
        // No unit the pattern requires, and a start at every unit.
        let mut subject = vec![b'a'; 20_000];
        subject.extend_from_slice(b"a1");
        for options in [0, UTF] {
            let code =
                Code::raw_for_tests(Regex::new_tiered_up(b"(a)\\d", &opts(options, true)).unwrap());
            // SAFETY: live code and match context until the frees below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                // The second match call after the compile makes the code.
                for _ in 0..2 {
                    let _ = run(pcre2_match_8, code, b"a1", 0, 0);
                }
                if maps_linear() {
                    assert_eq!(
                        crate::code::resolve(code.cast_const())
                            .unwrap()
                            .regex()
                            .bt_native(),
                        Some(true),
                        "options {options:#x}: native code: got = none, wanted = some"
                    );
                }
                let mc = pcre2_match_context_create_8(ptr::null_mut());
                pcre2_set_match_limit_8(mc, 1000);
                let want = run_in(pcre2_match_8, code, &subject, 0, NO_JIT, mc);
                let runs0 = Regex::bt_runs();
                let got = run_in(pcre2_match_8, code, &subject, 0, 0, mc);
                let runs = Regex::bt_runs() - runs0;
                pcre2_match_context_free_8(mc);
                pcre2_code_free_8(code);
                assert_eq!(
                    got, want,
                    "options {options:#x}: got = JIT, wanted = no JIT"
                );
                if maps_linear() {
                    assert!(
                        runs > 1000,
                        "options {options:#x}: native runs: got = {runs}, wanted > 1000"
                    );
                }
            }
        }
    }

    /// A UTF program's native attempts answer (status 0 or 1, not the bail
    /// class's 3) over a subject that holds a unit at or above 0x80 they do
    /// not read, and bail where one decides the answer: the tight match
    /// limit stops the native search, not the bail class, so the driver's
    /// attempts run natively (`vm::bt::native_attempt`). Rows put the
    /// non-ASCII character after the match, at it (`[^a]` takes it), and
    /// before the start (a start just after a multi-unit character). Every
    /// answer is the one with no JIT, through `pcre2_match` and
    /// `pcre2_jit_match`.
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    #[test]
    fn a_utf_program_s_attempts_answer_over_a_mixed_subject() {
        use crate::exec::bt_tests::opts;
        use cg_pcre2::options::{NO_JIT, UTF};
        const N: usize = 20_000;
        let a = vec![b'a'; N];
        let after = [&a[..], b"a1", "\u{e9}".as_bytes()].concat();
        let at = [&a[..], "a\u{e9}".as_bytes()].concat();
        let before = ["\u{e9}".as_bytes(), &a[..], b"a1"].concat();
        let rows: [(&[u8], usize); 5] = [
            (&after, 0),
            (&after, after.len()),
            (&at, 0),
            (&before, 0),
            (&before, 2),
        ];
        let code = Code::raw_for_tests(Regex::new_tiered_up(b"(a)[^a]", &opts(UTF, true)).unwrap());
        // SAFETY: live code and match context until the frees below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            // The second match call after the compile makes the code.
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, b"a1", 0, 0);
            }
            let mapped = maps_linear();
            if mapped {
                assert_eq!(
                    crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native(),
                    Some(true),
                    "native code: got = none, wanted = some"
                );
            }
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            pcre2_set_match_limit_8(mc, 1000);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let (r0, s0, b0) = (
                    Regex::bt_runs(),
                    Regex::bt_search_runs(),
                    Regex::bt_bail3s(),
                );
                for (i, &(s, start)) in rows.iter().enumerate() {
                    let want = run_in(pcre2_match_8, code, s, start, NO_JIT, mc);
                    assert_eq!(
                        run_in(f, code, s, start, 0, mc),
                        want,
                        "{name}: row {i} at {start}: got = JIT, wanted = no JIT"
                    );
                }
                // `bt_runs` counts the searches' runs too, and `bt_bail3s`
                // the searches' bails, so this is at most the attempts that
                // did not bail on a unit at or above 0x80.
                let attempts = (Regex::bt_runs() - r0) - (Regex::bt_search_runs() - s0);
                let bails = Regex::bt_bail3s() - b0;
                let answered = attempts.saturating_sub(bails);
                if mapped {
                    // Rows 0, 2, 3 and 4 each run about N attempts, none
                    // reading the non-ASCII character but row 2's at the
                    // match, which bails there for the VM to take.
                    let least = u32::try_from(3 * N).unwrap();
                    assert!(
                        answered > least,
                        "{name}: answered native attempts: got = {answered}, wanted > {least}"
                    );
                    assert!(bails >= 1, "{name}: status 3 bails: got = 0, wanted >= 1");
                }
            }
            pcre2_match_context_free_8(mc);
            pcre2_code_free_8(code);
        }
    }

    /// The lean entry's UTF profile (`vm::bt::note_lean_utf`): once the
    /// code is made the entry takes `pcre2_jit_match` calls, and after 64
    /// UTF calls that the native search did not answer (the first start
    /// the code's skip finds reads a unit above 0x80, where the code
    /// bails) it takes none. The calls answer as with no JIT throughout.
    /// `pcre2_jit_match` adds `PCRE2_NO_UTF_CHECK` (#1253), so the entry
    /// takes its UTF calls without the caller's, on a valid subject and on
    /// an invalid one; a refused call would not count. `Regex::match_bt_lean`
    /// still refuses a UTF call without the option, for its Rust callers.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn lean_entry_turns_off_after_utf_calls_it_did_not_answer() {
        use cg_pcre2::options::{MatchOptions, UTF};
        use cg_pcre2::{MatchState, MatchStatus};
        let jc = compile_with(br"(foo)\Kbar", UTF);
        let nc = compile_with(br"(foo)\Kbar", UTF);
        // Each has a unit above 0x80 after the first `foo`, where the code bails.
        let subjects: [&[u8]; 2] = ["foo\u{e9}t\u{e9} foobar".as_bytes(), b"foo\xff foobar"];
        // SAFETY: live code objects until the frees below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_jit_match_8, jc, b"foobar", 0, 0);
            }
            let rj = crate::code::resolve(jc.cast_const()).unwrap();
            let re = rj.regex();
            assert_eq!(
                re.bt_native(),
                Some(true),
                "native code: got = none, wanted = some"
            );
            assert!(
                re.bt_lean_ready(),
                "lean entry before the profile: got = off, wanted = on"
            );
            // The Rust entry: a UTF call only under `PCRE2_NO_UTF_CHECK`
            // (`driver::run_lean`), here on an ASCII subject it answers.
            let mut state = MatchState::new();
            let mut ov = [0usize; 4];
            let lean = |re: &cg_pcre2::Regex, o: u32, st: &mut MatchState, ov: &mut [usize]| {
                re.match_bt_lean(b"x foobar", 0, &MatchOptions::with_options(o), st, ov)
            };
            assert!(
                lean(re, 0, &mut state, &mut ov).is_none(),
                "match_bt_lean, checked: got = answered, wanted = refused"
            );
            assert!(
                matches!(
                    lean(re, NO_UTF_CHECK, &mut state, &mut ov),
                    Some(Ok(o)) if matches!(o.status, MatchStatus::Matched)
                ),
                "match_bt_lean, unchecked: got = not a match, wanted = a match"
            );
            // That call counts as taken. The calls below bail (a unit above
            // 0x80), so more than half of the profile's 64 do: it turns the
            // entry off.
            for i in 0..64 {
                let s = subjects[i % 2];
                let want = run(pcre2_match_8, nc, s, 0, NO_UTF_CHECK);
                let got = run(pcre2_jit_match_8, jc, s, 0, 0);
                assert_eq!(
                    got, want,
                    "call {i} on {s:?}: got = pcre2_jit_match, wanted = no JIT"
                );
            }
            assert!(
                !re.bt_lean_ready(),
                "lean entry after the bails: got = on, wanted = off"
            );
            for s in subjects {
                let want = run(pcre2_match_8, nc, s, 0, NO_UTF_CHECK);
                let got = run(pcre2_jit_match_8, jc, s, 0, 0);
                assert_eq!(
                    got, want,
                    "after the profile on {s:?}: got = pcre2_jit_match, wanted = no JIT"
                );
            }
            pcre2_code_free_8(jc);
            pcre2_code_free_8(nc);
        }
    }

    /// CVE-2026-89156's reproducer (testinput17's last pattern, which the
    /// conformance check skips): JIT-compiled for complete matches only, a
    /// soft partial `pcre2_match` falls back to the interpreter, which must
    /// still check UTF. From offset 2 of `\xff\0\0` it checks what `\b`
    /// can look back at, and answers as upstream: a partial match.
    #[test]
    fn cve_2026_89156_partial_fallback_checks_utf() {
        use cg_pcre2::options::{UCP, UTF};
        let code = compile_with(b"\\b", UTF | UCP);
        // SAFETY: a live code object until freed below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            let (rc, _) = run(pcre2_match_8, code, b"\xff\0\0", 2, PARTIAL_SOFT);
            assert_eq!(rc, codes::ERROR_PARTIAL);
            // From offset 0 the 0xff is checked, as upstream.
            let (rc, _) = run(pcre2_match_8, code, b"\xff\0\0", 0, PARTIAL_SOFT);
            assert_eq!(rc, codes::ERROR_UTF8_ERR21);
            pcre2_code_free_8(code);
        }
    }

    /// `pcre2_jit_match` checks no UTF, as upstream's JIT (#1253): each
    /// call answers as `pcre2_match` with `PCRE2_NO_UTF_CHECK`, on invalid
    /// UTF and inside a character too. After `PCRE2_JIT_INVALID_UTF` the
    /// pattern has `PCRE2_MATCH_INVALID_UTF` (#1286), so it matches in the
    /// valid fragments, as that pattern does through `pcre2_match`.
    #[test]
    fn jit_match_checks_no_utf() {
        use cg_pcre2::options::UTF;
        let subjects: [&[u8]; 4] = [
            b"ab=cd \xff x=y",
            b"caf\xc3\xa9 k=v",
            b"\x80a=b",
            b"a=b\xc3",
        ];
        for p in [&b"(\\w+)=(\\S+)"[..], b"a", b"\\b\\w+\\b"] {
            let jc = compile_with(p, UTF);
            let nc = compile_with(p, UTF);
            let ic = compile_with(p, UTF);
            let vc = compile_with(p, UTF | MATCH_INVALID_UTF);
            // SAFETY: live code objects until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
                assert_eq!(pcre2_jit_compile_8(ic, JIT_COMPLETE | JIT_INVALID_UTF), 0);
                for s in subjects {
                    for at in 0..=s.len() {
                        let want = run(pcre2_match_8, nc, s, at, NO_UTF_CHECK);
                        let got = run(pcre2_jit_match_8, jc, s, at, 0);
                        assert_eq!(got, want, "{p:?} on {s:?} at {at}: got = pcre2_jit_match");
                        let want = run(pcre2_match_8, vc, s, at, 0);
                        let got = run(pcre2_jit_match_8, ic, s, at, 0);
                        assert_eq!(
                            got, want,
                            "{p:?} on {s:?} at {at}: got = after JIT_INVALID_UTF"
                        );
                    }
                }
                // Invalid UTF is not an error either way.
                assert!(run(pcre2_jit_match_8, jc, subjects[0], 0, 0).0 >= codes::ERROR_NOMATCH);
                assert!(run(pcre2_jit_match_8, ic, subjects[2], 0, 0).0 >= codes::ERROR_NOMATCH);
                pcre2_code_free_8(jc);
                pcre2_code_free_8(nc);
                pcre2_code_free_8(ic);
                pcre2_code_free_8(vc);
            }
        }
    }

    /// A VM program with memo points makes backtracking code as any other
    /// the code covers (`vm::bt::make`, `vm::bt::bt_covered`; BT-memo,
    /// #1725): its attempts take the code while memoization warms up,
    /// within `vm::bt::memo_cap`, which keeps memoization's bound (design
    /// 4.3). Each pattern answers as with no JIT, at a match and at a
    /// catastrophic no match.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn memoizing_programs_make_backtracking_code() {
        use crate::exec::bt_tests::opts;
        use cg_pcre2::options::NO_JIT;
        for p in [&br"(a+)+b"[..], br"(\w+\s?)+$"] {
            let name = String::from_utf8_lossy(p);
            let jc = Code::raw_for_tests(Regex::new_tiered_up(p, &opts(0, true)).unwrap());
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
                // The second match call after the compile would make it.
                for _ in 0..3 {
                    let _ = run(pcre2_match_8, jc, b"aab", 0, 0);
                }
                let rj = crate::code::resolve(jc.cast_const()).unwrap();
                assert_eq!(
                    rj.regex().bt_native(),
                    Some(true),
                    "{name}: native code: got = refused, wanted = made"
                );
                for s in [
                    &b"aaaaaaaaaaaaaaaaaaaaaaaac"[..],
                    b"aab",
                    b"ab ab!",
                    b"ab ab",
                ] {
                    let want = run(pcre2_match_8, jc, s, 0, NO_JIT);
                    let got = run(pcre2_jit_match_8, jc, s, 0, 0);
                    assert_eq!(got, want, "{name} on {s:?}: got = JIT, wanted = no JIT");
                }
                pcre2_code_free_8(jc);
            }
        }
    }

    /// A find-all loop over one long UTF buffer (PHP's `preg_match_all`
    /// with `/u`: `PCRE2_NO_UTF_CHECK` after the first call) reads the
    /// buffer a bounded number of times to check it for the native search:
    /// a call checks at most `vm::bt::ASCII_MOST` units, so only the calls
    /// near the end check anything, where a check to the end of the
    /// subject at every call reads it once per match. The loop answers as
    /// with no JIT, and its last calls still run natively.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn a_utf_find_all_loop_checks_a_bounded_part_of_the_subject() {
        use crate::exec::bt_tests::opts;
        use cg_pcre2::options::{NO_JIT, UTF};
        // A doubled letter every 21 units, and none other.
        let subject = "abcdefghijklmnopqrzz ".repeat(12_500);
        let s = subject.as_bytes();
        let code = Code::raw_for_tests(Regex::new_tiered_up(br"(\w)\1", &opts(UTF, true)).unwrap());
        // Every match's start and end, from the start and then from each
        // match's end.
        let find_all = |f: MatchFn, extra: u32| {
            let mut found = Vec::new();
            let mut at = 0;
            while at <= s.len() {
                let opt = if at == 0 { extra } else { extra | NO_UTF_CHECK };
                let (rc, ov) = run(f, code, s, at, opt);
                if rc <= 0 {
                    assert_eq!(rc, codes::ERROR_NOMATCH, "at {at}: an error");
                    break;
                }
                found.push((ov[0], ov[1]));
                at = ov[1].max(at + 1);
            }
            found
        };
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            // The second match call after the compile makes the code.
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, b"aa", 0, 0);
            }
            assert_eq!(
                crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native(),
                Some(true),
                "native code: got = none, wanted = some"
            );
            let want = find_all(pcre2_match_8, NO_JIT);
            let (scanned0, runs0) = (Regex::bt_scanned(), Regex::bt_runs());
            let got = find_all(pcre2_jit_match_8, 0);
            let scanned = Regex::bt_scanned() - scanned0;
            let runs = Regex::bt_runs() - runs0;
            pcre2_code_free_8(code);
            eprintln!(
                "{} units, {} matches: {scanned} units checked, {runs} native runs",
                s.len(),
                got.len()
            );
            assert_eq!(want.len(), 12_500, "matches with no JIT");
            assert_eq!(got, want, "matches: got = JIT, wanted = no JIT");
            let most = 4 * s.len() as u64;
            assert!(
                scanned <= most,
                "units checked: got = {scanned}, wanted <= {most}"
            );
            assert!(runs > 0, "native runs: got = 0, wanted > 0");
        }
    }

    /// A search under an offset limit runs only the starts the limit
    /// permits, as the VM's bumpalong does: `(ab)` with no start
    /// optimizations from 0 under an offset limit of 1 makes one short
    /// attempt natively, at the `a`, where the one-call search (BT-F) would
    /// run its first-unit skip over every unit of the subject's long tail
    /// before it compares a start with its last one. The attempt at the
    /// first `c`, a unit the skip rejects, is the VM's: the code's entry
    /// would scan the tail from there to its end (`vm::bt::skip_rejects`).
    /// With no offset limit the call takes the search.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn an_offset_limited_search_runs_only_its_starts() {
        use crate::context::pcre2_set_offset_limit_8;
        use crate::exec::bt_tests::opts;
        use cg_pcre2::options::{NO_JIT, NO_START_OPTIMIZE, USE_OFFSET_LIMIT};
        let mut subject = b"ac".to_vec();
        subject.extend(std::iter::repeat_n(b'c', 1 << 20));
        let code = Code::raw_for_tests(
            Regex::new_tiered_up(b"(ab)", &opts(NO_START_OPTIMIZE | USE_OFFSET_LIMIT, true))
                .unwrap(),
        );
        // SAFETY: live code and match context until the frees below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, b"ab", 0, 0);
            }
            assert_eq!(
                crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native(),
                Some(true),
                "native code: got = none, wanted = some"
            );
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            for (limit, searches_wanted) in [(1, 0), (usize::MAX, 1)] {
                pcre2_set_offset_limit_8(mc, limit);
                let want = run_in(pcre2_match_8, code, &subject, 0, NO_JIT, mc);
                let (runs0, searches0) = (Regex::bt_runs(), Regex::bt_search_runs());
                let got = run_in(pcre2_match_8, code, &subject, 0, 0, mc);
                let runs = Regex::bt_runs() - runs0;
                let searches = Regex::bt_search_runs() - searches0;
                assert_eq!(got, want, "limit {limit}: got = JIT, wanted = no JIT");
                assert_eq!(
                    searches, searches_wanted,
                    "limit {limit}: native searches: got = {searches}, wanted = {searches_wanted}"
                );
                if limit == 1 {
                    assert_eq!(
                        runs, 1,
                        "limit 1: native attempts: got = {runs}, wanted = 1"
                    );
                }
            }
            pcre2_match_context_free_8(mc);
            pcre2_code_free_8(code);
        }
    }

    /// A single-start call runs no code at a unit the code's skip rejects:
    /// `(ab)` with no start optimizations, anchored at every start of a
    /// subject with a long tail of `c`s, answers as without the JIT, and
    /// runs the code only at the `a`s. Run there, the code's entry would
    /// scan the tail to its end (`vm::bt::skip_rejects`), once a start:
    /// quadratic in the tail where the VM's attempt fails at its first
    /// unit test.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn a_single_start_at_a_rejected_unit_runs_no_code() {
        use crate::exec::bt_tests::opts;
        use cg_pcre2::options::{ANCHORED, NO_JIT, NO_START_OPTIMIZE};
        let mut subject = b"ab".to_vec();
        subject.extend(std::iter::repeat_n(b'c', 1 << 12));
        subject.extend_from_slice(b"ab");
        let code = Code::raw_for_tests(
            Regex::new_tiered_up(b"(ab)", &opts(NO_START_OPTIMIZE, true)).unwrap(),
        );
        // SAFETY: live code until the free below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, b"ab", 0, 0);
            }
            assert_eq!(
                crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native(),
                Some(true),
                "native code: got = none, wanted = some"
            );
            let (mut runs, mut matches) = (0, 0);
            for at in 0..subject.len() {
                let want = run(pcre2_match_8, code, &subject, at, ANCHORED | NO_JIT);
                let runs0 = Regex::bt_runs();
                let got = run(pcre2_match_8, code, &subject, at, ANCHORED);
                let ran = Regex::bt_runs() - runs0;
                assert_eq!(got, want, "at {at}: got = JIT, wanted = no JIT");
                assert_eq!(
                    ran,
                    u32::from(subject[at] == b'a'),
                    "at {at} ({:?}): native runs",
                    char::from(subject[at])
                );
                runs += ran;
                matches += u32::from(got.0 > 0);
            }
            pcre2_code_free_8(code);
            assert_eq!(
                (runs, matches),
                (2, 2),
                "native runs and matches: got = ({runs}, {matches}), wanted = (2, 2)"
            );
        }
    }

    /// A native match's inspection bounds are ABI-015's: the attempt's
    /// start and the match's end, where the VM's reach back to the unit
    /// `\b` reads before the start.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn a_native_match_s_bounds_are_its_start_and_end() {
        use crate::exec::bt_tests::opts;
        use crate::matching::{cg_pcre2_get_leftchar_8, cg_pcre2_get_rightchar_8};
        use cg_pcre2::options::NO_JIT;
        let code =
            Code::raw_for_tests(Regex::new_tiered_up(br"\b(foo)\1", &opts(0, true)).unwrap());
        let subject = b" foofoo";
        // SAFETY: live code and match data until the frees below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                let _ = run(pcre2_match_8, code, b"foofoo", 0, 0);
            }
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            let mut bounds = Vec::new();
            for opt in [NO_JIT, 0] {
                let (runs0, searches0) = (Regex::bt_runs(), Regex::bt_search_runs());
                let rc = pcre2_match_8(
                    code,
                    subject.as_ptr(),
                    subject.len(),
                    1,
                    opt,
                    md,
                    ptr::null_mut(),
                );
                assert_eq!(rc, 2, "options {opt:#x}: return code");
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2);
                assert_eq!(ov, [1, 7], "options {opt:#x}: match");
                let native = Regex::bt_runs() - runs0;
                assert_eq!(native, u32::from(opt == 0), "options {opt:#x}: native runs");
                assert_eq!(
                    Regex::bt_search_runs() - searches0,
                    u32::from(opt == 0),
                    "options {opt:#x}: native searches"
                );
                bounds.push((cg_pcre2_get_leftchar_8(md), cg_pcre2_get_rightchar_8(md)));
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
            assert_eq!(
                bounds,
                [(0, 7), (1, 7)],
                "bounds: got = (no JIT, JIT), wanted = (VM's, start and end)"
            );
        }
    }

    /// The backtracking JIT's lean entry (BT-E) through `pcre2_jit_match`:
    /// for the bench patterns over their lines, and over the lines with
    /// non-ASCII letters under UTF, at every start, with and without
    /// NOTBOL, NOTEOL and (UTF) NO_UTF_CHECK, under the default and tight
    /// limits, under offset limits, and over a UTF subject longer than the
    /// native search checks, each call returns what the pattern never JIT
    /// compiled returns: return code and ovector. The entry answers some of
    /// the calls, ASCII and UTF; no call with an offset limit or a UTF rest
    /// past `vm::bt::ASCII_MOST` runs a native search (this thread's
    /// `Regex::bt_search_runs`).
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn bt_lean_answers_as_no_jit() {
        use crate::context::{
            pcre2_set_depth_limit_8, pcre2_set_heap_limit_8, pcre2_set_offset_limit_8,
        };
        use crate::exec::bt_tests::{BENCH_LINES, bench_lines};
        use cg_pcre2::options::{NOTBOL, NOTEOL, USE_OFFSET_LIMIT, UTF};
        let settings: [(u32, u32, u32); 4] = [
            (
                cg_pcre2::defaults::MATCH_LIMIT,
                cg_pcre2::defaults::DEPTH_LIMIT,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                3,
                cg_pcre2::defaults::DEPTH_LIMIT,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                cg_pcre2::defaults::MATCH_LIMIT,
                2,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                cg_pcre2::defaults::MATCH_LIMIT,
                cg_pcre2::defaults::DEPTH_LIMIT,
                0,
            ),
        ];
        let leans0 = Regex::bt_leans();
        let (mut calls, mut matched, mut errors) = (0usize, 0usize, 0usize);
        for (case, p) in BENCH_LINES {
            for utf in [false, true] {
                let mut lines: Vec<Vec<u8>> = bench_lines(case).into_iter().take(40).collect();
                if utf {
                    let more: Vec<Vec<u8>> = lines
                        .iter()
                        .take(10)
                        .map(|l| {
                            let mut v = l.clone();
                            v.extend_from_slice(" \u{e9}t\u{e9} \u{4e2d}".as_bytes());
                            v
                        })
                        .collect();
                    lines.extend(more);
                }
                let o = if utf { UTF } else { 0 };
                let jc = compile_with(p.as_bytes(), o);
                let nc = compile_with(p.as_bytes(), o);
                // SAFETY: live code objects and match contexts until freed
                // below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
                    for s in &lines {
                        let _ = run(pcre2_jit_match_8, jc, s, 0, 0);
                    }
                    let mc = pcre2_match_context_create_8(ptr::null_mut());
                    for &(ml, dl, hl) in &settings {
                        pcre2_set_match_limit_8(mc, ml);
                        pcre2_set_depth_limit_8(mc, dl);
                        pcre2_set_heap_limit_8(mc, hl);
                        for s in &lines {
                            for at in 0..=s.len() {
                                let mut extras = vec![0, NOTBOL, NOTEOL, NOTBOL | NOTEOL];
                                if utf {
                                    extras.push(NO_UTF_CHECK);
                                    extras.push(NO_UTF_CHECK | NOTBOL);
                                }
                                for extra in extras {
                                    // `pcre2_jit_match` checks no UTF (#1253).
                                    let unchecked = if utf { NO_UTF_CHECK } else { 0 };
                                    let want =
                                        run_in(pcre2_match_8, nc, s, at, extra | unchecked, mc);
                                    let got = run_in(pcre2_jit_match_8, jc, s, at, extra, mc);
                                    assert_eq!(
                                        got,
                                        want,
                                        "{case} utf {utf} on {:?} at {at}, options {extra:#x}, limits {ml} {dl} {hl}: got = pcre2_jit_match, wanted = no JIT",
                                        String::from_utf8_lossy(s)
                                    );
                                    calls += 1;
                                    matched += usize::from(want.0 > 0);
                                    errors += usize::from(want.0 < codes::ERROR_NOMATCH);
                                }
                            }
                        }
                    }
                    pcre2_match_context_free_8(mc);
                    pcre2_code_free_8(jc);
                    pcre2_code_free_8(nc);
                }
            }
        }
        let leans = Regex::bt_leans();
        let (leans, lean_utf) = (leans.0 - leans0.0, leans.1 - leans0.1);
        // An offset limit: the search loop stops short of the end, so the
        // one native search over every start is not the call's, and the
        // entry takes none of these calls.
        let (mut limited, mut limited_hits) = (0usize, 0usize);
        for (case, p) in BENCH_LINES {
            let lines: Vec<Vec<u8>> = bench_lines(case).into_iter().take(20).collect();
            let jc = compile_with(p.as_bytes(), USE_OFFSET_LIMIT);
            let nc = compile_with(p.as_bytes(), USE_OFFSET_LIMIT);
            // SAFETY: live code objects and match contexts until freed
            // below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
                for s in &lines {
                    let _ = run(pcre2_jit_match_8, jc, s, 0, 0);
                }
                let mc = pcre2_match_context_create_8(ptr::null_mut());
                for s in &lines {
                    for limit in [0, 1, s.len() / 2, s.len(), s.len() + 1] {
                        pcre2_set_offset_limit_8(mc, limit);
                        for at in 0..=s.len() {
                            let before = Regex::bt_search_runs();
                            let want = run_in(pcre2_match_8, nc, s, at, 0, mc);
                            let got = run_in(pcre2_jit_match_8, jc, s, at, 0, mc);
                            assert_eq!(
                                got,
                                want,
                                "{case} on {:?} at {at}, offset limit {limit}: got = pcre2_jit_match, wanted = no JIT",
                                String::from_utf8_lossy(s)
                            );
                            // A limit at or past the end leaves the search
                            // loop going to the end: the driver's one search.
                            if limit < s.len() {
                                assert_eq!(
                                    Regex::bt_search_runs(),
                                    before,
                                    "{case} at {at}, offset limit {limit}: native searches: got = some, wanted = none"
                                );
                            }
                            limited += 1;
                            limited_hits += usize::from(want.0 > 0);
                        }
                    }
                }
                pcre2_match_context_free_8(mc);
                pcre2_code_free_8(jc);
                pcre2_code_free_8(nc);
            }
        }
        // A long UTF subject: the lean entry checks at most
        // `vm::bt::ASCII_MOST` units of the rest, so a call from a start
        // with a longer rest is the matcher's, whose native search (the
        // program's map has the bail class, #835) runs over any rest, and
        // one near the end the entry's; both answer as with no JIT, ASCII
        // rests and a rest with non-ASCII letters alike.
        let (mut long_calls, mut long_far, mut long_near) = (0usize, 0usize, 0usize);
        let mut long: Vec<u8> = Vec::new();
        for l in bench_lines("kbar").iter().take(300) {
            long.extend_from_slice(l);
            long.push(b' ');
        }
        let mut long_utf = long.clone();
        long_utf.extend_from_slice(" \u{e9}t\u{e9} foobar \u{4e2d}".as_bytes());
        for s in [&long, &long_utf] {
            // Fresh code for each subject, and the calls near the end first:
            // the entry's UTF profile (`vm::bt::note_lean_utf`) then keeps
            // it on, and the calls far from the end reach the bound itself.
            let jc = compile_with(br"(foo)\Kbar", UTF);
            let nc = compile_with(br"(foo)\Kbar", UTF);
            // SAFETY: live code objects until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    let _ = run(pcre2_jit_match_8, jc, b"foobar", 0, 0);
                }
                assert!(
                    s.len() > 9000,
                    "subject: got = {} units, wanted > 9000",
                    s.len()
                );
                for at in (s.len() - 200..=s.len()).chain((0..s.len() - 200).step_by(37)) {
                    let before = Regex::bt_search_runs();
                    let want = run(pcre2_match_8, nc, s, at, NO_UTF_CHECK);
                    let got = run(pcre2_jit_match_8, jc, s, at, NO_UTF_CHECK);
                    assert_eq!(
                        got, want,
                        "long UTF subject at {at}: got = pcre2_jit_match, wanted = no JIT"
                    );
                    let took = Regex::bt_search_runs() != before;
                    if s.len() - at > 0x1100 {
                        assert!(
                            took,
                            "long UTF subject at {at}: native searches: got = none, wanted = some"
                        );
                        long_far += 1;
                    } else {
                        long_near += usize::from(took);
                    }
                    long_calls += 1;
                }
                pcre2_code_free_8(jc);
                pcre2_code_free_8(nc);
            }
        }
        eprintln!(
            "{calls} calls, {matched} matches, {errors} errors; lean entry answered {leans}, UTF {lean_utf}; \
             offset limits: {limited} calls, {limited_hits} matches; long UTF: {long_calls} calls, {long_far} far, {long_near} near ones searched natively"
        );
        assert!(
            limited > 10_000 && limited_hits > 1000 && long_far > 100 && long_near > 50,
            "offset-limited calls {limited}, matches {limited_hits}, long UTF far {long_far}, near answered {long_near}"
        );
        assert!(
            matched > 1000 && errors > 1000 && leans > 10_000 && lean_utf > 1000,
            "calls {calls}, matches {matched}, errors {errors}, lean {leans}, lean UTF {lean_utf}"
        );
    }

    /// A pattern compiled for the VM only, with `options` and `newline`
    /// (0 for the default), JIT-compiled for every mode and warmed so that
    /// its backtracking code is made; panics when the code is not made.
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    fn bt_warm(pattern: &[u8], options: u32, newline: u32) -> *mut Code {
        let mut o = crate::exec::bt_tests::opts(options, true);
        if newline != 0 {
            o.newline = newline;
        }
        let code = Code::raw_for_tests(Regex::new_tiered_up(pattern, &o).unwrap());
        // SAFETY: a live code object.
        unsafe {
            assert_eq!(
                pcre2_jit_compile_8(code, JIT_COMPLETE | JIT_PARTIAL_SOFT | JIT_PARTIAL_HARD),
                0
            );
            // The second call that reaches the VM makes the code: subjects
            // the gate lets through for each pattern here.
            for _ in 0..2 {
                for s in [&b"foobar"[..], b"aab", b"ab x", b"x a", b"xyz"] {
                    let _ = run(pcre2_match_8, code, s, 0, 0);
                }
            }
            assert_eq!(
                crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native(),
                Some(true),
                "{}: native code: got = none, wanted = some",
                String::from_utf8_lossy(pattern)
            );
        }
        code
    }

    /// Every option and compile option the backtracking JIT's lean entry
    /// (BT-E, `driver::run_lean`) refuses, on a pattern whose code is made:
    /// `pcre2_jit_match` answers as the pattern never JIT compiled. Each
    /// call is one the entry would answer wrongly if it took it (the
    /// one native search over every start ignores the option), so each
    /// refusal is what keeps the answer right. `pcre2_jit_match` drops
    /// the match-time `PCRE2_ANCHORED` and `PCRE2_ENDANCHORED`, as
    /// upstream's does (`JIT_MATCH_OPTIONS`), so those reach the entry only
    /// as compile options. It adds `PCRE2_NO_UTF_CHECK` (#1253), so the
    /// entry's refusal of a UTF call without it is not reached from here:
    /// `lean_entry_turns_off_after_utf_calls_it_did_not_answer` has the
    /// entry take such calls, and `Regex::match_bt_lean` the refusal.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn bt_lean_refusals_answer_as_no_jit() {
        use crate::context::pcre2_set_offset_limit_8;
        use cg_pcre2::options::{
            ANCHORED, DISABLE_RECURSELOOP_CHECK, ENDANCHORED, FIRSTLINE, MATCH_INVALID_UTF,
            NEWLINE_CRLF, NOTEMPTY, PARTIAL_HARD, PARTIAL_SOFT, USE_OFFSET_LIMIT,
        };
        // What, pattern, compile options, newline, subject, start, match options.
        type Case = (
            &'static str,
            &'static [u8],
            u32,
            u32,
            &'static [u8],
            usize,
            u32,
        );
        let cases: [Case; 10] = [
            // Taken, not refused: the bit only turns off the VM's recursion
            // loop check.
            (
                "DISABLE_RECURSELOOP_CHECK",
                br"(foo)\Kbar",
                0,
                0,
                b"x foobar",
                0,
                DISABLE_RECURSELOOP_CHECK,
            ),
            ("NOTEMPTY", br"(a*)\1", 0, 0, b"xyz", 0, NOTEMPTY),
            (
                "NOTEMPTY_ATSTART",
                br"(a*)\1",
                0,
                0,
                b"xyz",
                0,
                NOTEMPTY_ATSTART,
            ),
            (
                "PARTIAL_SOFT",
                br"(foo)\Kbar",
                0,
                0,
                b"xx foob",
                0,
                PARTIAL_SOFT,
            ),
            (
                "PARTIAL_HARD",
                br"(foo)\Kbar",
                0,
                0,
                b"xx foob",
                0,
                PARTIAL_HARD,
            ),
            (
                "compile ANCHORED",
                br"(fo+)\Kbar",
                ANCHORED,
                0,
                b"fo foobar",
                0,
                0,
            ),
            (
                "compile ENDANCHORED",
                br"(a+)b",
                ENDANCHORED,
                0,
                b"ab x",
                0,
                0,
            ),
            (
                "FIRSTLINE",
                br"(foo)\Kbar",
                FIRSTLINE,
                0,
                b"x\nfoobar",
                0,
                0,
            ),
            ("CRLF advance", br"\s(a)", 0, NEWLINE_CRLF, b"\r\na", 0, 0),
            (
                "MATCH_INVALID_UTF",
                br"\B(o+)",
                MATCH_INVALID_UTF,
                0,
                b"\xffoo",
                1,
                NO_UTF_CHECK,
            ),
        ];
        for (what, p, o, nl, s, at, extra) in cases {
            let jc = bt_warm(p, o, nl);
            let mut no = crate::exec::bt_tests::opts(o, true);
            if nl != 0 {
                no.newline = nl;
            }
            let nc = Code::raw_for_tests(Regex::new_tiered_up(p, &no).unwrap());
            // SAFETY: live code objects until freed below.
            unsafe {
                let want = run(pcre2_match_8, nc, s, at, extra | NO_UTF_CHECK);
                let got = run(pcre2_jit_match_8, jc, s, at, extra);
                assert_eq!(
                    got,
                    want,
                    "{what}: {} on {:?} at {at}: got = pcre2_jit_match, wanted = no JIT",
                    String::from_utf8_lossy(p),
                    String::from_utf8_lossy(s)
                );
                pcre2_code_free_8(jc);
                pcre2_code_free_8(nc);
            }
        }
        // An offset limit: the loop stops short of the end, while the one
        // native search over every start would find the match past it.
        let jc = bt_warm(br"(foo)\Kbar", USE_OFFSET_LIMIT, 0);
        let nc = Code::raw_for_tests(
            Regex::new_tiered_up(
                br"(foo)\Kbar",
                &crate::exec::bt_tests::opts(USE_OFFSET_LIMIT, true),
            )
            .unwrap(),
        );
        // SAFETY: live code objects and match context until freed below.
        unsafe {
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            for limit in [0, 1, 2] {
                assert_eq!(pcre2_set_offset_limit_8(mc, limit), 0);
                let want = run_in(pcre2_match_8, nc, b"xx foobar", 0, 0, mc);
                let got = run_in(pcre2_jit_match_8, jc, b"xx foobar", 0, 0, mc);
                assert_eq!(
                    got, want,
                    "offset limit {limit}: got = pcre2_jit_match, wanted = no JIT"
                );
                assert_eq!(want.0, codes::ERROR_NOMATCH, "offset limit {limit}: no JIT");
            }
            pcre2_match_context_free_8(mc);
            pcre2_code_free_8(jc);
            pcre2_code_free_8(nc);
        }
        // Calls the matcher refuses before its gate (`Regex::match_in`), on
        // a subject shorter than any match: each answers with the matcher's
        // error, not the gate's no match. The entry refuses them before its
        // gate (`driver::lean_options`). The gate rules out no partial call
        // today, so only the offset limit fails without that refusal.
        // SAFETY: live code objects and match context until freed below.
        unsafe {
            let jc = bt_warm(br"(foo)\Kbar", 0, 0);
            let nc = Code::raw_for_tests(
                Regex::new_tiered_up(br"(foo)\Kbar", &crate::exec::bt_tests::opts(0, true))
                    .unwrap(),
            );
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            assert_eq!(pcre2_set_offset_limit_8(mc, 0), 0);
            let want = run_in(pcre2_match_8, nc, b"xy", 0, 0, mc);
            let got = run_in(pcre2_jit_match_8, jc, b"xy", 0, 0, mc);
            assert_eq!(
                got, want,
                "offset limit without USE_OFFSET_LIMIT: got = pcre2_jit_match, wanted = no JIT"
            );
            assert_eq!(
                want.0,
                codes::ERROR_BADOFFSETLIMIT,
                "offset limit without USE_OFFSET_LIMIT: no JIT"
            );
            pcre2_match_context_free_8(mc);
            pcre2_code_free_8(jc);
            pcre2_code_free_8(nc);
            for partial in [PARTIAL_SOFT, PARTIAL_HARD] {
                let jc = bt_warm(br"(a+)b", ENDANCHORED, 0);
                let nc = Code::raw_for_tests(
                    Regex::new_tiered_up(
                        br"(a+)b",
                        &crate::exec::bt_tests::opts(ENDANCHORED, true),
                    )
                    .unwrap(),
                );
                let want = run(pcre2_match_8, nc, b"x", 0, partial);
                let got = run(pcre2_jit_match_8, jc, b"x", 0, partial);
                assert_eq!(
                    got, want,
                    "partial {partial:#x} on compile ENDANCHORED: got = pcre2_jit_match, wanted = no JIT"
                );
                pcre2_code_free_8(jc);
                pcre2_code_free_8(nc);
            }
        }
    }

    /// The lean entry (BT-E) is ready only for a program it takes (#1903):
    /// once the code is made, `pcre2_jit_match` of a program
    /// `driver::LeanWords::new` refuses for itself (a lookaround, atomic
    /// group, script run or recursion, `vm::bt::has_look`; a compile-time
    /// `PCRE2_ANCHORED`, `PCRE2_FIRSTLINE`, `PCRE2_ENDANCHORED` or
    /// `PCRE2_MATCH_INVALID_UTF`) never enters the entry (this thread's
    /// `Regex::bt_lean_entries`), and a program it takes does. Every call
    /// answers as the pattern never JIT compiled.
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    #[test]
    fn bt_lean_ready_only_for_programs_it_takes() {
        use crate::exec::bt_tests::opts;
        use cg_pcre2::options::{ANCHORED, ENDANCHORED, FIRSTLINE, MATCH_INVALID_UTF};
        if !maps_linear() {
            return;
        }
        // Pattern, compile options, subject, whether the entry takes it.
        let cases: [(&[u8], u32, &[u8], bool); 11] = [
            (br"(?>\d+)", 0, b"ab 123", false),
            (br"(*sr:\d)", 0, b"ab 1", false),
            (br"\w+(?=;)", 0, b"ab cd;", false),
            (br"(a(?1)?b)", 0, b"xaabb", false),
            (br"(fo+)\Kbar", ANCHORED, b"foobar", false),
            (br"(foo)\Kbar", FIRSTLINE, b"x foobar", false),
            (br"(a+)b", ENDANCHORED, b"x aab", false),
            (br"\B(o+)", MATCH_INVALID_UTF, b"xoo", false),
            (br"(foo)\Kbar", 0, b"x foobar", true),
            (br"(\w)\1", 0, b"ab cdd", true),
            (br"(\d+)", 0, b"ab 123", true),
        ];
        for (p, o, s, takes) in cases {
            let what = String::from_utf8_lossy(p);
            let jc = Code::raw_for_tests(Regex::new_tiered_up(p, &opts(o, true)).unwrap());
            let nc = Code::raw_for_tests(Regex::new_tiered_up(p, &opts(o, true)).unwrap());
            // SAFETY: live code objects until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
                // The second call that reaches the VM makes the code.
                for _ in 0..2 {
                    let _ = run(pcre2_match_8, jc, s, 0, 0);
                }
                let rj = crate::code::resolve(jc.cast_const()).unwrap();
                let re = rj.regex();
                assert_eq!(
                    re.bt_native(),
                    Some(true),
                    "{what}: native code: got = none, wanted = some"
                );
                assert_eq!(
                    re.bt_lean_ready(),
                    takes,
                    "{what}: lean entry ready: got = {}, wanted = {takes}",
                    re.bt_lean_ready()
                );
                let entries0 = Regex::bt_lean_entries();
                for at in 0..=s.len() {
                    let want = run(pcre2_match_8, nc, s, at, NO_UTF_CHECK);
                    let got = run(pcre2_jit_match_8, jc, s, at, 0);
                    assert_eq!(
                        got, want,
                        "{what} at {at}: got = pcre2_jit_match, wanted = no JIT"
                    );
                }
                let entries = Regex::bt_lean_entries() - entries0;
                if takes {
                    assert!(entries > 0, "{what}: lean entries: got = 0, wanted > 0");
                } else {
                    assert_eq!(
                        entries, 0,
                        "{what}: lean entries: got = {entries}, wanted = 0"
                    );
                }
                pcre2_code_free_8(jc);
                pcre2_code_free_8(nc);
            }
        }
    }

    /// #1658: the lean entry (BT-E) makes the VM's match state on a new
    /// match data's first call, as the matcher does. When that allocation
    /// fails, the entry answers `PCRE2_ERROR_NOMEMORY` and does not abort.
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    #[test]
    fn bt_lean_failed_state_allocation_is_nomemory() {
        use crate::exec::bt_tests::opts;
        if !maps_linear() {
            return;
        }
        let s: &[u8] = b"ab 123";
        let jc = Code::raw_for_tests(Regex::new_tiered_up(br"(\d+)", &opts(0, true)).unwrap());
        // SAFETY: a live code object until freed below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
            // The second call that reaches the VM makes the code.
            for _ in 0..2 {
                let _ = run(pcre2_match_8, jc, s, 0, 0);
            }
            let rj = crate::code::resolve(jc.cast_const()).unwrap();
            let re = rj.regex();
            assert!(re.bt_lean_ready(), "lean entry ready: got = false");
            let mo = cg_pcre2::MatchOptions::default();
            let mut ov = [0usize; 4];
            let mut st = cg_pcre2::MatchState::new();
            let r = crate::alloc_count::failing(|| re.match_bt_lean(s, 0, &mo, &mut st, &mut ov));
            assert_eq!(
                r.map(|r| r.map(|m| m.status).map_err(|e| e.code)),
                Some(Err(cg_pcre2::codes::ERROR_NOMEMORY))
            );
            pcre2_code_free_8(jc);
        }
    }

    /// Counts a callout in the `u32` `data` points to, and goes on.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    unsafe extern "C-unwind" fn count_callout(_block: *mut c_void, data: *mut c_void) -> c_int {
        // SAFETY: the test passes a live `u32`.
        unsafe { *data.cast::<u32>() += 1 };
        0
    }

    /// The lean entry's report (BT-E, `driver::run_lean`, which builds it
    /// itself) is the matcher's: on patterns with `\K` (`startchar` before
    /// the match) and `\b` (the VM reads the unit before the attempt), each
    /// `pcre2_jit_match` call returns what `pcre2_match` returns on the
    /// same JIT-compiled code, through the driver and its native search:
    /// return code, ovector, `startchar`, and the inspected bounds (ABI-015:
    /// a native match's are its attempt's start and its end). `startchar`
    /// is also the code's with no JIT. The groups the entry writes from the
    /// block (`driver::fill_ovector_block`) include unset ones, before a set
    /// group and at the end, and an ovector too short for every group.
    /// Lookarounds get no native code (`vm::bt::bt_covered`), so the entry
    /// never answers them.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn bt_lean_reports_as_the_matcher() {
        use crate::matching::{
            cg_pcre2_get_leftchar_8, cg_pcre2_get_rightchar_8, pcre2_get_startchar_8,
        };
        use cg_pcre2::options::NO_JIT;
        type Report = (c_int, Vec<usize>, usize, usize, usize);
        // SAFETY (for callers): live code and a valid subject.
        unsafe fn report(
            f: MatchFn,
            code: *mut Code,
            s: &[u8],
            at: usize,
            options: u32,
            n: u32,
        ) -> Report {
            // SAFETY: the caller's code and subject, a fresh match data block
            // of `n` pairs.
            unsafe {
                let md = pcre2_match_data_create_8(n, ptr::null_mut());
                let rc = f(code, s.as_ptr(), s.len(), at, options, md, ptr::null_mut());
                // 0: a match whose groups do not all fit, every pair written.
                let pairs = if rc == 0 {
                    n as usize
                } else {
                    usize::try_from(rc).unwrap_or(0)
                };
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs);
                let r = (
                    rc,
                    ov.to_vec(),
                    pcre2_get_startchar_8(md),
                    cg_pcre2_get_leftchar_8(md),
                    cg_pcre2_get_rightchar_8(md),
                );
                pcre2_match_data_free_8(md);
                r
            }
        }
        // Pattern, subjects, ovector pairs. The last three leave a group
        // unset (a block word `u64::MAX`): before a set one, at the end (so
        // the return code counts only the groups up to the last set one),
        // and with an ovector too short for every group (return code 0).
        type Case = (&'static [u8], &'static [&'static [u8]], u32);
        let cases: [Case; 6] = [
            (
                br"(foo)\Kbar",
                &[b"x foobar", b"foobar foo", b"fofoobar"],
                4,
            ),
            (
                br"\b(\w+) \1\b",
                &[b"x ab ab y", b"abc abcd ab ab", b"q q"],
                4,
            ),
            (br"(a+)\Kb\1", &[b"xaaba", b"aabaa ab", b"bab"], 4),
            (br"(a)|(b)", &[b"xb a", b"bb", b"ccb"], 4),
            (br"(a)(b)?", &[b"xa ab", b"aa", b"cca"], 4),
            (br"(a)(b)", &[b"xab ab", b"aab", b"cab"], 1),
        ];
        let (mut differ, mut unset, mut short) = (0usize, 0usize, 0usize);
        for (p, subjects, n) in cases {
            let name = String::from_utf8_lossy(p);
            let code = Code::raw_for_tests(
                Regex::new_tiered_up(p, &crate::exec::bt_tests::opts(0, true)).unwrap(),
            );
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    for s in subjects {
                        let _ = run(pcre2_match_8, code, s, 0, 0);
                    }
                }
                assert_eq!(
                    crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native(),
                    Some(true),
                    "{name}: native code: got = none, wanted = some"
                );
                let mut answered = 0usize;
                for s in subjects {
                    for at in 0..=s.len() {
                        // This thread's count: whether the lean entry answered
                        // this call, not only the matcher behind it.
                        let before = Regex::bt_leans().0;
                        let lean = report(pcre2_jit_match_8, code, s, at, 0, n);
                        let took = Regex::bt_leans().0 - before;
                        assert!(
                            took <= 1,
                            "lean answers of one call: got = {took}, wanted = at most 1"
                        );
                        answered += took as usize;
                        let matcher = report(pcre2_match_8, code, s, at, 0, n);
                        let no_jit = report(pcre2_match_8, code, s, at, NO_JIT, n);
                        let what = format!("/{name}/ on {:?} at {at}", String::from_utf8_lossy(s));
                        assert_eq!(
                            lean, matcher,
                            "{what}: got = pcre2_jit_match, wanted = pcre2_match"
                        );
                        assert_eq!(
                            (lean.0, &lean.1, lean.2),
                            (no_jit.0, &no_jit.1, no_jit.2),
                            "{what}: (rc, ovector, startchar): got = pcre2_jit_match, wanted = no JIT"
                        );
                        if took == 1 && lean.0 > 0 && lean.2 != lean.1[0] {
                            differ += 1;
                        }
                        if took == 1 && lean.0 > 0 && lean.1.contains(&cg_pcre2::options::UNSET) {
                            unset += 1;
                        }
                        if took == 1 && lean.0 == 0 {
                            short += 1;
                        }
                    }
                }
                assert!(
                    answered > 3,
                    "{name}: calls the lean entry answered: got = {answered}, wanted = over 3"
                );
                pcre2_code_free_8(code);
            }
        }
        assert!(
            differ > 5,
            "lean matches whose startchar is before the match: got = {differ}, wanted = over 5"
        );
        assert!(
            unset > 3 && short > 3,
            "lean matches with an unset group {unset}, with a short ovector {short}: wanted = over 3 each"
        );
    }

    /// The lean entry (BT-E) on a match data the VM used last: one match
    /// data and one match context with a callout handler, through which
    /// calls alternate between a pattern the entry answers
    /// (`pcre2_jit_match`) and patterns the VM runs under `PCRE2_NO_JIT`
    /// (marks, which have native code too since BT-mark part 3, callouts,
    /// recursion, and the lean pattern itself), each call
    /// answering as on a fresh match data with no JIT: return code,
    /// ovector, mark and callouts. The entry reads none of the VM state a
    /// call leaves behind (`vm::bt::native_search`'s precondition is the
    /// slots' length).
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn bt_lean_answers_on_a_match_data_the_vm_used() {
        use crate::context::pcre2_set_callout_8;
        use crate::matching::pcre2_get_mark_8;
        use cg_pcre2::options::NO_JIT;
        let lean = bt_warm(br"(foo)\Kbar", 0, 0);
        let vm_only: [&[u8]; 3] = [
            br"(*MARK:A)(a)(*SKIP)(*MARK:B)x|(a)(*MARK:C)b",
            br"(?C1)(a)(?C2)b|(?C3)foo",
            br"(a(?1)?b)(c)?",
        ];
        let vms: Vec<*mut Code> = vm_only
            .iter()
            .map(|p| {
                let c = compile_with(p, 0);
                // SAFETY: a live code object.
                unsafe { assert_eq!(pcre2_jit_compile_8(c, JIT_COMPLETE), 0) };
                c
            })
            .collect();
        let subjects: [&[u8]; 4] = [
            b"aab foobar ax",
            b"xx aabb foo bar foobar",
            b"ab",
            b"foobar",
        ];
        let leans0 = Regex::bt_leans().0;
        let (mut calls, mut matches) = (0usize, 0usize);
        // SAFETY: live code objects, match data and contexts until freed
        // below; `count` outlives every call that may call back.
        unsafe {
            let md = pcre2_match_data_create_8(8, ptr::null_mut());
            // The callouts' count, written through the callout's pointer and
            // read through the same pointer.
            let count: *mut u32 = Box::into_raw(Box::new(0u32));
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            assert_eq!(
                pcre2_set_callout_8(
                    mc,
                    Some(crate::context::CalloutPtr(count_callout)),
                    count.cast()
                ),
                0
            );
            // What a call answers on the shared match data, and the
            // callouts it made.
            let shared = move |code: *mut Code, f: MatchFn, s: &[u8], at: usize, opt: u32| {
                count.write(0);
                let rc = f(code, s.as_ptr(), s.len(), at, opt, md, mc);
                let pairs = usize::try_from(rc).unwrap_or(0);
                let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs)
                    .to_vec();
                let mark = pcre2_get_mark_8(md);
                let mark = (!mark.is_null()).then(|| *mark);
                (rc, ov, mark, count.read())
            };
            for round in 0..3 {
                for s in subjects {
                    for at in 0..=s.len() {
                        // The lean pattern after each VM pattern, then
                        // after itself under NO_JIT (the VM on its own
                        // program).
                        let mut steps: Vec<(*mut Code, MatchFn, u32)> = Vec::new();
                        for &v in &vms {
                            steps.push((v, pcre2_match_8 as MatchFn, NO_JIT));
                            steps.push((lean, pcre2_jit_match_8 as MatchFn, 0));
                        }
                        steps.push((lean, pcre2_match_8 as MatchFn, NO_JIT));
                        steps.push((lean, pcre2_jit_match_8 as MatchFn, 0));
                        for (code, f, opt) in steps {
                            let got = shared(code, f, s, at, opt);
                            // The same call on a fresh match data, never
                            // through the JIT.
                            let fresh = pcre2_match_data_create_8(8, ptr::null_mut());
                            count.write(0);
                            let rc =
                                pcre2_match_8(code, s.as_ptr(), s.len(), at, NO_JIT, fresh, mc);
                            let pairs = usize::try_from(rc).unwrap_or(0);
                            let ov = core::slice::from_raw_parts(
                                pcre2_get_ovector_pointer_8(fresh),
                                2 * pairs,
                            )
                            .to_vec();
                            let mark = pcre2_get_mark_8(fresh);
                            let mark = (!mark.is_null()).then(|| *mark);
                            let want = (rc, ov, mark, count.read());
                            pcre2_match_data_free_8(fresh);
                            assert_eq!(
                                got,
                                want,
                                "round {round} on {:?} at {at}, options {opt:#x}: got = shared match data, wanted = fresh, no JIT",
                                String::from_utf8_lossy(s)
                            );
                            calls += 1;
                            matches += usize::from(got.0 > 0);
                        }
                    }
                }
            }
            pcre2_match_context_free_8(mc);
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(lean);
            drop(Box::from_raw(count));
            for v in vms {
                pcre2_code_free_8(v);
            }
        }
        let leans = Regex::bt_leans().0 - leans0;
        eprintln!("{calls} calls, {matches} matches, {leans} answered by the lean entry");
        assert!(
            calls > 500 && matches > 100 && leans > 50,
            "calls {calls}, matches {matches}, lean entry answered {leans}"
        );
    }

    /// The lean entry keeps its block filled between calls for one code
    /// (`vm::bt::LeanBuf`): two patterns whose blocks have the same length
    /// but different data words (their repeats' counts), each with a
    /// next start's skip and each without, called in turn on one match
    /// data, answer every call as `pcre2_match` without the JIT on a
    /// fresh match data. A block kept for the other code would give the
    /// other pattern's counts.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn bt_lean_keeps_a_block_for_its_own_code() {
        use cg_pcre2::options::NO_JIT;
        let pairs: [[&[u8]; 2]; 2] = [
            [br"(a{2,3})\Kb", br"(a{4,5})\Kb"],
            [br"(.a{2,3})\Kb", br"(.a{4,5})\Kb"],
        ];
        let subjects: [&[u8]; 5] = [b"aab", b"aaab", b"aaaab", b"xaaaaab", b"aaaaaaab"];
        let leans0 = Regex::bt_leans().0;
        let (mut calls, mut matches) = (0usize, 0usize);
        for pair in pairs {
            let codes = pair.map(|p| bt_warm(p, 0, 0));
            // SAFETY: live code objects and match data until freed below.
            unsafe {
                let md = pcre2_match_data_create_8(4, ptr::null_mut());
                for round in 0..2 {
                    for s in subjects {
                        for at in 0..=s.len() {
                            for (i, &code) in codes.iter().enumerate() {
                                let rc = pcre2_jit_match_8(
                                    code,
                                    s.as_ptr(),
                                    s.len(),
                                    at,
                                    0,
                                    md,
                                    ptr::null_mut(),
                                );
                                let n = usize::try_from(rc).unwrap_or(0);
                                let got = (
                                    rc,
                                    core::slice::from_raw_parts(
                                        pcre2_get_ovector_pointer_8(md),
                                        2 * n,
                                    )
                                    .to_vec(),
                                );
                                let want = run(pcre2_match_8, code, s, at, NO_JIT);
                                assert_eq!(
                                    got,
                                    want,
                                    "round {round}, {:?} on {:?} at {at}: got = shared match data, wanted = fresh, no JIT",
                                    String::from_utf8_lossy(pair[i]),
                                    String::from_utf8_lossy(s)
                                );
                                calls += 1;
                                matches += usize::from(rc > 0);
                            }
                        }
                    }
                }
                pcre2_match_data_free_8(md);
                for code in codes {
                    pcre2_code_free_8(code);
                }
            }
        }
        let leans = Regex::bt_leans().0 - leans0;
        eprintln!("{calls} calls, {matches} matches, {leans} answered by the lean entry");
        assert!(
            calls > 200 && matches > 50 && leans > 50,
            "calls {calls}, matches {matches}, lean entry answered {leans}"
        );
    }

    /// The driver's native block is kept filled between attempts and
    /// calls for one code too (`vm::bt::attempt_in`'s and `search_run`'s
    /// `LeanBuf`, #1907): pairs of patterns whose blocks have the same
    /// length but different data words (their repeats' counts), taking
    /// native attempts (an atomic group, so no native search) or the
    /// native search, each with and without a next start's skip, called
    /// through `pcre2_match` on one match data, first in turn and then
    /// each in a row over every start of every subject, answer every call
    /// as `pcre2_match` without the JIT on a fresh match data, and every
    /// group runs native attempts, the last one native searches too. A
    /// block kept for the other code would give the other pattern's
    /// counts; one kept for its own code with a call's word left over, the
    /// last call's answer.
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    #[test]
    fn bt_attempts_keep_a_block_for_their_own_code() {
        use cg_pcre2::options::NO_JIT;
        if !maps_linear() {
            return;
        }
        let groups: [&[&[u8]]; 3] = [
            &[br"(?>a{2,3})b", br"(?>a{4,5})b"],
            &[br"(?>.a{2,3})b", br"(?>.a{4,5})b"],
            &[
                br"(a{2,3})\Kb",
                br"(?>a{4,5})b",
                br"(.a{2,3})\Kb",
                br"(a{4,5})\Kb",
            ],
        ];
        let subjects: [&[u8]; 6] = [
            b"aab",
            b"aaab",
            b"aaaab",
            b"xaaaaab",
            b"aaaaaaab",
            b"ab aaab aaaaab",
        ];
        let (mut calls, mut matches) = (0usize, 0usize);
        for (g, pats) in groups.into_iter().enumerate() {
            let codes: Vec<_> = pats.iter().map(|p| bt_warm(p, 0, 0)).collect();
            // The calls in order: the codes in turn at each start (a block
            // kept for the other code), then each code at every start of
            // every subject in a row (a block kept for its own code).
            let mut order: Vec<(&str, usize, &[u8], usize)> = Vec::new();
            for s in subjects {
                for at in 0..=s.len() {
                    for i in 0..codes.len() {
                        order.push(("in turn", i, s, at));
                    }
                }
            }
            for i in 0..codes.len() {
                for s in subjects {
                    for at in 0..=s.len() {
                        order.push(("in a row", i, s, at));
                    }
                }
            }
            let (r0, s0) = (Regex::bt_runs(), Regex::bt_search_runs());
            // SAFETY: live code objects and match data until freed below.
            unsafe {
                let md = pcre2_match_data_create_8(4, ptr::null_mut());
                for (how, i, s, at) in order {
                    let code = codes[i];
                    let rc = pcre2_match_8(code, s.as_ptr(), s.len(), at, 0, md, ptr::null_mut());
                    let n = usize::try_from(rc).unwrap_or(0);
                    let got = (
                        rc,
                        core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * n)
                            .to_vec(),
                    );
                    let want = run(pcre2_match_8, code, s, at, NO_JIT);
                    assert_eq!(
                        got,
                        want,
                        "{how}, {:?} on {:?} at {at}: got = shared match data, wanted = fresh, no JIT",
                        String::from_utf8_lossy(pats[i]),
                        String::from_utf8_lossy(s)
                    );
                    calls += 1;
                    matches += usize::from(rc > 0);
                }
                pcre2_match_data_free_8(md);
                for code in codes {
                    pcre2_code_free_8(code);
                }
            }
            // `bt_runs` counts the searches' runs too.
            let searches = Regex::bt_search_runs() - s0;
            let attempts = (Regex::bt_runs() - r0) - searches;
            eprintln!("group {g}: {attempts} native attempts, {searches} native searches");
            assert!(
                attempts > 0,
                "group {g}: native attempts: got = {attempts}, wanted > 0"
            );
            if g == 2 {
                assert!(
                    searches > 0,
                    "group {g}: native searches: got = {searches}, wanted > 0"
                );
            }
        }
        eprintln!("{calls} calls, {matches} matches");
        assert!(
            calls > 400 && matches > 100,
            "calls {calls}, matches {matches}"
        );
    }

    /// The next start's vector skip over two ranges of units
    /// (`btsim::vscan2_insns`): for patterns whose first item takes two
    /// ranges, each with a start at either end of each range, and only
    /// there, past more than 16 units the skip steps over (so the scan
    /// loads them 16 at a time), and at every start of the subject,
    /// `pcre2_jit_match` answers as `pcre2_match` without the JIT. A range
    /// one unit short at either end would skip a start.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn bt_two_range_skips_answer_as_no_jit() {
        use cg_pcre2::options::NO_JIT;
        let cases: [(&[u8], &[u8], &[u8]); 3] = [
            (br"([0-9a-f]++)(\w)", b"0 9 a f", b"ghij-KLMN_ xyz QRS."),
            (
                br"([A-Za-z]++)(\w)",
                b"A1 Z2 a3 z4",
                b"0123 4567-89_ (01) [23].",
            ),
            (
                br"([d-gx-z]++)(\w)",
                b"d1 g1 x1 z1",
                b"abc hiw ABC 0123 _-.,;",
            ),
        ];
        let leans0 = Regex::bt_leans().0;
        let (mut calls, mut matches) = (0usize, 0usize);
        for (pattern, starts, filler) in cases {
            let code = bt_warm(pattern, 0, 0);
            // Each start (a word of `starts`) past filler of 17 to 40 units.
            for (i, word) in starts.split(|&b| b == b' ').enumerate() {
                for pad in [17usize, 31, 32, 33, 40] {
                    let mut s: Vec<u8> = filler.iter().copied().cycle().take(pad + i).collect();
                    s.extend_from_slice(word);
                    s.extend(filler.iter().copied().cycle().take(pad));
                    for at in 0..=s.len() {
                        let got = run(pcre2_jit_match_8, code, &s, at, 0);
                        let want = run(pcre2_match_8, code, &s, at, NO_JIT);
                        assert_eq!(
                            got,
                            want,
                            "{:?} on {:?} at {at}: got = pcre2_jit_match, wanted = pcre2_match without the JIT",
                            String::from_utf8_lossy(pattern),
                            String::from_utf8_lossy(&s)
                        );
                        calls += 1;
                        matches += usize::from(got.0 > 0);
                    }
                }
            }
            // SAFETY: a live code object.
            unsafe { pcre2_code_free_8(code) };
        }
        let leans = Regex::bt_leans().0 - leans0;
        eprintln!("{calls} calls, {matches} matches, {leans} answered by the lean entry");
        assert!(
            calls > 1000 && matches > 300 && leans > 1000,
            "calls {calls}, matches {matches}, lean entry answered {leans}"
        );
    }

    /// The lean entry's look for a first code unit before a native search
    /// with a skip (`driver::run_lean`, on a rest of at least 64 units): for
    /// patterns with a first unit, caseful and caseless, over subjects of
    /// 40 to 140 units with that unit nowhere, at the start, around the
    /// 64th unit and at the end, at every start, `pcre2_jit_match` answers
    /// as `pcre2_match` without the JIT. A search started one unit past
    /// the unit found would miss a match there.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn bt_first_unit_scan_answers_as_no_jit() {
        use cg_pcre2::options::NO_JIT;
        let cases: [(&[u8], &[u8]); 3] = [
            (br"(foo)\Kbar", b"foobar"),
            (br"(?i)(foo)\Kbar", b"FoObar"),
            (br"(a\Kb)", b"ab"),
        ];
        let filler: &[u8] = b"xyz-uvw_qrst ";
        let leans0 = Regex::bt_leans().0;
        let (mut calls, mut matches) = (0usize, 0usize);
        for (pattern, word) in cases {
            let code = bt_warm(pattern, 0, 0);
            for len in [40usize, 63, 64, 65, 100, 140] {
                let mut subjects: Vec<Vec<u8>> =
                    vec![filler.iter().copied().cycle().take(len).collect()];
                for at in [0usize, 30, 61, 62, 63, 64, len - word.len()] {
                    if at + word.len() <= len {
                        let mut s = subjects[0].clone();
                        s[at..at + word.len()].copy_from_slice(word);
                        subjects.push(s);
                    }
                }
                for s in &subjects {
                    for at in 0..=s.len() {
                        let got = run(pcre2_jit_match_8, code, s, at, 0);
                        let want = run(pcre2_match_8, code, s, at, NO_JIT);
                        assert_eq!(
                            got,
                            want,
                            "{:?} on {:?} at {at}: got = pcre2_jit_match, wanted = pcre2_match without the JIT",
                            String::from_utf8_lossy(pattern),
                            String::from_utf8_lossy(s)
                        );
                        calls += 1;
                        matches += usize::from(got.0 > 0);
                    }
                }
            }
            // SAFETY: a live code object.
            unsafe { pcre2_code_free_8(code) };
        }
        let leans = Regex::bt_leans().0 - leans0;
        eprintln!("{calls} calls, {matches} matches, {leans} answered by the lean entry");
        assert!(
            calls > 3000 && matches > 1000 && leans > 3000,
            "calls {calls}, matches {matches}, lean entry answered {leans}"
        );
    }

    /// The backtracking JIT through the C API (BT1c, JIT1.md statement
    /// 12): for every corpus pattern whose VM program got native code, at
    /// every start of every subject, `pcre2_match` and `pcre2_jit_match`
    /// after `pcre2_jit_compile`, and `pcre2_match` with `PCRE2_NO_JIT`,
    /// return what `pcre2_match` returns on the same pattern never JIT
    /// compiled, return code and ovector, under the default limits and
    /// under tight match, depth and heap limits (the native attempt bails
    /// on them and the VM runs the attempt, reporting its own limit
    /// errors). On x86-64 (the `x86-jit` feature) the code is the x86-64
    /// bytes, where the processor has BMI1 ([`maps_linear`]).
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    #[test]
    fn bt_calls_answer_as_no_jit() {
        use crate::exec::bt_tests::corpus;
        if !maps_linear() {
            return;
        }
        // (match limit, depth limit, heap limit in KiB)
        let settings: [(u32, u32, u32); 8] = [
            (
                cg_pcre2::defaults::MATCH_LIMIT,
                cg_pcre2::defaults::DEPTH_LIMIT,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                1,
                cg_pcre2::defaults::DEPTH_LIMIT,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                2,
                cg_pcre2::defaults::DEPTH_LIMIT,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                10,
                cg_pcre2::defaults::DEPTH_LIMIT,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                cg_pcre2::defaults::MATCH_LIMIT,
                1,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                cg_pcre2::defaults::MATCH_LIMIT,
                2,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                cg_pcre2::defaults::MATCH_LIMIT,
                10,
                cg_pcre2::defaults::HEAP_LIMIT,
            ),
            (
                cg_pcre2::defaults::MATCH_LIMIT,
                cg_pcre2::defaults::DEPTH_LIMIT,
                0,
            ),
        ];
        let mut items = Vec::new();
        corpus(|p, o, subjects, name| {
            items.push((p.to_vec(), o, subjects.to_vec(), name.to_string()));
        });
        // Each pattern runs on one thread with all of its calls in the
        // order they had on one thread (both compiles, every setting,
        // subject and offset); the threads take the patterns one at a time
        // (#1516).
        let next = std::sync::atomic::AtomicUsize::new(0);
        let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
        let searches0 = Regex::bt_searches();
        let tallies: Vec<([usize; 10], (u32, u32))> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..threads)
                .map(|_| s.spawn(|| bt_calls_on_a_thread(&items, &next, &settings)))
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut sum = [0usize; 10];
        let (mut leans, mut lean_utf) = (0u32, 0u32);
        for (t, l) in &tallies {
            for (s, x) in sum.iter_mut().zip(t) {
                *s += x;
            }
            leans += l.0;
            lean_utf += l.1;
        }
        let [
            patterns,
            calls,
            limited,
            utf_patterns,
            unchecked,
            ref_patterns,
            ref_calls,
            ref_limited,
            wb_patterns,
            wb_calls,
        ] = sum;
        eprintln!("{patterns} patterns, {calls} calls, {limited} limit errors");
        eprintln!("UTF: {utf_patterns} patterns, {unchecked} unchecked calls");
        eprintln!(
            "backreferences: {ref_patterns} patterns, {ref_calls} calls, {ref_limited} limit errors"
        );
        eprintln!(
            "anchors and word boundaries: {wb_patterns} patterns, {wb_calls} calls with NOTBOL or NOTEOL"
        );
        assert!(
            wb_patterns >= 20 && wb_calls > 1000,
            "anchor patterns {wb_patterns}, calls with NOTBOL or NOTEOL {wb_calls}"
        );
        assert!(
            ref_patterns >= 20 && ref_calls > 1000 && ref_limited > 50,
            "backreference patterns {ref_patterns}, calls {ref_calls}, limit errors {ref_limited}"
        );
        let searches = Regex::bt_searches() - searches0;
        eprintln!("native searches answered: {searches}");
        assert!(searches > 1000, "native searches answered: {searches}");
        eprintln!("lean entry answered: {leans}, UTF: {lean_utf}");
        assert!(
            leans > 1000 && lean_utf > 100,
            "lean entry answered: {leans}, UTF: {lean_utf}"
        );
        assert!(
            patterns >= 20 && calls > 2000 && limited > 100,
            "patterns {patterns}, calls {calls}, limit errors {limited}"
        );
        assert!(
            utf_patterns >= 20 && unchecked > 2000,
            "UTF patterns {utf_patterns}, unchecked calls {unchecked}"
        );
    }

    /// One thread of [`bt_calls_answer_as_no_jit`]: the corpus patterns it
    /// takes from `next`, each compiled, made and compared as the test did
    /// on one thread. Returns its counts and the lean entry's answers on
    /// this thread (a thread-local count).
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    // The corpus items' tuple type is spelled out once, here.
    #[allow(clippy::type_complexity)]
    fn bt_calls_on_a_thread(
        items: &[(Vec<u8>, u32, Vec<Vec<u8>>, String)],
        next: &std::sync::atomic::AtomicUsize,
        settings: &[(u32, u32, u32); 8],
    ) -> ([usize; 10], (u32, u32)) {
        let settings = *settings;
        use crate::context::{pcre2_set_depth_limit_8, pcre2_set_heap_limit_8};
        use crate::exec::bt_tests::{has_anchor, has_backref, made, opts};
        use cg_pcre2::options::NO_JIT;
        let (mut patterns, mut calls, mut limited) = (0, 0, 0);
        let (mut utf_patterns, mut unchecked) = (0, 0);
        let (mut ref_patterns, mut ref_calls, mut ref_limited) = (0, 0, 0);
        let (mut wb_patterns, mut wb_calls) = (0, 0);
        let leans0 = Regex::bt_leans();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some((p, o, subjects, name)) = items.get(i) else {
                break;
            };
            let o = *o;
            for vm in [false, true] {
                let Ok(re) = Regex::new_tiered_up(p, &opts(o, vm)) else {
                    continue;
                };
                let jc = Code::raw_for_tests(re);
                let nc = Code::raw_for_tests(Regex::new_tiered_up(p, &opts(o, vm)).unwrap());
                // SAFETY: live code objects and match contexts until freed
                // below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
                    let rj = crate::code::resolve(jc.cast_const()).unwrap();
                    // `pcre2_jit_compile` recorded the mapper; the second
                    // call that reaches the VM makes the code.
                    for s in subjects {
                        for _ in 0..2 {
                            let _ = run(pcre2_match_8, jc, s, 0, 0);
                        }
                    }
                    if rj.regex().bt_native() != Some(true) {
                        // Code made here or not, its answers are the VM's;
                        // only patterns with code are counted.
                        let _ = made(rj.regex(), &crate::exec::EXEC, subjects);
                    }
                    if rj.regex().bt_native() == Some(true) {
                        patterns += 1;
                        let utf = o & cg_pcre2::options::UTF != 0;
                        utf_patterns += usize::from(utf);
                        let refs = has_backref(p);
                        ref_patterns += usize::from(refs);
                        let wb = has_anchor(p);
                        wb_patterns += usize::from(wb);
                        let mc = pcre2_match_context_create_8(ptr::null_mut());
                        for &(ml, dl, hl) in &settings {
                            pcre2_set_match_limit_8(mc, ml);
                            pcre2_set_depth_limit_8(mc, dl);
                            pcre2_set_heap_limit_8(mc, hl);
                            for s in subjects {
                                for at in 0..=s.len() {
                                    for extra in [0, cg_pcre2::options::NOTBOL] {
                                        let want = run_in(pcre2_match_8, nc, s, at, extra, mc);
                                        // `pcre2_jit_match` checks no UTF (#1253).
                                        let want_jit = run_in(
                                            pcre2_match_8,
                                            nc,
                                            s,
                                            at,
                                            extra | NO_UTF_CHECK,
                                            mc,
                                        );
                                        let at_ = format!(
                                            "{name} (vm {vm}) on {:?} at {at}, options {extra:#x}, limits {ml} {dl} {hl}",
                                            String::from_utf8_lossy(s)
                                        );
                                        for (what, f, opt, want) in [
                                            ("pcre2_match", pcre2_match_8 as MatchFn, extra, &want),
                                            (
                                                "pcre2_jit_match",
                                                pcre2_jit_match_8 as MatchFn,
                                                extra,
                                                &want_jit,
                                            ),
                                            (
                                                "pcre2_match NO_JIT",
                                                pcre2_match_8 as MatchFn,
                                                extra | NO_JIT,
                                                &want,
                                            ),
                                        ] {
                                            let got = run_in(f, jc, s, at, opt, mc);
                                            assert_eq!(
                                                &got, want,
                                                "{at_}: got = {what}, wanted = no JIT"
                                            );
                                        }
                                        calls += 1;
                                        limited += usize::from(want.0 < codes::ERROR_NOMATCH);
                                        if refs {
                                            ref_calls += 1;
                                            ref_limited +=
                                                usize::from(want.0 < codes::ERROR_NOMATCH);
                                        }
                                    }
                                    if wb {
                                        // The anchors read NOTBOL and NOTEOL from
                                        // the block: each, and both.
                                        use cg_pcre2::options::{NOTBOL, NOTEOL};
                                        for fl in [NOTBOL, NOTEOL, NOTBOL | NOTEOL] {
                                            let want = run_in(pcre2_match_8, nc, s, at, fl, mc);
                                            let want_jit = run_in(
                                                pcre2_match_8,
                                                nc,
                                                s,
                                                at,
                                                fl | NO_UTF_CHECK,
                                                mc,
                                            );
                                            for (what, f, opt, want) in [
                                                (
                                                    "pcre2_match",
                                                    pcre2_match_8 as MatchFn,
                                                    fl,
                                                    &want,
                                                ),
                                                (
                                                    "pcre2_jit_match",
                                                    pcre2_jit_match_8 as MatchFn,
                                                    fl,
                                                    &want_jit,
                                                ),
                                                (
                                                    "pcre2_match NO_JIT",
                                                    pcre2_match_8 as MatchFn,
                                                    fl | NO_JIT,
                                                    &want,
                                                ),
                                            ] {
                                                let got = run_in(f, jc, s, at, opt, mc);
                                                assert_eq!(
                                                    &got,
                                                    want,
                                                    "{name} (vm {vm}) on {:?} at {at}, limits {ml} {dl} {hl}: options {fl:#x}: got = {what}, wanted = no JIT",
                                                    String::from_utf8_lossy(s)
                                                );
                                            }
                                            wb_calls += 1;
                                        }
                                    }
                                    if utf {
                                        // Unchecked: ill-formed units and starts inside
                                        // a character reach the attempt.
                                        let nu = cg_pcre2::options::NO_UTF_CHECK;
                                        let want = run_in(pcre2_match_8, nc, s, at, nu, mc);
                                        let at_ = format!(
                                            "{name} (vm {vm}) on {:?} at {at}, limits {ml} {dl} {hl}",
                                            String::from_utf8_lossy(s)
                                        );
                                        for (what, f) in [
                                            ("pcre2_match NO_UTF_CHECK", pcre2_match_8 as MatchFn),
                                            (
                                                "pcre2_jit_match NO_UTF_CHECK",
                                                pcre2_jit_match_8 as MatchFn,
                                            ),
                                        ] {
                                            let got = run_in(f, jc, s, at, nu, mc);
                                            assert_eq!(
                                                got, want,
                                                "{at_}: got = {what}, wanted = no JIT"
                                            );
                                        }
                                        unchecked += 1;
                                    }
                                }
                            }
                        }
                        pcre2_match_context_free_8(mc);
                    }
                    pcre2_code_free_8(jc);
                    pcre2_code_free_8(nc);
                }
            }
        }
        let leans = Regex::bt_leans();
        (
            [
                patterns,
                calls,
                limited,
                utf_patterns,
                unchecked,
                ref_patterns,
                ref_calls,
                ref_limited,
                wb_patterns,
                wb_calls,
            ],
            (leans.0 - leans0.0, leans.1 - leans0.1),
        )
    }

    #[test]
    fn jit_match_is_pcre2_match() {
        let code = compile(b"(\\d+)-([a-z]+)");
        // SAFETY: live code object until the free below.
        unsafe { assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0) };
        for (subject, start) in [
            (&b"id 42-abc!"[..], 0),
            (b"7-x 8-y", 2),
            (b"no digits", 0),
            (b"", 0),
        ] {
            for options in [0, NO_UTF_CHECK, NOTEMPTY_ATSTART] {
                let jit = run(pcre2_jit_match_8, code, subject, start, options);
                let interp = run(pcre2_match_8, code, subject, start, options);
                assert_eq!(jit, interp, "{subject:?} at {start}");
            }
        }
        assert_eq!(
            run(pcre2_jit_match_8, code, b"id 42-abc!", 0, 0),
            (3, vec![3, 9, 3, 5, 6, 9])
        );
        // Bits upstream's JIT ignores are dropped: ANCHORED does not anchor.
        assert_eq!(run(pcre2_jit_match_8, code, b"x1-a", 0, ANCHORED).0, 3);
        assert_eq!(
            run(pcre2_match_8, code, b"x1-a", 0, ANCHORED).0,
            codes::ERROR_NOMATCH
        );
        assert_eq!(run(pcre2_jit_match_8, code, b"x1-a", 0, 0x8000_0000).0, 3);
        // SAFETY: freed once.
        unsafe { pcre2_code_free_8(code) };
    }

    // PCRE2_DISABLE_RECURSELOOP_CHECK reaches the matcher through
    // pcre2_jit_match as through pcre2_match (testinput2:6626 and 6629):
    // libpcre2's JIT has no loop check, so its jit_match runs these into
    // the match limit, or to the empty branch. The match limit is 1000, not
    // the default 10,000,000, which `(?0)` would run to and which Miri does
    // not finish (ci/miri.sh).
    #[test]
    fn jit_match_keeps_the_recursion_loop_switch() {
        for (pattern, subject, want) in [
            (&b"(?0)"[..], &b"abc"[..], codes::ERROR_MATCHLIMIT),
            (b"(a(?1)z||(?1)++)$", b"abcd", 2),
        ] {
            let code = compile(pattern);
            // SAFETY: live objects until the frees below.
            let mc = unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mc = pcre2_match_context_create_8(ptr::null_mut());
                assert_eq!(pcre2_set_match_limit_8(mc, 1000), 0);
                mc
            };
            let o = DISABLE_RECURSELOOP_CHECK;
            let jit = run_in(pcre2_jit_match_8, code, subject, 0, o, mc).0;
            let interp = run_in(pcre2_match_8, code, subject, 0, o, mc).0;
            assert_eq!(jit, interp, "{pattern:?}: jit_match against match");
            assert_eq!(jit, want, "{pattern:?}");
            // Without the switch both report the loop.
            for f in [pcre2_jit_match_8 as MatchFn, pcre2_match_8] {
                assert_eq!(
                    run_in(f, code, subject, 0, 0, mc).0,
                    codes::ERROR_RECURSELOOP,
                    "{pattern:?}: checked"
                );
            }
            // SAFETY: freed once.
            unsafe {
                pcre2_match_context_free_8(mc);
                pcre2_code_free_8(code);
            }
        }
    }

    // Negative: a mode that was not recorded is JIT_BADOPTION, stored in
    // the match data; bad arguments get pcre2_match's codes.
    #[test]
    fn jit_match_rejects() {
        let code = compile(b"ab");
        // SAFETY: live objects until freed; NULL where tested.
        unsafe {
            let md = pcre2_match_data_create_8(2, ptr::null_mut());
            let s = b"xab".as_ptr();
            let m =
                |code, md, options| pcre2_jit_match_8(code, s, 3, 0, options, md, ptr::null_mut());
            assert_eq!(m(code, md, 0), codes::ERROR_JIT_BADOPTION);
            assert_eq!(
                object::get(md.cast_const()).unwrap().rc,
                codes::ERROR_JIT_BADOPTION
            );
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            assert_eq!(m(code, md, 0), 1);
            assert_eq!(m(code, md, PARTIAL_SOFT), codes::ERROR_JIT_BADOPTION);
            assert_eq!(m(code, md, PARTIAL_HARD), codes::ERROR_JIT_BADOPTION);
            assert_eq!(
                m(code, md, PARTIAL_SOFT | PARTIAL_HARD),
                codes::ERROR_JIT_BADOPTION
            );
            assert_eq!(m(code, ptr::null_mut(), 0), codes::ERROR_NULL);
            assert_eq!(m(ptr::null_mut(), md, 0), codes::ERROR_NULL);
            assert_eq!(
                pcre2_jit_match_8(code, ptr::null(), 3, 0, 0, md, ptr::null_mut()),
                codes::ERROR_NULL
            );
            assert_eq!(
                pcre2_jit_match_8(code, s, 3, 4, 0, md, ptr::null_mut()),
                codes::ERROR_BADOFFSET
            );
            let mut dead = Code::with_magic(
                Regex::new_tiered_up(b"x", &CompileOptions::default()).unwrap(),
                DEAD_MAGIC,
            );
            assert_eq!(m(&raw mut dead, md, 0), codes::ERROR_BADMAGIC);
            // A match context without its magic word.
            let mut foreign = [0u64; 8];
            assert_eq!(
                pcre2_jit_match_8(code, s, 3, 0, 0, md, foreign.as_mut_ptr().cast()),
                codes::ERROR_BADMAGIC
            );
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
    }

    // Negative: a bytewise copy whose tail is corrupt (its magic word
    // intact) gets pcre2_match's BADDATA from pcre2_jit_match, whether or
    // not the header records the mode: the header's mode word is read
    // without the registry, but only a code object that resolves is
    // refused with JIT_BADOPTION.
    #[test]
    fn jit_match_refuses_a_corrupt_copy() {
        let code = compile(b"ab");
        // SAFETY: live objects until freed; the copy is a buffer of the
        // block's size that nothing frees.
        unsafe {
            let size = crate::code::resolve(code).unwrap().size();
            let md = pcre2_match_data_create_8(2, ptr::null_mut());
            let s = b"xab".as_ptr();
            for record in [false, true] {
                if record {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                }
                let mut buf = vec![0u64; size.div_ceil(8)];
                ptr::copy_nonoverlapping(code.cast::<u8>(), buf.as_mut_ptr().cast(), size);
                *buf.as_mut_ptr().cast::<u8>().add(size - 1) ^= 0x80;
                let p = buf.as_mut_ptr().cast::<Code>();
                assert_eq!(
                    pcre2_jit_match_8(p, s, 3, 0, 0, md, ptr::null_mut()),
                    codes::ERROR_BADDATA,
                    "recorded: {record}"
                );
                assert_eq!(
                    pcre2_match_8(p, s, 3, 0, 0, md, ptr::null_mut()),
                    codes::ERROR_BADDATA
                );
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
    }

    #[test]
    fn jit_stacks() {
        // SAFETY: NULL or live contexts and stacks; each freed once.
        unsafe {
            for (start, max) in [(0, 1), (1, 0), (1, usize::MAX), (1, usize::MAX - 8191)] {
                assert!(pcre2_jit_stack_create_8(start, max, ptr::null_mut()).is_null());
            }
            let js = pcre2_jit_stack_create_8(32 * 1024, 512 * 1024, ptr::null_mut());
            assert!(!js.is_null());
            assert!(object::get(js.cast_const()).is_ok());
            // startsize > maxsize is clamped upstream, not refused.
            let js2 = pcre2_jit_stack_create_8(1 << 20, 1, ptr::null_mut());
            assert!(!js2.is_null());

            let mc = pcre2_match_context_create_8(ptr::null_mut());
            pcre2_jit_stack_assign_8(mc, None, js.cast());
            pcre2_jit_stack_assign_8(ptr::null_mut(), None, ptr::null_mut());
            pcre2_match_context_free_8(mc);
            pcre2_jit_free_unused_memory_8(ptr::null_mut());

            pcre2_jit_stack_free_8(js);
            pcre2_jit_stack_free_8(js2);
            pcre2_jit_stack_free_8(ptr::null_mut());

            // The block comes from the general context's allocator.
            let counts = Counts::default();
            let data = counts.data();
            let gc = pcre2_general_context_create_8(
                Some(MallocPtr(counting_malloc)),
                Some(FreePtr(counting_free)),
                data,
            );
            let js = pcre2_jit_stack_create_8(1, 1, gc);
            assert!(!js.is_null());
            pcre2_jit_stack_free_8(js);
            pcre2_general_context_free_8(gc);
            assert_eq!((counts.mallocs.get(), counts.frees.get()), (2, 2));
        }
    }

    // Negative: a foreign general context gives NULL, and freeing a
    // foreign or already-freed stack is ignored.
    #[test]
    fn jit_stack_rejects_foreign_pointers() {
        let mut foreign = [7u64; 8];
        let mut dead = JitStack::<u8> {
            magic: DEAD_MAGIC,
            memctl: Memctl::DEFAULT,
            unit: PhantomData,
        };
        // SAFETY: pointers to stack memory with the wrong magic word.
        unsafe {
            assert!(pcre2_jit_stack_create_8(1, 1, foreign.as_mut_ptr().cast()).is_null());
            pcre2_jit_stack_free_8(foreign.as_mut_ptr().cast());
            pcre2_jit_stack_free_8(&raw mut dead);
        }
        assert_eq!(foreign, [7u64; 8]);
        assert_eq!(dead.magic, DEAD_MAGIC);
    }
    /// For instruction counts of one call through the C API (on Linux,
    /// `perf stat -e instructions:u,cycles:u` of the test binary, on a
    /// 16 vCPU arm64 machine or on the bench box, less a run with
    /// `BENCH_ITERS=0`): `BENCH_ITERS` calls of
    /// `pcre2_jit_match` (`BENCH_FN=match`: `pcre2_match`) with one match
    /// data, as PHP keeps it, on the url pattern (`BENCH_PATTERN=router`:
    /// one route of a router) with `BENCH_SUBJECT=miss` (a search that
    /// fails early) or a match. `BENCH_MC=1` passes a match context with the
    /// default limits, as PHP does. `BENCH_NATIVE_OFF=1` makes the calls
    /// without the one-pass entry.
    #[test]
    #[ignore = "for instruction counts: run with --release --ignored"]
    fn bench_jit_match() {
        let env = |k: &str| std::env::var(k).unwrap_or_default();
        let iters: usize = env("BENCH_ITERS").parse().unwrap_or(1);
        if env("BENCH_NATIVE_OFF") == "1" {
            crate::matching::NATIVE_OFF.with(|n| n.set(true));
        }
        let router = env("BENCH_PATTERN") == "router";
        let miss = env("BENCH_SUBJECT") == "miss";
        let subject: &[u8] = match (router, miss) {
            (true, false) => b"/api/v1/orders/42/items",
            (true, true) => b"/api/v2/users/7/profile/settings",
            (false, true) => b"https:/x",
            (false, false) => b"https://www.example.org:8080/some/long/path/to/a/resource?x=1&y=2",
        };
        // `BENCH_PATTERN=grep`: an unanchored search of a line with no match,
        // as GNU grep -P makes one per line (a call the one-pass entry does
        // not take).
        let grep = env("BENCH_PATTERN") == "grep";
        let subject: &[u8] = if grep {
            b"static int probe(struct device *dev, const void *data, size_t len)"
        } else {
            subject
        };
        let code = if grep {
            compile(br"EXPORT_SYMBOL(_GPL)?\(")
        } else if router {
            compile(br"^/api/v1/orders/(\d+)(?:/(\w+))?$")
        } else {
            compile(br"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$")
        };
        let f = if env("BENCH_FN") == "match" {
            pcre2_match_8
        } else {
            pcre2_jit_match_8
        };
        // SAFETY: live code and match data until freed below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            let md = pcre2_match_data_create_8(6, ptr::null_mut());
            let mc = if env("BENCH_MC") == "1" {
                pcre2_match_context_create_8(ptr::null_mut())
            } else {
                ptr::null_mut()
            };
            let mut n = 0i64;
            for _ in 0..iters {
                n += i64::from(f(code, subject.as_ptr(), subject.len(), 0, 0, md, mc));
            }
            println!("rc sum {n} calls {iters}");
            if !mc.is_null() {
                pcre2_match_context_free_8(mc);
            }
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
    }

    /// Calls `f` on a fresh thread, as its first library call, with `code`
    /// and `md` (exposed addresses) on the bench URL: whether the thread
    /// was prepared ([`crate::cancel::prepare`]) after the call.
    fn prepared_after(f: MatchFn, code: usize, md: usize, options: u32) -> bool {
        std::thread::spawn(move || {
            assert!(
                !crate::cancel::ready(),
                "a fresh thread: got = prepared, wanted = not"
            );
            let subject = b"/api/v1/users/42";
            // SAFETY: `code` and `md` are live; the thread that made them
            // does not use them until this one is joined.
            let rc = unsafe {
                f(
                    ptr::with_exposed_provenance(code),
                    subject.as_ptr(),
                    subject.len(),
                    0,
                    options,
                    ptr::with_exposed_provenance_mut(md),
                    ptr::null_mut(),
                )
            };
            assert!(
                rc == 2 || rc == codes::ERROR_JIT_BADOPTION,
                "rc: got = {rc}"
            );
            crate::cancel::ready()
        })
        .join()
        .unwrap()
    }

    // pcre2_match and pcre2_jit_match prepare the thread (design 5.3 rule
    // 9) before each step that may make a RandomState, and skip it where
    // none does. A prepare is sticky per thread, so each probe is a fresh
    // thread whose first library call is the probed one; the code objects
    // and match data are made on this thread.
    #[test]
    fn entry_points_prepare_the_thread_where_a_random_state_may_be_made() {
        // What the linear engine builds on the first calls, before TIER's window.
        cg_pcre2::linear::tier_off_for_tests();
        let subject = b"/api/v1/users/42";
        // An anchored one-pass pattern: the native entry answers it where
        // there is native code.
        let pattern = br"^/api/v1/users/(\d+)$";
        let native = maps_linear();
        let jitted = compile(pattern);
        let plain = compile(pattern);
        // SAFETY: live code objects and match data, each freed once, after
        // every probe thread has joined.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(jitted, JIT_COMPLETE), 0);
            let fresh = pcre2_match_data_create_8(4, ptr::null_mut());
            let held = pcre2_match_data_create_8(4, ptr::null_mut());
            let held_plain = pcre2_match_data_create_8(4, ptr::null_mut());
            let (s, n) = (subject.as_ptr(), subject.len());
            // The window of asks decides the entry and makes its code.
            for _ in 0..cg_pcre2::linear::native::ENTRY_WINDOW {
                assert_eq!(
                    pcre2_jit_match_8(jitted, s, n, 0, 0, held, ptr::null_mut()),
                    2
                );
            }
            assert_eq!(
                pcre2_match_8(plain, s, n, 0, 0, held_plain, ptr::null_mut()),
                2
            );
            let (jitted_at, fresh_at) = (jitted.expose_provenance(), fresh.expose_provenance());

            // A match data that holds no pattern: the lookup prepares
            // (code::resolve_found), whatever answers the call after it.
            assert!(
                prepared_after(pcre2_jit_match_8, jitted_at, fresh_at, 0),
                "a lookup: got = not prepared, wanted = prepared"
            );
            // The probes below run on a held pattern, whose key is current
            // only while the registry's epoch stays put: a compile or free
            // on another test thread moves it, and the stale key sends the
            // call to the lookup, which prepares whatever the probe is for.
            // So each is primed (the pattern held again on this thread) and
            // probed until the epoch held across both, and judged on that
            // try alone.
            let held_probe = |f: MatchFn, code: *mut Code, md: *mut MatchData, options: u32| {
                (0..100)
                    .find_map(|_| {
                        let before = crate::code::epoch_for_tests();
                        let rc = if code == plain {
                            pcre2_match_8(code, s, n, 0, 0, md, ptr::null_mut())
                        } else {
                            pcre2_jit_match_8(code, s, n, 0, 0, md, ptr::null_mut())
                        };
                        assert_eq!(rc, 2, "priming");
                        let p = prepared_after(
                            f,
                            code.expose_provenance(),
                            md.expose_provenance(),
                            options,
                        );
                        (crate::code::epoch_for_tests() == before).then_some(p)
                    })
                    .expect("a try with the registry's epoch unmoved")
            };
            // A mode pcre2_jit_compile did not record: pcre2_jit_match
            // prepares before its lookup.
            assert!(
                held_probe(pcre2_jit_match_8, jitted, held, PARTIAL_HARD),
                "an unrecorded mode: got = not prepared, wanted = prepared"
            );
            // The held pattern, with no native code: the matcher prepares.
            assert!(
                held_probe(pcre2_match_8, plain, held_plain, 0),
                "the matcher: got = not prepared, wanted = prepared"
            );
            // The held pattern, answered by its native code: nothing
            // prepares; where there is none, the matcher runs and does.
            assert_eq!(
                held_probe(pcre2_jit_match_8, jitted, held, 0),
                !native,
                "the native entry"
            );

            pcre2_match_data_free_8(fresh);
            pcre2_match_data_free_8(held);
            pcre2_match_data_free_8(held_plain);
            pcre2_code_free_8(jitted);
            pcre2_code_free_8(plain);
        }
    }

    /// A deterministic xorshift, so a failure names its subject.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    fn xorshift(seed: u64) -> impl FnMut() -> u64 {
        let mut s = seed;
        move || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        }
    }

    /// Each pattern as written, inside an empty group and its backreference
    /// (which sends it to the VM, and so to the backtracking JIT, without
    /// changing what it matches), and before `\K`.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    fn variants(pats: &[(&str, u32)]) -> Vec<(String, u32)> {
        pats.iter()
            .flat_map(|&(p, o)| {
                [
                    (p.to_string(), o),
                    (format!("()(?:{p})(?-i)\\1"), o),
                    (format!("(?:{p})\\K"), o),
                ]
            })
            .collect()
    }

    /// A find-all loop over `s` from 0, each call from the last match's
    /// end (one character on past an empty match), with `PCRE2_NO_JIT`
    /// when `nojit` and with `pcre2_jit_match` past the first call when
    /// `jit_entry`; `check` is the options past the first call. The
    /// return codes and ovectors, call by call.
    ///
    /// # Safety
    ///
    /// `code` and `md` live, `md` with room for 16 pairs.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    unsafe fn find_all(
        code: *mut Code,
        md: *mut MatchData,
        s: &[u8],
        nojit: bool,
        jit_entry: bool,
        check: u32,
    ) -> Vec<(c_int, Vec<usize>)> {
        let mut out = Vec::new();
        let mut at = 0;
        loop {
            let chk = if at > 0 { check } else { 0 };
            // SAFETY: the caller's live code and match data; `s` a live
            // slice.
            let rc = unsafe {
                if nojit {
                    pcre2_match_8(
                        code,
                        s.as_ptr(),
                        s.len(),
                        at,
                        cg_pcre2::options::NO_JIT | chk,
                        md,
                        ptr::null_mut(),
                    )
                } else if jit_entry && at > 0 {
                    pcre2_jit_match_8(code, s.as_ptr(), s.len(), at, chk, md, ptr::null_mut())
                } else {
                    pcre2_match_8(code, s.as_ptr(), s.len(), at, chk, md, ptr::null_mut())
                }
            };
            // SAFETY: as above.
            let ov = unsafe { pcre2_get_ovector_pointer_8(md) };
            let n = usize::try_from(rc).map_or(0, |r| 2 * r);
            // SAFETY: the ovector holds `n` words after a match.
            let v: Vec<usize> = (0..n).map(|i| unsafe { *ov.add(i) }).collect();
            out.push((rc, v.clone()));
            if rc <= 0 {
                break;
            }
            let mut next = v[1];
            if v[1] == v[0] {
                if next >= s.len() {
                    break;
                }
                next += 1;
                while next < s.len() && s[next] & 0xC0 == 0x80 {
                    next += 1;
                }
            }
            at = next;
        }
        out
    }

    /// An empty match the native code would find inside a character (#835,
    /// PLAN.md's `NOTEMPTY_ATSTART` case): with the empty match at the
    /// start offset refused, the VM's next start is past the character, and
    /// the next start's read (`btsim::sread_insns`) bails at its
    /// continuation unit, so the JIT answers there too.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn notempty_atstart_answers_past_a_character() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let (bails0, runs0) = (Regex::bt_bail3s(), Regex::bt_search_runs());
        let mut calls = 0;
        for p in [&br"()\1"[..], br"(x?)\1", br"(?:()\1|y)"] {
            let code = compile_with(p, UTF);
            // SAFETY: live code until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    let _ = run(pcre2_jit_match_8, code, b"xx", 0, 0);
                }
                for s in ["\u{e9}", "\u{20ac}x", "a\u{e9}", "\u{1f642}\u{e9}"] {
                    let s = s.as_bytes();
                    for at in (0..=s.len()).filter(|&at| at == s.len() || s[at] & 0xc0 != 0x80) {
                        for opts in [NOTEMPTY_ATSTART, 0] {
                            let want =
                                run(pcre2_match_8, code, s, at, NO_UTF_CHECK | NO_JIT | opts);
                            let got = run(pcre2_jit_match_8, code, s, at, NO_UTF_CHECK | opts);
                            assert_eq!(
                                got,
                                want,
                                "/{}/ on {:?} at {at}, options {opts:#x}: got = JIT, wanted = no JIT",
                                String::from_utf8_lossy(p),
                                String::from_utf8_lossy(s)
                            );
                            calls += 1;
                        }
                    }
                }
                pcre2_code_free_8(code);
            }
        }
        let (bails, runs) = (Regex::bt_bail3s() - bails0, Regex::bt_search_runs() - runs0);
        eprintln!("notempty_atstart: {calls} calls, {runs} native searches, {bails} bails");
        assert!(
            runs > 0 && bails > 0,
            "native searches {runs}, bails {bails}"
        );
    }

    /// A call whose start offset is inside a character, which only
    /// `PCRE2_NO_UTF_CHECK` lets through, answers as with `PCRE2_NO_JIT`:
    /// a native match at the call's own start is the VM's attempt there,
    /// and a later start
    /// inside a character never answers (the start read).
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn a_start_inside_a_character_answers_as_no_jit() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let (mut calls, mut native) = (0, 0);
        for p in [&br"()\1"[..], br"(x?)\1", br"(?:()\1|y)", br"(a?)\1x"] {
            let code = compile_with(p, UTF);
            // SAFETY: live code until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    let _ = run(pcre2_jit_match_8, code, b"xx", 0, 0);
                }
                for s in ["\u{e9}", "\u{20ac}x", "a\u{e9}", "\u{1f642}\u{e9}x"] {
                    let s = s.as_bytes();
                    for at in (0..s.len()).filter(|&at| s[at] & 0xc0 == 0x80) {
                        for opts in [NOTEMPTY_ATSTART, 0] {
                            let want =
                                run(pcre2_match_8, code, s, at, NO_UTF_CHECK | NO_JIT | opts);
                            let r0 = Regex::bt_search_runs();
                            let got = run(pcre2_jit_match_8, code, s, at, NO_UTF_CHECK | opts);
                            native += Regex::bt_search_runs() - r0;
                            assert_eq!(
                                got,
                                want,
                                "/{}/ on {:?} at {at}, options {opts:#x}: got = JIT, wanted = no JIT",
                                String::from_utf8_lossy(p),
                                String::from_utf8_lossy(s)
                            );
                            calls += 1;
                        }
                    }
                }
                pcre2_code_free_8(code);
            }
        }
        eprintln!("inside a character: {calls} calls, {native} native searches");
        assert!(
            native > 0,
            "native searches from inside a character: got = 0, wanted = some"
        );
    }

    /// Ill-formed UTF-8 under `PCRE2_NO_UTF_CHECK`, a promise the caller
    /// breaks, so upstream does not define the call: each call from each
    /// offset answers as with `PCRE2_NO_JIT`.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn unchecked_ill_formed_subjects_answer_as_no_jit() {
        use cg_pcre2::options::{NO_JIT, UTF};
        let mut rnd = xorshift(0xD1B5_4A32_D192_ED03);
        let pats: [&[u8]; 10] = [
            br"(\w+) \1",
            br"(a+)b\1",
            br"()(?:\w+)\1",
            br"(.)\1",
            br"a.c",
            br"\b\w+",
            br".+?x",
            br"(?<=a)b",
            // BT-prop (#1792): a property's run and a lazy one, which
            // the VM takes in UTF mode until a wide template (#1825).
            br"\pL+",
            br"\P{Lu}*?b",
        ];
        let atoms: [&[u8]; 12] = [
            b"a",
            b"b",
            b"c",
            b"x",
            b" ",
            b"ab ",
            b"aab",
            b"\x80",
            b"\xc3",
            b"\xe0\xc3",
            b"\xff",
            b"\xc3\xa9",
        ];
        let (mut calls, mut native, mut bails) = (0, 0, 0);
        for p in pats {
            let code = compile_with(p, UTF);
            // SAFETY: live code until freed below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    let _ = run(pcre2_jit_match_8, code, b"xx", 0, 0);
                }
                for _ in 0..64 {
                    let mut s: Vec<u8> = Vec::new();
                    for _ in 0..(rnd() % 24) {
                        s.extend_from_slice(atoms[usize::try_from(rnd() % 12).unwrap()]);
                    }
                    for at in 0..=s.len() {
                        let want = run(pcre2_match_8, code, &s, at, NO_UTF_CHECK | NO_JIT);
                        let (r0, b0) = (Regex::bt_search_runs(), Regex::bt_bail3s());
                        let got = run(pcre2_jit_match_8, code, &s, at, NO_UTF_CHECK);
                        native += Regex::bt_search_runs() - r0;
                        bails += Regex::bt_bail3s() - b0;
                        assert_eq!(
                            got,
                            want,
                            "/{}/ on {s:?} at {at}: got = JIT, wanted = no JIT",
                            String::from_utf8_lossy(p)
                        );
                        calls += 1;
                    }
                }
                pcre2_code_free_8(code);
            }
        }
        eprintln!("ill-formed: {calls} calls, {native} native searches, {bails} bails");
        assert!(
            native > 100 && bails > 100,
            "native searches {native}, bails {bails}"
        );
    }

    /// A search that resumes after a bail of the bail class (#835) keeps
    /// the VM's limits: each start the VM takes, and each the native code
    /// takes after it, gets the budget the VM hands an attempt, so a match
    /// limit or a depth limit an attempt past a character above U+007F
    /// reaches is reported as with `PCRE2_NO_JIT`, and an answer within
    /// the limits is the same.
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    #[test]
    fn utf_resume_keeps_the_vm_s_limits() {
        // Each pattern, and whether each set's native runs of it must bail
        // (the two `!` patterns' runs seldom reach `é`: a few bails over
        // the whole sweep). The six patterns are split over two tests so
        // the harness runs them in parallel.
        let (ml, dl, nl) = utf_resume_limits(&[
            (br"(a+)a\1x", true),
            (br"(\w+)\w\1!", false),
            (br"(\w)+\1!", false),
        ]);
        assert!(
            ml > 20 && dl > 20 && nl > 20,
            "match limits {ml}, depth limits {dl}, with native code {nl}"
        );
    }

    /// [`utf_resume_keeps_the_vm_s_limits`]'s other three patterns, and one
    /// resuming call of `(.+)a\1z`.
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    #[test]
    fn utf_resume_keeps_the_vm_s_limits_2() {
        // `(?:(a)a)+\1x`'s narrow items fail, not bail, at wide units
        // since BT-narrow, #1936.
        let (ml, dl, nl) = utf_resume_limits(&[
            (br"(.+)a\1z", true),
            (br"(\w+) \1", true),
            (br"(?:(a)a)+\1x", false),
        ]);
        assert!(
            ml > 20 && dl > 20 && nl > 20,
            "match limits {ml}, depth limits {dl}, with native code {nl}"
        );
    }

    /// The sweep of [`utf_resume_keeps_the_vm_s_limits`] over `pats`:
    /// match limits, depth limits and depth limits with native code
    /// running, over every set.
    #[cfg(all(
        any(
            target_arch = "aarch64",
            all(target_arch = "x86_64", target_os = "linux", feature = "x86-jit")
        ),
        feature = "jit",
        not(miri)
    ))]
    fn utf_resume_limits(pats: &[(&[u8], bool)]) -> (usize, usize, usize) {
        use crate::context::pcre2_set_depth_limit_8;
        use cg_pcre2::options::{NO_JIT, UTF};
        let mut subjects: Vec<Vec<u8>> = Vec::new();
        for n in [6, 40, 120] {
            let a = "a".repeat(n);
            subjects.push(format!("\u{e9}{a}ax!z").into_bytes());
            subjects.push(format!("x\u{4e2d} {a} \u{e9}{a}a!z \u{e9}x").into_bytes());
            subjects.push(format!("{a}\u{e9}{a}b {a}x").into_bytes());
        }
        // A depth limit of 1 or 2 leaves the native code no credit (an
        // attempt's credit must exceed the program's instructions,
        // `vm::bt::native_attempt`), so those sets run in the VM; 20 and
        // 40 reach the depth limit with native code running.
        let limits: [(u32, u32); 8] = [
            (50, 1000),
            (1000, 1000),
            (20_000, 1000),
            (1_000_000, 1),
            (1_000_000, 2),
            (1_000_000, 20),
            (1_000_000, 40),
            (10_000_000, 10_000_000),
        ];
        let (mut calls, mut match_limits, mut depth_limits, mut native_depth_limits) = (0, 0, 0, 0);
        for &(p, bails) in pats {
            if p == br"(.+)a\1z" {
                let code = compile_with(p, UTF);
                // SAFETY: live objects until freed below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    for _ in 0..2 {
                        let _ = run(pcre2_jit_match_8, code, b"aaaaax", 0, 0);
                    }
                    // One call resumes: the search from 0 bails at `é`, the
                    // native attempt at start 0 bails there too and the VM
                    // takes that start, and the search goes native again
                    // from 2 (two bails, two native searches). The resume is
                    // the driver's, so first 64 calls turn the lean entry
                    // off (its UTF profile, `vm::bt::lean_profile`). The
                    // plain route's profile (#1945) does not count a
                    // program that takes the native search, so the code
                    // stays on.
                    let s = &subjects[0];
                    let want = run(pcre2_match_8, code, s, 0, NO_UTF_CHECK | NO_JIT);
                    for _ in 0..64 {
                        assert_eq!(run(pcre2_jit_match_8, code, s, 0, NO_UTF_CHECK), want);
                    }
                    let (b, r) = (Regex::bt_bail3s(), Regex::bt_search_runs());
                    assert_eq!(run(pcre2_jit_match_8, code, s, 0, NO_UTF_CHECK), want);
                    let (b, r) = (Regex::bt_bail3s() - b, Regex::bt_search_runs() - r);
                    assert!(
                        b == 2 && r == 2,
                        "one call on {:?}: bails, native searches: got = {b}, {r}, wanted = 2, 2",
                        String::from_utf8_lossy(s)
                    );
                    pcre2_code_free_8(code);
                }
            }
            for (ml, dl) in limits {
                let (mut b, mut r, mut ms, mut ds) = (0, 0, 0, 0);
                for s in &subjects {
                    // Each run of 8 starts gets fresh code, so no set runs
                    // on code an earlier set's calls may have changed
                    // (these programs take the native search, which the
                    // plain route's profile, #1945, does not count; the
                    // asserts below hold if that changes). (Fresh
                    // code for each start runs no native search for four of
                    // these patterns.)
                    let starts: Vec<usize> = (0..=s.len())
                        .filter(|&at| at == s.len() || s[at] & 0xc0 != 0x80)
                        .collect();
                    for chunk in starts.chunks(8) {
                        let code = compile_with(p, UTF);
                        // SAFETY: live objects until freed below.
                        unsafe {
                            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                            for _ in 0..2 {
                                let _ = run(pcre2_jit_match_8, code, b"aaaaax", 0, 0);
                            }
                            let (b1, r1) = (Regex::bt_bail3s(), Regex::bt_search_runs());
                            let mc = pcre2_match_context_create_8(ptr::null_mut());
                            pcre2_set_match_limit_8(mc, ml);
                            pcre2_set_depth_limit_8(mc, dl);
                            for &at in chunk {
                                let want =
                                    run_in(pcre2_match_8, code, s, at, NO_UTF_CHECK | NO_JIT, mc);
                                let got = run_in(pcre2_jit_match_8, code, s, at, NO_UTF_CHECK, mc);
                                assert_eq!(
                                    got,
                                    want,
                                    "/{}/ on {:?} at {at}, limits {ml} {dl}: got = JIT, wanted = no JIT",
                                    String::from_utf8_lossy(p),
                                    String::from_utf8_lossy(s)
                                );
                                calls += 1;
                                ms += usize::from(want.0 == codes::ERROR_MATCHLIMIT);
                                ds += usize::from(want.0 == codes::ERROR_DEPTHLIMIT);
                            }
                            b += Regex::bt_bail3s() - b1;
                            r += Regex::bt_search_runs() - r1;
                            pcre2_match_context_free_8(mc);
                            pcre2_code_free_8(code);
                        }
                    }
                }
                eprintln!(
                    "/{}/ limits {ml} {dl}: {r} native searches, {b} bails, {ms} match limits, {ds} depth limits",
                    String::from_utf8_lossy(p)
                );
                if dl > 2 {
                    assert!(
                        r > 0 && (b > 0 || !bails),
                        "/{}/ limits {ml} {dl}: native searches {r}, bails {b}",
                        String::from_utf8_lossy(p)
                    );
                    native_depth_limits += ds;
                }
                match_limits += ms;
                depth_limits += ds;
            }
        }
        eprintln!(
            "resume limits: {calls} calls, {match_limits} match limits, {depth_limits} depth limits ({native_depth_limits} with native code)"
        );
        (match_limits, depth_limits, native_depth_limits)
    }

    /// UTF programs (not UCP) answer as with `PCRE2_NO_JIT` on subjects
    /// with units at or above 0x80 anywhere, find-all from each match's
    /// end (#835's bail class: such a unit reaches the code's bail exit,
    /// and the VM takes the start it names).
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn utf_calls_answer_as_no_jit() {
        utf_calls_diff(64);
    }

    /// [`utf_calls_answer_as_no_jit`] with `UTF_ROUNDS` subjects a
    /// pattern (20000 by default).
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    #[ignore = "long: run with --release --ignored --nocapture"]
    fn utf_calls_answer_as_no_jit_long() {
        utf_calls_diff(std::env::var("UTF_ROUNDS").map_or(20_000, |r| r.parse().unwrap()));
    }

    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    fn utf_calls_diff(rounds: usize) {
        use cg_pcre2::options::{CASELESS, UTF};
        let mut rnd = xorshift(0x9E37_79B9_7F4A_7C15);
        let pats: &[(&str, u32)] = &[
            (r"(\w+) \1", 0),
            (r"(a+)b\1", 0),
            (r"\bfoo\b", 0),
            (r"\Bo", 0),
            (r".+?x", 0),
            (r"[^x]+y", 0),
            (r"a.c", 0),
            (r"(\w+)\s+\1", 0),
            (r"x*$", 0),
            (r"^\w+$", MULTILINE),
            (r"^.", MULTILINE),
            (r".$", MULTILINE),
            (r"[\s\S]a", 0),
            (r"(?:ab|cd)+e", 0),
            (r"\d+", 0),
            (r"\W+", 0),
            (r"a\z", 0),
            (r"a\Z", 0),
            (r"\b\w", 0),
            (r"(a|é)+b", 0),
            (r"é+", 0),
            (r"[a-zé]+ ", 0),
            (r"(.)\1", 0),
            (r"a*?b", 0),
            (r"(?:a.)*?c", 0),
            (r"\w+(?=x)?", 0),
            (r"(\w)(\w)?\2", 0),
            (r"[^\n]{2,4}z", 0),
            (r".{3}", 0),
            (r"(?s).{2}", 0),
            (r"\S+", 0),
            (r"[a-z]+é", 0),
            (r"a[^x]", 0),
            (r"\d\D", 0),
            (r"(?i)k\w", 0),
            (r"(?i)s+", 0),
            (r"[ks]+", CASELESS),
            (r"\w+\b", 0),
            (r"(?m)^a", 0),
            (r"foo.", 0),
            (r"éfoo", 0),
            (r"aé", 0),
            (r"ab[^x]", 0),
            (r"中.", 0),
        ];
        let atoms: &[&str] = &[
            "a", "b", "c", "x", "y", "z", "o", "foo", " ", " ", "\n", "1", "aab", "aaba", "é", "ä",
            "中", "α", "🙂", "e", "d", "_", "k", "s", "\u{212a}", "\u{17f}", "K", "S", "éfoo",
            "aé", "中a",
        ];
        let (mut subjects, mut runs, mut calls) = (0usize, 0u32, 0usize);
        let bails0 = Regex::bt_bail3s();
        for (p, opts) in &variants(pats) {
            let code = compile_with(p.as_bytes(), UTF | *opts);
            // SAFETY: live code and match data until the frees below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let md = pcre2_match_data_create_8(16, ptr::null_mut());
                for round in 0..rounds {
                    let mut s = String::new();
                    let len = (rnd() % 40) as usize + if round % 16 == 0 { 300 } else { 0 };
                    for _ in 0..len {
                        s.push_str(atoms[usize::try_from(rnd() % atoms.len() as u64).unwrap()]);
                    }
                    let s = s.as_bytes();
                    let r0 = Regex::bt_search_runs();
                    let jit = find_all(code, md, s, false, false, NO_UTF_CHECK);
                    runs += Regex::bt_search_runs() - r0;
                    let vm = find_all(code, md, s, true, false, NO_UTF_CHECK);
                    assert_eq!(
                        jit,
                        vm,
                        "pattern {p:?} subject {:?}",
                        String::from_utf8_lossy(s)
                    );
                    subjects += 1;
                    calls += jit.len();
                }
                pcre2_match_data_free_8(md);
                pcre2_code_free_8(code);
            }
        }
        let bails = Regex::bt_bail3s() - bails0;
        eprintln!(
            "utf: subjects={subjects} calls={calls} native_search_runs={runs} bail_class_bails={bails}"
        );
        assert!(runs > 0, "native search runs: got = 0, wanted = some");
        // A program whose map has the bail class runs over any subject
        // (#835): its searches bail at units at or above 0x80, and the VM
        // takes the start they name.
        assert!(bails > 0, "bail class bails: got = 0, wanted = some");
    }

    /// UTF programs answer as with `PCRE2_NO_JIT` on invalid subjects, find
    /// all from each match's end: under `PCRE2_NO_UTF_CHECK`, and compiled
    /// with `PCRE2_MATCH_INVALID_UTF` (#835: the code reads below 0x80 or
    /// bails, and `.` reads the unit after the one it takes, so a
    /// continuation unit after an ASCII one reaches the bail exit too).
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn utf_invalid_subjects_answer_as_no_jit() {
        use cg_pcre2::options::UTF;
        let mut rnd = xorshift(0x2545_F491_4F6C_DD1D);
        // Each with a backreference, so the backtracking profile takes it.
        let pats = [
            "(.)\\1",
            "(a.)\\1",
            "(.+?)x\\1",
            "(.)c\\1",
            "(.{3})\\1",
            "(.{2,4})b\\1",
            "(?:a(.))*?c\\1",
            "(.*)b\\1",
            "(.+)\\1",
            "(a.)+\\1",
            "(.)\\1\\z",
            "(?s)(.)\\1",
            "(x).*?\\1$",
            "(\\w+) \\1",
            "\\b(.)\\1",
            "([^x].)\\1",
            "(.)(.)\\2",
        ];
        let atoms: &[&[u8]] = &[
            b"a",
            b"b",
            b"c",
            b"x",
            b" ",
            b"\n",
            b"\x80",
            b"\xbf",
            b"\xc3",
            b"\xc3\xa9",
            b"\xe4\xb8",
            b"\xe4\xb8\xad",
            b"\xff",
            b"ab",
            b"a\x80",
        ];
        // Native search runs per pass, so that each pass, the
        // `PCRE2_MATCH_INVALID_UTF` one included, must reach native code.
        let (mut calls, mut runs) = (0usize, [0u32; 2]);
        for p in pats {
            for (pass, (copts, check)) in [(UTF, NO_UTF_CHECK), (UTF | MATCH_INVALID_UTF, 0)]
                .into_iter()
                .enumerate()
            {
                let code = compile_with(p.as_bytes(), copts);
                // SAFETY: live code and match data until the frees below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    let md = pcre2_match_data_create_8(16, ptr::null_mut());
                    for _ in 0..200 {
                        let mut s = Vec::new();
                        for _ in 0..(rnd() % 24) {
                            s.extend_from_slice(
                                atoms[usize::try_from(rnd() % atoms.len() as u64).unwrap()],
                            );
                        }
                        // A malformation splits the subject into fragments,
                        // so the `PCRE2_MATCH_INVALID_UTF` pass covers
                        // fragments past the lazy first one as well.
                        if copts & MATCH_INVALID_UTF != 0 && std::str::from_utf8(&s).is_ok() {
                            let at = usize::try_from(rnd() % (s.len() as u64 + 1)).unwrap();
                            s.insert(at, 0xff);
                        }
                        let r0 = Regex::bt_search_runs();
                        let first = if check == 0 { 0 } else { NO_UTF_CHECK };
                        let jit = find_all_from(code, md, &s, false, first, check);
                        runs[pass] += Regex::bt_search_runs() - r0;
                        let vm = find_all_from(code, md, &s, true, first, check);
                        assert_eq!(jit, vm, "pattern {p:?} options {copts:#x} subject {s:x?}");
                        calls += jit.len();
                    }
                    pcre2_match_data_free_8(md);
                    pcre2_code_free_8(code);
                }
            }
        }
        let [unchecked, invalid] = runs;
        eprintln!(
            "utf invalid: calls={calls} native_search_runs: no_utf_check={unchecked} match_invalid_utf={invalid}"
        );
        assert!(
            unchecked > 0,
            "NO_UTF_CHECK native search runs: got = 0, wanted = some"
        );
        assert!(
            invalid > 0,
            "MATCH_INVALID_UTF native search runs: got = 0, wanted = some"
        );
    }

    /// The lazy first fragment of a `PCRE2_MATCH_INVALID_UTF` subject goes
    /// native (#835): grep-like patterns, multiline `^` (git grep -P) and
    /// backreferences answer as with `PCRE2_NO_JIT` over subjects whose
    /// first fragment ends anywhere, find-all from each match's end, and
    /// some first fragments took the native search
    /// (`Regex::bt_lazy_searches`).
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn lazy_first_fragments_answer_as_no_jit() {
        use cg_pcre2::options::UTF;
        let mut rnd = xorshift(0x9E37_79B9_7F4A_7C15);
        let pats = [
            "foo",
            "\\w+@\\w+",
            "a.c",
            "\\d+",
            "[a-z]+\\b",
            "x$",
            "x\\z",
            "x\\Z",
            "(?m)^ab",
            "(?m)a\\n^",
            "(?m)(a)(?:\\1|\\n)^",
            "(?m)(.)\\1\\n^",
            "(?m)(.)\\1^",
            "(?m)^(.)\\1",
            "(?m)\\n^",
            "(?m)^$",
            "(?m)x$",
            "(?m)^\\w",
            "\\bfoo\\b",
            "(\\w+) \\1",
            "(a.)\\1",
            "(.)\\1",
            "(fo|o)+\\1",
            "f.*o",
            "(?s).o",
            "o{2,}",
            "[^ ]+ ",
        ];
        let atoms: &[&[u8]] = &[
            b"a",
            b"b",
            b"c",
            b"f",
            b"o",
            b"x",
            b"1",
            b"@",
            b" ",
            b"\n",
            b"foo",
            b"ab",
            b"\x80",
            b"\xc3",
            b"\xc3\xa9",
            b"\xe4\xb8\xad",
            b"\xff",
        ];
        let (mut calls, mut lazy) = (0usize, 0u32);
        for p in pats {
            let code = compile_with(p.as_bytes(), UTF | MATCH_INVALID_UTF);
            // SAFETY: live code and match data until the frees below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let md = pcre2_match_data_create_8(16, ptr::null_mut());
                for _ in 0..300 {
                    let mut s = Vec::new();
                    for _ in 0..(rnd() % 20) {
                        // Mostly ASCII: an invalid unit now and then.
                        let k = usize::try_from(rnd() % atoms.len() as u64).unwrap();
                        let k = if k >= 12 && !rnd().is_multiple_of(3) {
                            k % 12
                        } else {
                            k
                        };
                        s.extend_from_slice(atoms[k]);
                    }
                    let l0 = Regex::bt_lazy_searches();
                    let jit = find_all_from(code, md, &s, false, 0, 0);
                    lazy += Regex::bt_lazy_searches() - l0;
                    let vm = find_all_from(code, md, &s, true, 0, 0);
                    assert_eq!(jit, vm, "pattern {p:?} subject {s:x?}");
                    calls += jit.len();
                }
                pcre2_match_data_free_8(md);
                pcre2_code_free_8(code);
            }
        }
        eprintln!("lazy first fragments: calls={calls} native_lazy_searches={lazy}");
        assert!(lazy > 0, "native lazy searches: got = 0, wanted = some");
    }

    /// A lazy first fragment's native search that bails leaves the start
    /// it bailed at undecided (`vm::bt::cut_answers`): `(.)\1` on
    /// `c3 a9 c3 a9 ff` bails at 0, where `.` reads 0xc3, and the VM then
    /// matches 0..4 there, as with `PCRE2_NO_JIT`.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn lazy_first_fragment_bail_leaves_its_start_to_the_vm() {
        use cg_pcre2::options::UTF;
        let code = compile_with(b"(.)\\1", UTF | MATCH_INVALID_UTF);
        let s = b"\xc3\xa9\xc3\xa9\xff";
        // SAFETY: live code and match data until the frees below.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            let md = pcre2_match_data_create_8(16, ptr::null_mut());
            // The first call makes no native code (docs/jit.md section 3.7).
            find_all_from(code, md, b"x", false, 0, 0);
            let (l0, b0) = (Regex::bt_lazy_searches(), Regex::bt_bail3s());
            let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
            let (lazy, bails) = (Regex::bt_lazy_searches() - l0, Regex::bt_bail3s() - b0);
            let ov = pcre2_get_ovector_pointer_8(md);
            let first: Vec<usize> = (0..4).map(|i| *ov.add(i)).collect();
            let jit = find_all_from(code, md, s, false, 0, 0);
            let vm = find_all_from(code, md, s, true, 0, 0);
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
            assert_eq!(jit, vm, "find-all: got = JIT's, wanted = NO_JIT's");
            assert_eq!(
                (rc, first),
                (2, vec![0, 4, 0, 2]),
                "first match: got = left, wanted = 0..4"
            );
            assert_eq!(lazy, 1, "native lazy searches: got = {lazy}, wanted = 1");
            assert!(bails > 0, "bails: got = 0, wanted = some");
        }
    }

    /// [`find_all`] with the options of the first call `first` and of the
    /// rest `check`.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    unsafe fn find_all_from(
        code: *mut Code,
        md: *mut MatchData,
        s: &[u8],
        nojit: bool,
        first: u32,
        check: u32,
    ) -> Vec<(c_int, Vec<usize>)> {
        let mut out = Vec::new();
        let mut at = 0;
        loop {
            let opt = (if at > 0 { check } else { first })
                | if nojit { cg_pcre2::options::NO_JIT } else { 0 };
            // SAFETY: the caller's live code and match data; `s` a live
            // slice.
            let rc =
                unsafe { pcre2_match_8(code, s.as_ptr(), s.len(), at, opt, md, ptr::null_mut()) };
            // SAFETY: as above.
            let ov = unsafe { pcre2_get_ovector_pointer_8(md) };
            let n = usize::try_from(rc).map_or(0, |r| 2 * r);
            // SAFETY: the ovector holds `n` words after a match.
            let v: Vec<usize> = (0..n).map(|i| unsafe { *ov.add(i) }).collect();
            out.push((rc, v.clone()));
            if rc <= 0 {
                break;
            }
            let mut next = v[1];
            if v[1] == v[0] {
                if next >= s.len() {
                    break;
                }
                next += 1;
                while next < s.len() && s[next] & 0xC0 == 0x80 {
                    next += 1;
                }
            }
            at = next;
        }
        out
    }

    /// UTF and UCP programs answer as with `PCRE2_NO_JIT` through
    /// `pcre2_jit_match` (PHP's call) on subjects with units at or above
    /// 0x80 anywhere, find-all from each match's end, the first call
    /// checking the UTF and the rest with `PCRE2_NO_UTF_CHECK`.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn ucp_calls_answer_as_no_jit() {
        ucp_calls_diff(32, false);
    }

    /// [`ucp_calls_answer_as_no_jit`] with `UCP_ROUNDS` subjects a
    /// pattern (20000 by default).
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    #[ignore = "long: run with --release --ignored --nocapture"]
    fn ucp_calls_answer_as_no_jit_long() {
        ucp_calls_diff(
            std::env::var("UCP_ROUNDS").map_or(20_000, |r| r.parse().unwrap()),
            false,
        );
    }

    /// The same with `PCRE2_MATCH_INVALID_UTF` (GNU grep's flags) and
    /// ill-formed sequences among the atoms.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    #[ignore = "long: run with --release --ignored --nocapture"]
    fn ucp_calls_answer_as_no_jit_invalid() {
        ucp_calls_diff(
            std::env::var("UCP_ROUNDS").map_or(5_000, |r| r.parse().unwrap()),
            true,
        );
    }

    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    fn ucp_calls_diff(rounds: usize, invalid: bool) {
        use cg_pcre2::options::{CASELESS, UCP, UTF};
        let mut rnd = xorshift(0x2545_F491_4F6C_DD1D);
        let pats: &[(&str, u32)] = &[
            (r"(\w+) \1", 0),
            (r"(a+)b\1", 0),
            (r"\b(\w+) \1\b", 0),
            (r"\bfoo\b", 0),
            (r"\Bo", 0),
            (r"\b\w", 0),
            (r"\w+\b", 0),
            (r"\w\B", 0),
            (r"(\w+)\s+\1", 0),
            (r"\d+", 0),
            (r"\D\d", 0),
            (r"\W+", 0),
            (r"\s+x", 0),
            (r"\S+", 0),
            (r"\s\S", 0),
            (r"x\s*$", 0),
            (r"^\w+$", MULTILINE),
            (r"[[:alpha:]]+", 0),
            (r"[[:punct:]]+", 0),
            (r"[[:space:]]x", 0),
            (r"[[:graph:]]+", 0),
            (r"[[:print:]]{2}", 0),
            (r"[[:upper:]][[:lower:]]+", 0),
            (r"[[:alnum:]]+_", 0),
            (r"[[:cntrl:]]", 0),
            (r"[[:word:]]+", 0),
            (r"[[:digit:]][[:xdigit:]]", 0),
            (r"[^[:alpha:]]+", 0),
            (r"[\w-]+", 0),
            (r"[^\W_]+", 0),
            (r"[\d\s]+", 0),
            (r"(?i)k\w", 0),
            (r"(?i)s+", 0),
            (r"(?i)ks", 0),
            (r"[ks]+", CASELESS),
            (r"(?i)\bk", 0),
            (r"(?i)(\w)\1", 0),
            (r"\p{L}+", 0),
            (r"\p{Lu}\p{Ll}", 0),
            (r"\P{L}+", 0),
            (r"\p{Nd}+", 0),
            (r"\p{Xwd}+\b", 0),
            (r"\p{Latin}+", 0),
            (r"\p{Greek}", 0),
            (r"\pL\PL", 0),
            (r"\p{Zs}", 0),
            (r".\w", 0),
            (r"(?s).\w", 0),
            (r"\w.\w", 0),
            (r"\w+(?=\s)", 0),
            (r"\w{2,4}\b", 0),
            (r"(\w)(\w)?\2", 0),
            (r"é\w", 0),
            (r"\w+é", 0),
            (r"中\w", 0),
            (r"\h+\w", 0),
            (r"\v\w", 0),
            (r"\R\w", 0),
            (r"\X\w", 0),
            (r"(?m)^\W", 0),
            (r"\w$", MULTILINE),
        ];
        let mut atoms: Vec<&[u8]> = [
            "a",
            "b",
            "c",
            "x",
            "y",
            "z",
            "o",
            "foo",
            " ",
            " ",
            "\t",
            "\n",
            "\r",
            "\r\n",
            "1",
            "9",
            "aab",
            "aaba",
            "_",
            "-",
            "!",
            "$",
            "k",
            "s",
            "K",
            "S",
            "\u{212a}",
            "\u{17f}",
            "\u{85}",
            "\u{a0}",
            "é",
            "É",
            "ä",
            "ß",
            "中",
            "文",
            "α",
            "Ω",
            "🙂",
            "\u{1d7d9}",
            "\u{663}",
            "\u{2028}",
            "\u{300}",
            "\u{2003}",
            "\u{ff3f}",
            "éfoo",
            "aé",
            "中a",
            "\u{7f}",
            "\u{1}",
            "\u{b5}",
            "\u{1e9e}",
        ]
        .iter()
        .map(|s| s.as_bytes())
        .collect();
        if invalid {
            atoms.extend_from_slice(&[b"\xff", b"\xc3", b"\x80", b"\xe4\xb8", b"\xed\xa0\x80"]);
        }
        let base = UTF | UCP | if invalid { MATCH_INVALID_UTF } else { 0 };
        let check = if invalid { 0 } else { NO_UTF_CHECK };
        let (mut subjects, mut runs, mut calls) = (0usize, 0u32, 0usize);
        for (p, opts) in &variants(pats) {
            let code = compile_with(p.as_bytes(), base | *opts);
            // SAFETY: live code and match data until the frees below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let md = pcre2_match_data_create_8(16, ptr::null_mut());
                for round in 0..rounds {
                    let mut s: Vec<u8> = Vec::new();
                    let len = (rnd() % 40) as usize + if round % 16 == 0 { 300 } else { 0 };
                    for _ in 0..len {
                        s.extend_from_slice(
                            atoms[usize::try_from(rnd() % atoms.len() as u64).unwrap()],
                        );
                    }
                    let r0 = Regex::bt_search_runs();
                    let jit = find_all(code, md, &s, false, true, check);
                    runs += Regex::bt_search_runs() - r0;
                    let vm = find_all(code, md, &s, true, false, check);
                    assert_eq!(
                        jit,
                        vm,
                        "pattern {p:?} subject {:?}",
                        String::from_utf8_lossy(&s)
                    );
                    subjects += 1;
                    calls += jit.len();
                }
                pcre2_match_data_free_8(md);
                pcre2_code_free_8(code);
            }
        }
        eprintln!(
            "ucp: invalid={invalid} subjects={subjects} calls={calls} native_search_runs={runs}"
        );
        if !invalid {
            assert!(runs > 0, "native search runs: got = 0, wanted = some");
        }
    }

    /// 8-bit programs outside UTF whose classes have properties (UCP's
    /// `\w`, `\d`, POSIX classes, and `\p` in either mode) answer as with
    /// `PCRE2_NO_JIT` on subjects with units 0x80..0xFF, which the code
    /// decides by the classes' membership of each unit as a code point,
    /// find-all from each match's end.
    #[cfg(all(target_arch = "aarch64", feature = "jit", not(miri)))]
    #[test]
    fn nonutf_property_calls_answer_as_no_jit() {
        use cg_pcre2::options::UCP;
        let mut rnd = xorshift(0x1F83_D9AB_FB41_BD6B);
        let pats: &[(&str, u32)] = &[
            (r"\w+=", UCP),
            (r"\W=", UCP),
            (r"[\p{L}]+=", UCP),
            (r"[\p{L}]+=", 0),
            (r"(\w+) \1", UCP),
            (r"\d+\D", UCP),
            (r"\s\S", UCP),
            (r"[[:alpha:]]+", UCP),
            (r"[[:punct:]]+", UCP),
            (r"[^\W_]+", UCP),
            (r"[\p{Lu}\d]+", 0),
            (r"\b\w", UCP),
            // BT-prop (#1792): a bounded run that gives back, and a
            // property in a lookbehind.
            (r"\pL{1,2}b", 0),
            (r"(?<=\P{Yi}{3}A)X", 0),
        ];
        let atoms: &[&[u8]] = &[
            b"a", b"b", b"x", b"=", b" ", b"1", b"_", b"ab ", b"\xe9", b"\xd7", b"\xc0", b"\xaa",
            b"\xb5", b"\xa0", b"\x85", b"\xbf", b"\xf7", b"\xff", b"\xb2", b"\xe9=",
        ];
        let (mut subjects, mut runs) = (0usize, 0u32);
        for (p, opts) in &variants(pats) {
            let code = compile_with(p.as_bytes(), *opts);
            // SAFETY: live code and match data until the frees below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let md = pcre2_match_data_create_8(16, ptr::null_mut());
                for _ in 0..32 {
                    let mut s: Vec<u8> = Vec::new();
                    for _ in 0..(rnd() % 40) {
                        s.extend_from_slice(
                            atoms[usize::try_from(rnd() % atoms.len() as u64).unwrap()],
                        );
                    }
                    let r0 = Regex::bt_search_runs();
                    let jit = find_all(code, md, &s, false, true, 0);
                    runs += Regex::bt_search_runs() - r0;
                    let vm = find_all(code, md, &s, true, false, 0);
                    assert_eq!(jit, vm, "pattern {p:?} subject {s:?}");
                    subjects += 1;
                }
                pcre2_match_data_free_8(md);
                pcre2_code_free_8(code);
            }
        }
        eprintln!("nonutf: subjects={subjects} native_search_runs={runs}");
        assert!(runs > 0, "native search runs: got = 0, wanted = some");
    }

    /// A call without `PCRE2_ANCHORED` on a pattern with a `$` under a
    /// newline other than LF (CR or NUL), not compiled anchored, which
    /// `exec` leaves to the VM (`Linear::dollar_to_vm`), is left there by
    /// every native and table route too: the find code (kinds 3 and 5),
    /// the start-anchored entry (kinds 1 and 6), the dense route (kind 7)
    /// and the wide table. So after `pcre2_jit_compile` it answers the
    /// match limit as `pcre2_match` with no native code (JS6, #1582), and
    /// that answer is the VM's: each pinned call below is
    /// `PCRE2_ERROR_MATCHLIMIT` at a match limit of 1, as upstream's
    /// interpreter charges the attempt and then a group's or a repeat's
    /// frame. An anchored call is the linear engine's on both paths.
    /// Not under Miri: no native code maps there, and its 17 patterns'
    /// calls take longer than the leg's 20 minutes.
    #[cfg(not(miri))]
    #[test]
    fn a_dollar_under_cr_answers_the_match_limit_as_no_jit() {
        use cg_pcre2::options::{ANCHORED, NOTBOL};
        let subjects: [&[u8]; 9] = [
            b"xbc",
            b"ab\rc",
            b"ac",
            b"xab\rbc\r",
            b"bcd",
            b"abe",
            b"cde\rabe",
            b"abcdefghik",
            b"b\0bc\0",
        ];
        // Each pattern, and a subject whose call at offset 0 with no
        // options is `PCRE2_ERROR_MATCHLIMIT` at a match limit of 1.
        // `None` where no such call trips a limit of 1 here: a one-branch
        // group is charged only once #417 charges group entries, and a
        // pattern whose search the dense DFA takes with its prefilter
        // (`walks_prefiltered`) answers on the linear engine on both paths.
        let pins: [(&[u8], Option<&[u8]>); 17] = [
            (br"(*CR)(?m)\w+c$", Some(b"xbc")),
            (br"(*CR)(?m)(?:a|b)c$", None),
            (br"(*CR)(?m)c$|\w+x", Some(b"xbc")),
            (br"(*NUL)(?m)[a-e]+$", Some(b"xbc")),
            (br"(*CR)(?:a|b)c$|q", None),
            (br"(*CR)(a|b)c$", Some(b"xbc")),
            (br"(*CR)(\w+)$", None),
            (br"(*NUL)(a|b)c$", Some(b"xbc")),
            (br"(*CR)^(ab|cd)e$", Some(b"abe")),
            (br"(*CR)\A(a|b)c$", Some(b"bc")),
            (br"(*NUL)^(ab|cd)e$", Some(b"abe")),
            (br"(*CR)\A(\w+)$", None),
            (br"(*CR)(?:a|b)c$", None),
            (br"(*CR)\w+c$", Some(b"xbc")),
            (br"(*CR)[a-e]+$", None),
            (br"(*CR)^(?:ab|cd)e$", None),
            (
                br"(*CR)^(a)(b)(c)(d)(e)(f)(g)(h)(i|j)k$",
                Some(b"abcdefghik"),
            ),
        ];
        for (p, pin) in pins {
            let jc = compile(p);
            let nc = compile(p);
            // SAFETY: live code objects and a match context until the
            // frees below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(jc, JIT_COMPLETE), 0);
                // Enough calls for the code to be made and the entry decided.
                for _ in 0..32 {
                    for s in subjects {
                        let _ = run(pcre2_match_8, jc, s, 0, 0);
                        let _ = run(pcre2_jit_match_8, jc, s, 0, 0);
                    }
                }
                // No entry, kind 2, which takes only `PCRE2_ANCHORED` calls,
                // or kind 4, which has no code: not the find code (3, 5),
                // the start-anchored entry (1, 6) or the dense route (7).
                if !cfg!(miri) {
                    let r = crate::code::resolve(jc.cast_const()).unwrap();
                    let kind = cg_pcre2::linear::native::entry_state(r.regex()).0;
                    assert!(
                        matches!(kind, None | Some(2) | Some(4)),
                        "{:?}: entry kind {kind:?}",
                        String::from_utf8_lossy(p)
                    );
                }
                let mc = pcre2_match_context_create_8(ptr::null_mut());
                for ml in [1, 2, 10, cg_pcre2::defaults::MATCH_LIMIT] {
                    pcre2_set_match_limit_8(mc, ml);
                    for s in subjects {
                        for at in 0..=s.len() {
                            for opt in [0, ANCHORED, NOTBOL] {
                                let want = run_in(pcre2_match_8, nc, s, at, opt, mc);
                                // `pcre2_jit_match` drops `PCRE2_ANCHORED`, as
                                // upstream's ignores it.
                                let want_jit =
                                    run_in(pcre2_match_8, nc, s, at, opt & !ANCHORED, mc);
                                for (what, f, want) in [
                                    ("pcre2_match", pcre2_match_8 as MatchFn, &want),
                                    ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn, &want_jit),
                                ] {
                                    assert_eq!(
                                        &run_in(f, jc, s, at, opt, mc),
                                        want,
                                        "{what} {:?} on {:?} at {at}, options {opt:#x}, match limit {ml}",
                                        String::from_utf8_lossy(p),
                                        String::from_utf8_lossy(s),
                                    );
                                }
                            }
                        }
                    }
                }
                pcre2_set_match_limit_8(mc, 1);
                for code in [jc, nc] {
                    let Some(pin) = pin else { break };
                    assert_eq!(
                        run_in(pcre2_match_8, code, pin, 0, 0, mc).0,
                        cg_pcre2::codes::ERROR_MATCHLIMIT,
                        "{:?} on {:?} at a match limit of 1",
                        String::from_utf8_lossy(p),
                        String::from_utf8_lossy(pin),
                    );
                }
                pcre2_match_context_free_8(mc);
                pcre2_code_free_8(jc);
                pcre2_code_free_8(nc);
            }
        }
    }

    /// ABI-008, #1745: libpcre2 10.49's JIT lets `(?<=\R)` take the CR
    /// inside a CRLF (1..1, and 1..2 for `(?<=\R)\n`); its interpreter
    /// does not, and `pcre2_jit_match` answers as the interpreter.
    #[cfg(not(miri))]
    #[test]
    fn a_lookbehind_r_keeps_a_crlf_whole_under_the_jit() {
        let rows: [(&[u8], Outcome); 2] = [
            (br"(?<=\R)", (1, vec![2, 2])),
            (br"(?<=\R)\n", (cg_pcre2::codes::ERROR_NOMATCH, vec![])),
        ];
        for (p, want) in rows {
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for _ in 0..2 {
                    for (what, f) in [
                        ("pcre2_match", pcre2_match_8 as MatchFn),
                        ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
                    ] {
                        assert_eq!(
                            run(f, code, b"\r\n", 0, 0),
                            want,
                            "{what} {:?}",
                            String::from_utf8_lossy(p)
                        );
                    }
                }
                pcre2_code_free_8(code);
            }
        }
    }

    // BT-memo (#1725): a program with memo points takes native attempts
    // while memoization warms up, within the caps (`vm::bt::memo_cap`).
    // Memoization runs only with the match and depth limits at least
    // upstream's defaults (`memo::UPSTREAM_LIMIT`), which the hardened
    // profile's defaults are not (design 7): the warm-up rows run with
    // those limits set in a match context ([`upstream_mc`]), in either
    // profile, and the rows at the defaults state what each profile does.

    /// Whether this profile's default limits are below upstream's, so
    /// memoization is off at the defaults (the hardened profile).
    const LOWERED: bool = cg_pcre2::defaults::MATCH_LIMIT < cg_pcre2::vm::memo::UPSTREAM_LIMIT;

    /// A match context with the match and depth limits at upstream's
    /// defaults, under which memoization may run in either profile. The
    /// caller frees it.
    fn upstream_mc() -> *mut MatchContext {
        use crate::context::pcre2_set_depth_limit_8;
        use cg_pcre2::vm::memo::UPSTREAM_LIMIT;
        // SAFETY: a fresh context, set before any use.
        unsafe {
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            assert!(!mc.is_null());
            assert_eq!(pcre2_set_match_limit_8(mc, UPSTREAM_LIMIT), 0);
            assert_eq!(pcre2_set_depth_limit_8(mc, UPSTREAM_LIMIT), 0);
            mc
        }
    }

    /// [`run_in`] with room for 64 ovector pairs.
    fn run_wide(
        f: MatchFn,
        code: *mut Code,
        subject: &[u8],
        start: usize,
        options: u32,
    ) -> Outcome {
        run_wide_in(f, code, subject, start, options, ptr::null_mut())
    }

    /// [`run_wide`] with the match context `mc` (NULL for the defaults).
    fn run_wide_in(
        f: MatchFn,
        code: *mut Code,
        subject: &[u8],
        start: usize,
        options: u32,
        mc: *mut MatchContext,
    ) -> Outcome {
        // SAFETY: live code, a fresh match data block, a valid subject, and
        // a live match context or NULL.
        unsafe {
            let md = pcre2_match_data_create_8(64, ptr::null_mut());
            let rc = f(
                code,
                subject.as_ptr(),
                subject.len(),
                start,
                options,
                md,
                mc,
            );
            let pairs = usize::try_from(rc).unwrap_or(0);
            let ov = core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * pairs);
            let out = (rc, ov.to_vec());
            pcre2_match_data_free_8(md);
            out
        }
    }

    /// Whether `code`'s program has memo points, as the memoizing VM's
    /// test switch shows it: with memoization off (`memo::Mode::Off`), the
    /// attempts of a program with memo points are counted, over the
    /// subjects' starts without the JIT, at upstream's limits
    /// ([`upstream_mc`]). Leaves the switch as built.
    ///
    /// # Safety
    ///
    /// `code` is live.
    unsafe fn memo_points(code: *mut Code, subjects: &[Vec<u8>]) -> bool {
        use cg_pcre2::options::NO_JIT;
        use cg_pcre2::vm::memo::{Mode, set_mode, take_stats};
        let mc = upstream_mc();
        set_mode(Mode::Off);
        let _ = take_stats();
        for s in subjects {
            for at in 0..=s.len() {
                let _ = run_wide_in(pcre2_match_8, code, s, at, NO_JIT, mc);
            }
        }
        set_mode(Mode::Auto);
        // SAFETY: the context made above, freed once.
        unsafe { pcre2_match_context_free_8(mc) };
        take_stats().attempts > 0
    }

    /// Code made for a pattern after `pcre2_jit_compile` and two calls of
    /// each subject of `subs` that reach the VM.
    ///
    /// # Safety
    ///
    /// `code` is live.
    unsafe fn make_bt(code: *mut Code, subs: &[Vec<u8>]) -> Option<bool> {
        // SAFETY: the caller's live code.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for _ in 0..2 {
                for s in subs {
                    let _ = run(pcre2_match_8, code, s, 0, 0);
                }
            }
            crate::code::resolve(code.cast_const())
                .unwrap()
                .regex()
                .bt_native()
        }
    }

    /// Every program of upstream's testinput 1, 2, 4 and 5 (the options
    /// the census models) that has memo points and gets native code
    /// answers as without the JIT at every start of every subject of its
    /// block, through `pcre2_match` with the call's native attempts taken
    /// while memoization warms up (BT-memo): testinput1's 44 and
    /// testinput2's 6 programs memo points alone kept off native code,
    /// with the ones that have them beside another family native code
    /// takes.
    #[cfg(not(miri))]
    #[test]
    fn memo_programs_answer_as_the_vm_over_testinput() {
        use cg_pcre2::options::{CASELESS, DOTALL, EXTENDED, MULTILINE, NO_JIT, UCP, UTF};
        if !maps_linear() {
            return;
        }
        let (mut seen, mut programs, mut calls, mut matched) = (0usize, 0usize, 0usize, 0usize);
        let mut utf_programs = 0usize;
        let up = upstream_mc();
        let contexts: &[*mut MatchContext] = if LOWERED {
            &[up, ptr::null_mut()]
        } else {
            &[up]
        };
        let r0 = Regex::bt_runs();
        for file in [1, 2, 4, 5] {
            let tf = cg_pcre2_testdata::load(file).unwrap();
            'block: for block in &tf.blocks {
                let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                    continue;
                };
                let mut options = 0;
                for m in mods {
                    let bit = match m.name {
                        "caseless" => CASELESS,
                        "multiline" => MULTILINE,
                        "dotall" => DOTALL,
                        "extended" => EXTENDED,
                        "utf" => UTF,
                        "ucp" => UCP,
                        _ => continue 'block,
                    };
                    if m.off {
                        options &= !bit;
                    } else {
                        options |= bit;
                    }
                }
                let Ok(re) = Regex::new_tiered_up(pattern, &CompileOptions::with_options(options))
                else {
                    continue;
                };
                let utf = options & UTF != 0;
                let subjects: Vec<Vec<u8>> = block
                    .subjects
                    .iter()
                    .filter_map(|s| {
                        let line = s.parsed.as_ref().ok()?;
                        if !line.modifiers.is_empty() {
                            return None;
                        }
                        line.encode(utf).ok()
                    })
                    .chain(
                        // No testinput1 subject of the RFC 822 address
                        // pattern backtracks to a site above 253; this
                        // one pops each of sites 255 to 259, the nested
                        // comment's before the `>` (#2333).
                        (file == 1 && block.line == 683)
                            .then(|| br"A <a@b.c (x (y\zab\q) w\vc) x>".to_vec()),
                    )
                    .collect();
                let code = Code::raw_for_tests(re);
                // SAFETY: live code until the free below.
                unsafe {
                    if !memo_points(code, &subjects) {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    seen += 1;
                    if make_bt(code, &subjects) != Some(true) {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    programs += 1;
                    utf_programs += usize::from(utf);
                    // At upstream's limits (the warm-up), and in the
                    // hardened profile at its defaults too (memoization
                    // off, `exec_inner`'s native attempts).
                    for &mc in contexts {
                        for s in &subjects {
                            for at in 0..=s.len() {
                                if utf && at < s.len() && s[at] & 0xc0 == 0x80 {
                                    continue;
                                }
                                let want = run_wide_in(pcre2_match_8, code, s, at, NO_JIT, mc);
                                let got = run_wide_in(pcre2_match_8, code, s, at, 0, mc);
                                assert_eq!(
                                    got,
                                    want,
                                    "testinput{file}:{} {:?} on {:?} at {at} ({}): got = JIT, wanted = no JIT",
                                    block.line,
                                    String::from_utf8_lossy(pattern),
                                    String::from_utf8_lossy(s),
                                    if mc.is_null() {
                                        "defaults"
                                    } else {
                                        "upstream limits"
                                    }
                                );
                                calls += 1;
                                matched += usize::from(want.0 > 0);
                            }
                        }
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
        let runs = Regex::bt_runs() - r0;
        // SAFETY: the context made above, freed once.
        unsafe { pcre2_match_context_free_8(contexts[0]) };
        eprintln!(
            "memo programs: {seen}, {programs} with code ({utf_programs} UTF), {calls} calls, {matched} matched, {runs} native runs"
        );
        // The census's 44 and 6 (JIT1-bt-memo.md), and testinput5's
        // UTF `(\R)*(.)` through the wide view (JIT-NL-utf.md), and two
        // UTF `\X` repeats (JIT-UTF-xgrep.md, BT-X-rep-utf): a route
        // that takes fewer programs shrinks the evidence and fails here.
        // And testinput1's RFC 822 address pattern (line 683), whose 260
        // sites fit since a site id is below 0x400 (#2333).
        assert_eq!(programs, 54, "memo programs with code");
        assert_eq!(utf_programs, 3, "UTF memo programs with code");
        assert!(runs > 1000, "native runs: got = {runs}, wanted > 1000");
    }

    /// A stateless program (BT-stateless, #2196) with memo points gets no
    /// code: its code would serve only the native searches, which refuse
    /// memo points (BT-memo). So `pcre2_jit_compile` and the calls after
    /// it make none, no call runs native code, and every call answers as
    /// without the JIT, on the VM's routes as before. A stateless program
    /// with none gets code.
    #[cfg(not(miri))]
    #[test]
    fn a_stateless_memo_program_keeps_the_vm_routes() {
        use cg_pcre2::options::NO_JIT;
        let subs: Vec<Vec<u8>> = vec![
            b"aabcc".to_vec(),
            b"aac".to_vec(),
            b"ab".to_vec(),
            b"xyz".to_vec(),
            Vec::new(),
        ];
        for (p, made) in [
            (&br"a+b?c+(*FAIL)"[..], Some(false)),
            (br"(*NOTEMPTY)a*?b*?", Some(false)),
            (br"a++b", Some(true)),
        ] {
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe {
                let native = make_bt(code, &subs);
                if !maps_linear() {
                    pcre2_code_free_8(code);
                    return;
                }
                assert_eq!(
                    native,
                    made,
                    "{:?}: native code",
                    String::from_utf8_lossy(p)
                );
                let r0 = Regex::bt_runs();
                for f in [pcre2_match_8 as MatchFn, pcre2_jit_match_8] {
                    for s in &subs {
                        for at in 0..=s.len() {
                            let want = run(pcre2_match_8, code, s, at, NO_JIT);
                            assert_eq!(
                                run(f, code, s, at, 0),
                                want,
                                "{:?} on {:?} at {at}: got = JIT, wanted = no JIT",
                                String::from_utf8_lossy(p),
                                String::from_utf8_lossy(s)
                            );
                        }
                    }
                }
                if made == Some(false) {
                    assert_eq!(
                        Regex::bt_runs(),
                        r0,
                        "{:?}: no native run",
                        String::from_utf8_lossy(p)
                    );
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A memo program's native code takes the attempts of `pcre2_match`
    /// and `pcre2_jit_match` at upstream's limits, while memoization
    /// warms up (BT-memo), and in the hardened profile at its defaults,
    /// where memoization is off; never a native search or a lean call
    /// (the native searches refuse it), and answers as without the JIT.
    #[cfg(not(miri))]
    #[test]
    fn a_memo_program_s_code_takes_the_attempts() {
        use cg_pcre2::options::{NO_JIT, NO_START_OPTIMIZE};
        let rows: [(&[u8], &[&[u8]]); 5] = [
            (
                br"(?>a+|b+|c+)*c",
                &[b"aaabbbcc", b"ababab", b"xxc", b"cab", b"xac", b"xyabc"],
            ),
            (
                br"^(\w++|\s++)*$",
                &[b"now is the time", b"now is the time!", b""],
            ),
            (
                br#"\A(?:[^"]++|"(?:[^"]*+|"")*+")++"#,
                &[br#"NON QUOTED "QUOT""ED" AFTER "NOT MATCHED"#, b"plain"],
            ),
            (
                br"((?>[^()]+)|\([^()]*\))+",
                &[b"((abc(ade)ufh()()x", b"(abc)", b"((()))"],
            ),
            (
                br"(?=.*[A-Z])(?=.*[a-z])(?=.*\d).{8,}",
                &[b"Password1", b"password", b"Sh0rt", b"ALLUPPER99x"],
            ),
        ];
        // Without start optimizations a call's later attempts are the
        // warming-up search's next ones (`exec::attempt_warm`).
        for (p, subs) in rows {
            for (name, f, o) in [
                ("pcre2_match", pcre2_match_8 as MatchFn, 0),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn, 0),
                ("pcre2_match", pcre2_match_8 as MatchFn, NO_START_OPTIMIZE),
            ] {
                let pat = format!("{} ({o:#x})", String::from_utf8_lossy(p));
                let code = compile_with(p, o);
                // SAFETY: live code until the free below.
                unsafe {
                    let subjects: Vec<Vec<u8>> = subs.iter().map(|s| s.to_vec()).collect();
                    assert!(memo_points(code, &subjects), "{pat}: memo points");
                    let native = make_bt(code, &subjects);
                    if !maps_linear() {
                        pcre2_code_free_8(code);
                        continue;
                    }
                    assert_eq!(native, Some(true), "{pat}: native code");
                    // At upstream's limits (the warm-up's attempts), and in
                    // the hardened profile at its defaults too
                    // (memoization off: `exec_inner`'s attempts).
                    let up = upstream_mc();
                    let contexts: &[*mut MatchContext] = if LOWERED {
                        &[up, ptr::null_mut()]
                    } else {
                        &[up]
                    };
                    for &mc in contexts {
                        let at_limits = if mc.is_null() {
                            "defaults"
                        } else {
                            "upstream limits"
                        };
                        let (r0, s0, l0) = (
                            Regex::bt_runs(),
                            Regex::bt_search_runs(),
                            Regex::bt_leans().0,
                        );
                        for s in subs {
                            for at in 0..=s.len() {
                                let want = run_wide_in(pcre2_match_8, code, s, at, NO_JIT, mc);
                                assert_eq!(
                                    run_wide_in(f, code, s, at, 0, mc),
                                    want,
                                    "{pat}, {name} on {:?} at {at} ({at_limits}): got = JIT, wanted = no JIT",
                                    String::from_utf8_lossy(s)
                                );
                            }
                        }
                        let runs = Regex::bt_runs() - r0;
                        let searches = Regex::bt_search_runs() - s0;
                        let leans = Regex::bt_leans().0 - l0;
                        assert!(
                            runs >= 1,
                            "{pat}, {name} ({at_limits}): native attempts: got = {runs}, wanted >= 1"
                        );
                        assert_eq!(searches, 0, "{pat}, {name} ({at_limits}): native searches");
                        assert_eq!(leans, 0, "{pat}, {name} ({at_limits}): lean calls");
                    }
                    pcre2_match_context_free_8(up);
                    pcre2_code_free_8(code);
                }
            }
        }
    }

    /// A memo program's native attempts keep the VM's limits: under
    /// lowered match, depth and heap limits (below upstream's defaults,
    /// so memoization is off for the call and `exec_inner`'s native
    /// attempt takes the whole credit), `pcre2_match` and
    /// `pcre2_jit_match` answer as with `PCRE2_NO_JIT`, limit errors
    /// included, and native attempts run where no limit is reached.
    #[cfg(not(miri))]
    #[test]
    fn a_memo_program_s_code_keeps_the_vm_s_limits() {
        let pats: [(&[u8], u32, u32); 4] = [
            (br"(?>a+|b+|c+)*c", 0, 0),
            (br"^(\w++|\s++)*$", 0, 0),
            (br"((?>[^()]+)|\([^()]*\))+", 0, 0),
            (br"(?>a+|b+)*c", 0, 0),
        ];
        let mut subjects: Vec<Vec<u8>> = Vec::new();
        for n in [3, 12, 40] {
            subjects.push(format!("{}c", "ab".repeat(n)).into_bytes());
            subjects.push("ab".repeat(n).into_bytes());
            subjects.push(format!("{} {}!", "w".repeat(n), "x".repeat(n)).into_bytes());
            subjects.push(format!("(({}(x)", "a".repeat(n)).into_bytes());
        }
        let (calls, limits, native) = keeps_the_vm_s_limits(&pats, &subjects);
        let limited: usize = limits.iter().sum();
        eprintln!("memo limits: {calls} calls, {limited} limit errors, {native} native attempts");
        assert!(limited > 100, "limit errors: got = {limited}, wanted > 100");
    }

    /// The caps bound a memo program's native work (BT-memo,
    /// `vm::bt::memo_cap`, neither of which grows with the subject), at
    /// upstream's limits: with no start optimization (so every start is an
    /// attempt) the answers are the VM's, and the time grows linearly with
    /// the subject, not with its square.
    ///
    /// On `(?>a+|b+)*c`: over `ab` repeated, with or without a final `c`,
    /// the call's first attempt outgrows its cap: it bails, and the call
    /// takes no native attempt after it. Over segments of `ab` x 50 ended
    /// by `x` the first attempt answers within its cap, and the second,
    /// which costs more than a later attempt's cap, bails: two native
    /// runs. Over `x` repeated every attempt answers within its cap.
    ///
    /// On `(a+)+b|x` (with `CG_PCRE2_EXTRA_NO_LINEAR`, so the VM and not
    /// the linear tier has it): a short blow-up (`a` x 28) ahead of a long tail of
    /// `y`: the first attempt bails at its cap, whatever the tail's length,
    /// and the VM takes the rest of the call: one native run.
    ///
    /// In the hardened profile at its defaults memoization is off, and
    /// every start of `(?>a+|b+)*c` is a native attempt with the whole
    /// credit (`exec_inner`), answering as the VM.
    #[cfg(not(miri))]
    #[test]
    fn a_memo_program_s_native_work_is_capped_per_call() {
        use cg_pcre2::options::{NO_JIT, NO_START_OPTIMIZE};
        let code = compile_with(br"(?>a+|b+)*c", NO_START_OPTIMIZE);
        let blow = compile_extra(
            br"(a+)+b|x",
            NO_START_OPTIMIZE,
            cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
        );
        let mc = upstream_mc();
        // SAFETY: live code and context until the frees below.
        unsafe {
            let native = make_bt(code, &[b"abab".to_vec()]);
            let native_blow = make_bt(blow, &[b"aab".to_vec()]);
            if !maps_linear() {
                pcre2_code_free_8(code);
                pcre2_code_free_8(blow);
                pcre2_match_context_free_8(mc);
                return;
            }
            assert_eq!(native, Some(true), "native code");
            assert_eq!(native_blow, Some(true), "(a+)+b|x: native code");
            let mut times = Vec::new();
            for n in [1_000usize, 10_000, 100_000] {
                for (k, s) in [
                    "ab".repeat(n).into_bytes(),
                    format!("{}c", "ab".repeat(n)).into_bytes(),
                    "x".repeat(2 * n).into_bytes(),
                    format!("{}x", "ab".repeat(50)).repeat(n / 50).into_bytes(),
                    format!("{}{}", "a".repeat(28), "y".repeat(2 * n)).into_bytes(),
                ]
                .into_iter()
                .enumerate()
                {
                    let c = if k == 4 { blow } else { code };
                    let want = run_wide_in(pcre2_match_8, c, &s, 0, NO_JIT, mc);
                    let r0 = Regex::bt_runs();
                    let t0 = std::time::Instant::now();
                    let got = run_wide_in(pcre2_match_8, c, &s, 0, 0, mc);
                    let dt = t0.elapsed();
                    let runs = Regex::bt_runs() - r0;
                    assert_eq!(got, want, "n = {n}, row {k}: got = JIT, wanted = no JIT");
                    eprintln!("n = {n}, row {k}: {runs} native runs, {dt:?}, rc {}", got.0);
                    match k {
                        0 => assert_eq!(runs, 1, "n = {n}: native runs after a bail at the cap"),
                        1 => assert_eq!(runs, 1, "n = {n}: native runs of a match past the cap"),
                        2 => assert_eq!(runs as usize, 2 * n + 1, "n = {n}: cheap attempts"),
                        3 => assert_eq!(runs, 2, "n = {n}: native runs past a later cap"),
                        _ => {
                            assert_eq!(runs, 1, "n = {n}: native runs of a blow-up ahead of a tail")
                        }
                    }
                    times.push(dt);
                }
            }
            // Linear, with room for noise: ten times the subject takes
            // well under a hundred times the time.
            let t4: std::time::Duration = times[5..10].iter().sum();
            let t5: std::time::Duration = times[10..15].iter().sum();
            assert!(
                t5 < t4 * 40 + std::time::Duration::from_millis(200),
                "10^5 against 10^4: {t5:?} against {t4:?}"
            );
            if LOWERED {
                // The hardened profile at its defaults: memoization off,
                // a native attempt at every start.
                for (k, s) in [
                    "ab".repeat(300).into_bytes(),
                    format!("{}c", "ab".repeat(300)).into_bytes(),
                    "x".repeat(600).into_bytes(),
                ]
                .into_iter()
                .enumerate()
                {
                    let want = run_wide(pcre2_match_8, code, &s, 0, NO_JIT);
                    let r0 = Regex::bt_runs();
                    let got = run_wide(pcre2_match_8, code, &s, 0, 0);
                    let runs = Regex::bt_runs() - r0;
                    assert_eq!(got, want, "defaults, row {k}: got = JIT, wanted = no JIT");
                    let starts = if got.0 > 0 { 1 } else { s.len() + 1 };
                    assert_eq!(runs as usize, starts, "defaults, row {k}: native runs");
                }
            }
            pcre2_code_free_8(code);
            pcre2_code_free_8(blow);
            pcre2_match_context_free_8(mc);
        }
    }

    /// A find-all loop (`pcre2_match` from each match's end, as `grep -o`
    /// or `preg_match_all` make it) over short blow-ups each followed by a
    /// match, at upstream's limits, takes time linear in the subject: each
    /// call's first native attempt bails at a cap that does not grow with
    /// the rest of the subject (`vm::bt::memo_cap`), so a call costs a
    /// bounded native run and then the VM's own warm-up, as without the
    /// JIT. The loops answer as with `PCRE2_NO_JIT`, with one native run
    /// per call, at two sizes eight times apart and with a 200,000-unit
    /// tail, and the credit those runs were granted (`Regex::bt_memo_credit`)
    /// is the same at every call: linear in the calls, whatever follows.
    #[cfg(not(miri))]
    #[test]
    fn a_memo_program_s_find_all_loop_is_linear() {
        use cg_pcre2::options::{CG_PCRE2_EXTRA_NO_LINEAR, NO_JIT};
        // (pattern, extra options, segment): `(a+)+b|x` reaches the VM
        // only without the linear tier; the atomic group takes the second
        // there by default.
        let rows: [(&[u8], u32, String); 2] = [
            (
                br"(a+)+b|x",
                CG_PCRE2_EXTRA_NO_LINEAR,
                format!("{}x", "a".repeat(28)),
            ),
            (br"(?>q?)(?:a|aa)*b|c", 0, format!("{}c", "a".repeat(40))),
        ];
        let mc = upstream_mc();
        // The loop's matches, ovectors and calls, its native runs and the
        // credit its native attempts were granted.
        let find_all = |code: *mut Code, s: &[u8], options: u32| {
            let mut out = Vec::new();
            let mut at = 0;
            let r0 = Regex::bt_runs();
            let c0 = Regex::bt_memo_credit();
            while at <= s.len() {
                let o = run_wide_in(pcre2_match_8, code, s, at, options, mc);
                if o.0 < 0 {
                    out.push(o);
                    break;
                }
                at = if o.1[1] > o.1[0] { o.1[1] } else { o.1[1] + 1 };
                out.push(o);
            }
            (out, Regex::bt_runs() - r0, Regex::bt_memo_credit() - c0)
        };
        for (p, extra, unit) in rows {
            let pat = String::from_utf8_lossy(p);
            let code = compile_extra(p, 0, extra);
            // SAFETY: live code until the free below.
            unsafe {
                let native = make_bt(code, &[unit.clone().into_bytes()]);
                if !maps_linear() {
                    pcre2_code_free_8(code);
                    continue;
                }
                assert_eq!(native, Some(true), "{pat}: native code");
                // The credit one call's native attempt was granted, the
                // same at every call and every size.
                let mut per_call = None;
                // (segments, units of `y` after them): no start is
                // possible in the tail, which the VM skips.
                for (reps, tail) in [(100usize, 0usize), (800, 0), (100, 200_000)] {
                    let s = format!("{}{}", unit.repeat(reps), "y".repeat(tail)).into_bytes();
                    let (want, _, _) = find_all(code, &s, NO_JIT);
                    let t0 = std::time::Instant::now();
                    let (got, runs, credit) = find_all(code, &s, 0);
                    let dt = t0.elapsed();
                    let row = format!("{pat} x {reps} + {tail}");
                    assert_eq!(got, want, "{row}: got = JIT, wanted = no JIT");
                    assert_eq!(got.len(), reps + 1, "{row}: calls");
                    // Timings are for the reader only; the asserts below
                    // count credit, which no load on the machine moves.
                    eprintln!(
                        "{row}: {} calls, {runs} native runs, {credit} credit, {dt:?}",
                        got.len()
                    );
                    // One native run per call that starts at a blow-up:
                    // the first attempt bails at its cap and turns the
                    // call's native attempts off.
                    assert_eq!(runs as usize, reps, "{row}: native runs");
                    // Each of those runs was granted the same fixed first
                    // cap (`memo_cap(true, size)`: WARM_UP plus 16 times
                    // the size): linear in the calls, and not grown by the
                    // segments after the call's start or the 200,000-unit
                    // tail (a cap measured to the subject's end grants
                    // about size x 200,000 at each call here).
                    let per = *per_call.get_or_insert(credit / reps as u64);
                    assert!(per > 1000, "{row}: credit per call {per}, under WARM_UP");
                    assert_eq!(
                        credit,
                        per * reps as u64,
                        "{row}: credit, linear in the calls"
                    );
                }
                pcre2_code_free_8(code);
            }
        }
        // SAFETY: the context made above, freed once.
        unsafe { pcre2_match_context_free_8(mc) };
    }

    /// A UTF memo program's native code (BT-memo with the bail class,
    /// BT-U) answers as without the JIT on subjects with a unit at or
    /// above 0x80 before and inside the loop, at every start, through
    /// `pcre2_match` and `pcre2_jit_match`, at upstream's limits and at
    /// the defaults. `(a+|b+)*c` reaches the VM only without the linear
    /// tier. A UTF program gets code only when it is plain
    /// (`vm::bt::bt_covered`), so `(?>a+|b+)*c` with UTF gets none.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_memo_program_answers_as_the_vm() {
        use cg_pcre2::options::{CG_PCRE2_EXTRA_NO_LINEAR, NO_JIT, UTF};
        let subjects: [&[u8]; 5] = [
            "abab\u{e9}c".as_bytes(),
            "\u{e9}ababc".as_bytes(),
            "ab\u{e9}abc".as_bytes(),
            b"ababc",
            "aa\u{e9}bb\u{e9}".as_bytes(),
        ];
        let rows: [(&[u8], u32); 1] = [(br"(a+|b+)*c", CG_PCRE2_EXTRA_NO_LINEAR)];
        let mc = upstream_mc();
        for (p, extra) in rows {
            let pat = String::from_utf8_lossy(p);
            let code = compile_extra(p, UTF, extra);
            // SAFETY: live code and context until the frees below.
            unsafe {
                let subs: Vec<Vec<u8>> = subjects.iter().map(|s| s.to_vec()).collect();
                assert!(memo_points(code, &subs), "{pat}: memo points");
                let native = make_bt(code, &subs);
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                }
                let r0 = Regex::bt_runs();
                for m in [mc, ptr::null_mut()] {
                    for s in subjects {
                        for at in 0..=s.len() {
                            if at < s.len() && s[at] & 0xc0 == 0x80 {
                                continue;
                            }
                            let want = run_wide_in(pcre2_match_8, code, s, at, NO_JIT, m);
                            for f in [pcre2_match_8 as MatchFn, pcre2_jit_match_8 as MatchFn] {
                                assert_eq!(
                                    run_wide_in(f, code, s, at, 0, m),
                                    want,
                                    "{pat} on {:?} at {at}: got = JIT, wanted = no JIT",
                                    String::from_utf8_lossy(s)
                                );
                            }
                        }
                    }
                }
                let runs = Regex::bt_runs() - r0;
                eprintln!("{pat} utf: native code {native:?}, {runs} native runs");
                if maps_linear() {
                    assert!(runs > 0, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
        // SAFETY: the context made above, freed once.
        unsafe { pcre2_match_context_free_8(mc) };
    }

    /// Under partial matching a memo program's attempts stay on the VM
    /// (memoization off, and `vm::bt::attempt_in` refuses every partial
    /// call before code runs), as on main: no native run, and the answers
    /// of `PCRE2_NO_JIT`, partial matches included, with `PCRE2_PARTIAL_SOFT`
    /// and `PCRE2_PARTIAL_HARD`, at upstream's limits and at the defaults.
    #[cfg(not(miri))]
    #[test]
    fn a_memo_program_s_partial_calls_stay_on_the_vm() {
        use cg_pcre2::options::{NO_JIT, PARTIAL_HARD, PARTIAL_SOFT};
        let subjects: [&[u8]; 4] = [b"aabbcc", b"ababab", b"xxab", b"cab"];
        let code = compile_with(br"(?>a+|b+|c+)*c", 0);
        let mc = upstream_mc();
        // SAFETY: live code and context until the frees below.
        unsafe {
            let subs: Vec<Vec<u8>> = subjects.iter().map(|s| s.to_vec()).collect();
            assert!(memo_points(code, &subs), "memo points");
            let native = make_bt(code, &subs);
            if maps_linear() {
                assert_eq!(native, Some(true), "native code");
            }
            let (r0, mut partials) = (Regex::bt_runs(), 0usize);
            for m in [mc, ptr::null_mut()] {
                for p in [PARTIAL_SOFT, PARTIAL_HARD] {
                    for s in subjects {
                        for at in 0..=s.len() {
                            let want = run_wide_in(pcre2_match_8, code, s, at, p | NO_JIT, m);
                            assert_eq!(
                                run_wide_in(pcre2_match_8, code, s, at, p, m),
                                want,
                                "{:?} at {at} ({p:#x}): got = JIT, wanted = no JIT",
                                String::from_utf8_lossy(s)
                            );
                            partials += usize::from(want.0 == codes::ERROR_PARTIAL);
                        }
                    }
                }
            }
            assert!(partials > 0, "partial matches");
            assert_eq!(
                Regex::bt_runs() - r0,
                0,
                "native runs under partial matching"
            );
            pcre2_code_free_8(code);
            pcre2_match_context_free_8(mc);
        }
    }

    /// A caseless backreference under UCP outside UTF mode gets native
    /// code (BT-ref-iu, #2035), its units compared through a fold table
    /// of Unicode caseless equality, and answers as without the JIT at
    /// every start: Latin-1 letters the default tables do not fold
    /// (`\xc1` and `\xe1`), units whose partners are all above 255
    /// (`\xb5`, `\xff`, `\xdf`), and `K`/`k`, `S`/`s`.
    #[cfg(not(miri))]
    #[test]
    fn a_ucp_caseless_backreference_runs_native_code() {
        use cg_pcre2::options::{CASELESS, NO_JIT, UCP};
        let subs: [&[u8]; 8] = [
            b"\xc1\xe1 \xe1\xc1 \xc1\xc1",
            b"\xc5\xe5\xe5\xc5",
            b"\xb5\xb5 \xb5\xcc",
            b"\xff\xff \xff\x9f",
            b"\xdf\xdf \xdfs",
            b"kK Kk sS Ss",
            b"\xd7\xf7\xe0\xc0",
            b"",
        ];
        for p in [&br"(\xc1)\1"[..], br"(.)\1", br"(\w+)\s+\1", br"^(.+)\1"] {
            let pat = String::from_utf8_lossy(p);
            let code = compile_with(p, UCP | CASELESS);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A positive group lookaround beside or around a non-atomic one
    /// outside UTF mode gets native code (#2137) through the shipped route
    /// (`pcre2_jit_compile`, `vm::bt::make`), and its code runs: a group
    /// lookahead after a non-atomic one, one whose body holds a non-atomic
    /// one (its `LookEnd` over a closed span), and one inside an open
    /// non-atomic body with a choice below its mark. Each answers as
    /// without the JIT from every start. A negative group lookaround
    /// beside one stays on the VM and answers the same.
    #[cfg(not(miri))]
    #[test]
    fn a_group_lookaround_beside_a_non_atomic_one_runs_native_code() {
        use cg_pcre2::options::NO_JIT;
        let subs: [&[u8]; 8] = [
            b"abc", b"ac", b"abac", b"aba", b"abab", b"b", b"xabcab", b"",
        ];
        for (p, native_expected) in [
            (&br"(*napla:(a|ab))(?=\w\w)\1c"[..], true),
            (br"(?=(*napla:(a|ab))a.)\1c", true),
            (br"(*napla:(a|ab)(?=(\w)))\1\2$", true),
            (br"(*napla:(a|ab))(?!\w\w)\1", false),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    if native_expected {
                        assert_eq!(native, Some(true), "{pat}: native code");
                        assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                    } else {
                        assert_ne!(native, Some(true), "{pat}: stays on the VM");
                    }
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// An `(*ACCEPT)` in an atomic group inside a non-atomic lookaround
    /// gets native code (BT-napl-accept, #2267), whose run bails when the
    /// verb runs (the scan to the lookaround's mark stops at the atomic
    /// group's), and the dispatcher answers on the VM (JS8, #2276): through
    /// `pcre2_match` and `pcre2_jit_match`, each answers as without the JIT
    /// from every start, whole ovector compared, the calls that reach the
    /// verb bail, and the answers from offset 0 are libpcre2-8 10.49's
    /// (its interpreter and its JIT agree).
    #[cfg(not(miri))]
    #[test]
    fn an_accept_in_an_atomic_group_in_a_non_atomic_lookaround_bails_to_the_vm() {
        use cg_pcre2::options::NO_JIT;
        let subs: [&[u8]; 9] = [
            b"ab", b"aab", b"", b"b", b"xab", b"aa", b"abab", b"zzz", b"aba",
        ];
        let pats: [&[u8]; 2] = [
            br"(*napla:(?>a(*ACCEPT))b)",
            br"(*napla:(?>(.)(*ACCEPT))zz)\1.",
        ];
        // libpcre2-8 10.49's answers from offset 0, per subject above.
        let m0 = |s: usize| (1, vec![s, s]);
        let m1 = |s: usize| (2, vec![s, s + 2, s, s + 1]);
        let none = (codes::ERROR_NOMATCH, Vec::new());
        let upstream: [[Outcome; 9]; 2] = [
            [
                m0(0),
                m0(0),
                none.clone(),
                none.clone(),
                m0(1),
                m0(0),
                m0(0),
                none.clone(),
                m0(0),
            ],
            [
                m1(0),
                m1(0),
                none.clone(),
                none.clone(),
                m1(0),
                m1(0),
                m1(0),
                m1(0),
                m1(0),
            ],
        ];
        for (pi, p) in pats.iter().enumerate() {
            let pat = String::from_utf8_lossy(p);
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                for (name, f) in [
                    ("pcre2_match", pcre2_match_8 as MatchFn),
                    ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
                ] {
                    // The code made (the second call after the compile).
                    for _ in 0..2 {
                        let _ = run(f, code, b"", 0, 0);
                    }
                    for (si, s) in subs.iter().enumerate() {
                        let (r0, b0) = (Regex::bt_runs(), Regex::bt_bails());
                        for start in 0..=s.len() {
                            let want = run(pcre2_match_8, code, s, start, NO_JIT);
                            let got = run(f, code, s, start, 0);
                            let at = String::from_utf8_lossy(s);
                            assert_eq!(got, want, "{pat}, {name}, {at:?}@{start}: JIT = no JIT");
                            if start == 0 {
                                assert_eq!(got, upstream[pi][si], "{pat}, {name}, {at:?}: 10.49");
                            }
                        }
                        let (ran, bailed) = (Regex::bt_runs() - r0, Regex::bt_bails() - b0);
                        if maps_linear() {
                            // A subject with a unit the atomic group takes
                            // reaches the verb: native code runs and bails.
                            let reaches = if pi == 0 {
                                s.contains(&b'a')
                            } else {
                                !s.is_empty()
                            };
                            if reaches {
                                assert!(ran >= 1, "{pat}, {name}, {s:?}: no native run");
                                assert!(bailed >= 1, "{pat}, {name}, {s:?}: no bail");
                            } else {
                                assert_eq!(bailed, 0, "{pat}, {name}, {s:?}: a bail");
                            }
                        }
                    }
                }
                if maps_linear() {
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    assert_eq!(native, Some(true), "{pat}: native code");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A one-step lookahead in or after a scan_substring body outside UTF
    /// mode gets native code (#2047, #2119) through the shipped route
    /// (`pcre2_jit_compile`, `vm::bt::make`), and its code runs: a
    /// lookahead and a negative one in the body, which the cut end
    /// answers (`ab`: the view ends after `a`), and one after the
    /// restore, which the attempt's end answers (`abc`). Each answers as
    /// without the JIT from every start. Since #2108 a one-step
    /// lookbehind in a body gets native code too, positive and negative,
    /// among them ones at the scanned group's start that read the units
    /// before it (rows whose answers were checked against libpcre2 10.49
    /// at 8, 16 and 32 bits, each with a match and a no-match).
    #[cfg(not(miri))]
    #[test]
    fn a_lookahead_in_a_scanned_group_runs_native_code() {
        use cg_pcre2::options::NO_JIT;
        let subs: [&[u8]; 15] = [
            b"ab", b"abc", b"aab", b"abab", b"a", b"b", b"aabc", b"ba", b"", b"ABC", b"XBC", b"xa",
            b"ya", b"cbc", b"aa",
        ];
        for (p, native_expected) in [
            (&br"(a)(*scs:(1)(?=ab))b"[..], true),
            (br"(a)(*scs:(1)(?!ab))b", true),
            (br"(a)(*scs:(1)a)(?=bc)", true),
            (br"(a)(*scs:(1)(?<=a))", true),
            (br"(BC)(*scs:(1)(?<=A)BC)", true),
            (br"(BC)(*scs:(1)(?<!A)B)", true),
            (br"(x)(a)(*scs:(2)(?<=x)a)", true),
            (br"(b)(*scs:(1)(?<!a)b)c", true),
            (br"(a+)(*scs:(1)(?<=a)a)", true),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    if native_expected {
                        assert_eq!(native, Some(true), "{pat}: native code");
                        assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                    } else {
                        assert_ne!(native, Some(true), "{pat}: stays on the VM");
                    }
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// An unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` in or after a
    /// scan_substring body outside UTF mode gets native code (#2122)
    /// through the shipped route (`pcre2_jit_compile`, `vm::bt::make`,
    /// the driver's verb outcome), and its code runs: a `(*SKIP)` in a
    /// body whose position is past the start, a `(*COMMIT)` and a
    /// `(*PRUNE)` backtracked onto in a body, a `(*SKIP)` after the
    /// restore, a verb beside a backreference in the same body (#2097),
    /// and one beside a one-step lookahead in the body and a condition
    /// after the group (#2047). Each answers as without the JIT from
    /// every start.
    #[cfg(not(miri))]
    #[test]
    fn a_verb_in_a_scanned_group_runs_native_code() {
        use cg_pcre2::options::NO_JIT;
        let subs: [&[u8]; 14] = [
            b"ab#aaabc",
            b"ab#aabx",
            b"x#aab",
            b"x#abc",
            b"abcb",
            b"cab",
            b"aaac",
            b"aac",
            b"aaab",
            b"aab",
            b"abc",
            b"abd",
            b"a",
            b"",
        ];
        for p in [
            &br"(\w+)#(*scs:(1)a+(*SKIP)b)c"[..],
            br"(\w+)#(*scs:(1)a(*COMMIT)x|ab)",
            br"([a-c]+)(*scs:(1)(*PRUNE)b|.)\w",
            br"(a+)(*scs:(1)a)(*SKIP)c",
            br"(a)(a+)(*scs:(2)a(*COMMIT)\1)b|.",
            br"(a+)(*scs:(1)(?=a)a(*PRUNE)b|a)(?(1)c|d)",
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// Conditions and counted groups beside a scan_substring outside UTF
    /// mode get native code (#2047) through the shipped route
    /// (`pcre2_jit_compile`, `vm::bt::make`), and its code runs. A
    /// condition after an optional and after a counted scanned group
    /// (testinput2's two), a counted group around one, a condition after
    /// a body whose first alternative set the capture, and a condition on
    /// a duplicated name's groups (`GroupList`) answer as without the JIT
    /// from every start.
    #[cfg(not(miri))]
    #[test]
    fn a_condition_after_a_scanned_group_runs_native_code() {
        use cg_pcre2::options::NO_JIT;
        let subs: [&[u8]; 12] = [
            b"abcxyz##!",
            b"abcxyz##:",
            b"abc##! xyz##:",
            b"a##:",
            b"ab;y b;n a;y",
            b"a;n ba;yn",
            b"a#n a#y b#n",
            b"aaa! aaa: aa!",
            b"ab! b!",
            b"c: c! ac:",
            b"ac",
            b"",
        ];
        for p in [
            &br"([a-z]++)##(*scs:(1)(abc))??(?(2)!|:)"[..],
            br"([a-z]++)##(*scs:(1)(abc)|xyz){8}(?(2)!|:)",
            br"(\w+);(?:(*scs:(1)(a)|b)){1,3}?(?(2)y|n)",
            br"(\w+)#(*scs:(1)(a)|\w)(?(2)y|n)",
            br"(\w+)(*scs:(1)(?:a){2,3}(a)?)(?(2)!|:)",
            br"(?J)(?<n>a)?(\w+)(*scs:(2)(?<n>b)?\w)(?(<n>)!|:)",
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                let native = crate::code::resolve(code.cast_const())
                    .unwrap()
                    .regex()
                    .bt_native();
                if maps_linear() {
                    assert_eq!(native, Some(true), "{pat}: native code");
                    assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// Case-sensitive backreferences in and after a scan_substring body
    /// get native code (#2097) through the shipped route
    /// (`pcre2_jit_compile`, `vm::bt::make`), and its code runs: a
    /// reference to a group that ends past the scanned group's end bails
    /// at that view and the VM answers (`(a)(a)(*scs:(1)\2)` on `aa`,
    /// 0..2), one inside the view answers natively, and one after the
    /// body answers too; each answers as without the JIT from every start.
    #[cfg(not(miri))]
    #[test]
    fn a_reference_in_a_scanned_group_runs_native_code() {
        use cg_pcre2::options::NO_JIT;
        let subs: [&[u8]; 9] = [
            b"aa", b"a", b"aaa", b"ab", b"abab", b"aaaa", b"abc#", b"bz", b"",
        ];
        for (p, pinned) in [
            (&br"(a)(a)(*scs:(1)\2)"[..], Some((&b"aa"[..], None))),
            (
                br"(ab)(*scs:(1)\1)",
                Some((&b"ab"[..], Some(vec![0, 2, 0, 2]))),
            ),
            (br"(a+)(*scs:(1)\1)(a)\2", None),
        ] {
            let pat = String::from_utf8_lossy(p);
            let code = compile(p);
            // SAFETY: live code until the free below.
            unsafe {
                assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                let mut want = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                    }
                }
                let r0 = Regex::bt_runs();
                let mut got = Vec::new();
                for s in &subs {
                    for start in 0..=s.len() {
                        got.push(run(pcre2_jit_match_8, code, s, start, 0));
                    }
                }
                assert_eq!(got, want, "{pat}: JIT = no JIT");
                if p == br"(a)(a)(*scs:(1)\2)" {
                    assert_eq!(
                        run(pcre2_jit_match_8, code, b"aa", 0, 0),
                        (3, vec![0, 2, 0, 1, 1, 2]),
                        "{pat}: on aa"
                    );
                }
                let rc = crate::code::resolve(code.cast_const()).unwrap();
                let re = rc.regex();
                if maps_linear() {
                    assert_eq!(re.bt_native(), Some(true), "{pat}: native code");
                    assert!(Regex::bt_runs() > r0, "{pat}: native runs");
                    // The native attempt at 0: a bail (`None`) or the match.
                    if let Some((s, ans)) = pinned {
                        assert_eq!(
                            re.bt_attempt(s, 0, 10_000_000),
                            ans.map(Some),
                            "{pat}: the native attempt"
                        );
                    }
                }
                pcre2_code_free_8(code);
            }
        }
    }

    /// A UTF program with a `.` lookahead, `(?=.)` or `(?!.)`, gets native
    /// code (BT-look1-dot, #2377) and answers as without the JIT at every
    /// start, through `pcre2_match` and `pcre2_jit_match`: subjects put a
    /// 1-, 2-, 3- and 4-unit character, a CR LF, a lone CR and the end at
    /// the lookahead's position, with DOTALL and without, under `(*CR)`,
    /// `(*CRLF)` and `(*ANYCRLF)` too; under `PCRE2_MATCH_INVALID_UTF`
    /// malformed sequences there as well. Other widths have no
    /// backtracking code (`Regex::bt_native`), so their calls are the
    /// matcher's on both sides.
    #[cfg(not(miri))]
    #[test]
    fn a_utf_dot_lookahead_runs_native_code() {
        use cg_pcre2::options::{MATCH_INVALID_UTF, NO_JIT, UTF};
        let valid: [&[u8]; 8] = [
            b"ab a",
            "a\u{e9} b\u{20ac} c\u{1f600}".as_bytes(),
            b"a\r\nb a\rb",
            b"a\nb a",
            "\u{e9}a\u{e9}".as_bytes(),
            b"\r\n",
            b"a",
            b"",
        ];
        let invalid: [&[u8]; 4] = [b"a\xff b\x80", b"a\xc3", b"\xe2\x82a", b"\xf0\x9f\x98a"];
        // Whether the program gets native code: a `.` lookahead without
        // DOTALL under a newline convention of two units (`(*CRLF)`,
        // `(*ANYCRLF)`) has none (its body would read the unit after the
        // position), so its calls are the matcher's, with the same
        // answers; with DOTALL it has code there too (`btsim::item_ok`).
        for (p, made) in [
            (&br"(a)(?!.)"[..], true),
            (br"(?=.)(\w)", true),
            (br"(\w)(?=.)", true),
            (br"(?s)(a)(?!.)", true),
            (br"(?s)(?=.)(.)", true),
            (br"(*CR)(\w)(?!.)", true),
            (br"(*ANYCRLF)(a)(?=b)", true),
            (br"(*ANYCRLF)(\w)(?!.)", false),
            (br"(*ANYCRLF)(a|b)(?=.)", false),
            (br"(*CRLF)(\w)(?!.)", false),
            (br"(*CRLF)(?s)(\w)(?!.)", true),
            (br"(*ANYCRLF)(?s)(a|b)(?=.)", true),
        ] {
            let pat = String::from_utf8_lossy(p);
            for (options, bad) in [(UTF, false), (UTF | MATCH_INVALID_UTF, true)] {
                let code = compile_with(p, options);
                // SAFETY: live code until the free below.
                unsafe {
                    assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
                    let subs: Vec<&[u8]> = if bad {
                        valid.iter().chain(invalid.iter()).copied().collect()
                    } else {
                        valid.to_vec()
                    };
                    // Character starts under UTF; every start under
                    // `PCRE2_MATCH_INVALID_UTF`.
                    let starts = |s: &[u8]| -> Vec<usize> {
                        (0..=s.len())
                            .filter(|&at| bad || at == s.len() || s[at] & 0xc0 != 0x80)
                            .collect()
                    };
                    let mut want = Vec::new();
                    for s in &subs {
                        for start in starts(s) {
                            want.push(run(pcre2_match_8, code, s, start, NO_JIT));
                        }
                    }
                    let r0 = Regex::bt_runs();
                    let mut got = Vec::new();
                    let mut jit = Vec::new();
                    for s in &subs {
                        for start in starts(s) {
                            got.push(run(pcre2_match_8, code, s, start, 0));
                            jit.push(run(pcre2_jit_match_8, code, s, start, 0));
                        }
                    }
                    assert_eq!(got, want, "{pat} ({options:#x}): pcre2_match = no JIT");
                    assert_eq!(jit, want, "{pat} ({options:#x}): pcre2_jit_match = no JIT");
                    let native = crate::code::resolve(code.cast_const())
                        .unwrap()
                        .regex()
                        .bt_native();
                    if maps_linear() {
                        assert_eq!(native, Some(made), "{pat} ({options:#x}): native code");
                        // The run count is process-wide, so only a rise
                        // is read.
                        assert!(
                            !made || Regex::bt_runs() > r0,
                            "{pat} ({options:#x}): native runs"
                        );
                    }
                    pcre2_code_free_8(code);
                }
            }
        }
    }
}
