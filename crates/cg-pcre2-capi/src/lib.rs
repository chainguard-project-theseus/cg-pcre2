//! The PCRE2 C ABI over the cg-pcre2 engine: `libpcre2-8.so.0` (design 5).
//!
//! This is the only cg-pcre2 crate with `unsafe`. Every `extern "C"` entry:
//!
//! 1. runs its body under [`guard`], so a panic becomes
//!    `PCRE2_ERROR_INTERNAL` (or NULL) and never unwinds into C;
//! 2. checks NULL arguments the way upstream does;
//! 3. turns (pointer, length) pairs into slices and object pointers into
//!    references only after those checks, each in an `unsafe` block whose
//!    `SAFETY:` comment states the caller contract it relies on;
//! 4. calls the safe engine.
//!
//! Every one of the 79 exports in `maps/libpcre2-8.map` is real, over the
//! magic headers and the caller-buffer writer in `object`. The convert API
//! ([`convert`]) converts globs and POSIX patterns.
//!
//! The archive holds all three code-unit widths (design 4.9 rule 7, 5.1):
//! each entry point is a generic function over the unit, exported as
//! `_8`, `_16` and `_32` wrappers by `width::exports!`, so all 79
//! functions exist at every width. Only `libpcre2-8.so.0` is linked, and
//! its map hides the wide symbols (design 5.2).

// Verus needs its prelude imported at the crate root (verus/README.md).
#[allow(unused_imports)]
use vstd::prelude::*;

use core::ffi::{c_char, c_int, c_void};
use std::panic::{AssertUnwindSafe, catch_unwind};

use cg_pcre2::codes;

use object::{CBuf, OutBuf, c_buffer};
#[cfg(verus_keep_ghost)]
use object::{c_capacity, sat_add};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
use width::Unit;

pub mod callout;
mod cancel;
pub mod code;
pub mod context;
pub mod convert;
pub mod dfa;
#[cfg(all(feature = "jit", not(miri)))]
mod exec;
mod fork;
pub mod info;
pub mod jit;
pub mod matching;
mod object;
pub mod posix;
pub mod serialize;
pub mod substitute;
pub mod substring;
pub mod tables;
mod width;

/// The test binary's global allocator: [`System`](std::alloc::System),
/// counting the allocations (and reallocations) the calling thread makes
/// while [`counted`](alloc_count::counted) runs a closure, so a test can
/// show a path allocates nothing. [`failing`](alloc_count::failing) makes
/// every allocation the calling thread makes fail, as libc's would when
/// memory runs out (#1658). [`sized`](alloc_count::sized) measures the
/// bytes a closure keeps and the most it held at once (#2070).
#[cfg(test)]
pub(crate) mod alloc_count {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;

    std::thread_local! {
        // `None` outside `counted`. A `const` thread-local with no
        // destructor, so the allocator reads it without allocating.
        static COUNT: Cell<Option<usize>> = const { Cell::new(None) };
        // True inside `failing`.
        static FAIL: Cell<bool> = const { Cell::new(false) };
        // `None` outside `sized`: the bytes the thread allocated less those
        // it freed since `sized` began, and the most that reached.
        static BYTES: Cell<Option<(isize, isize)>> = const { Cell::new(None) };
    }

    fn fails() -> bool {
        FAIL.try_with(Cell::get).unwrap_or(false)
    }

    fn grow(by: isize) {
        let _ = BYTES.try_with(|c| {
            if let Some((live, peak)) = c.get() {
                let live = live + by;
                c.set(Some((live, peak.max(live))));
            }
        });
    }

    /// `f`'s answer, the bytes this thread allocated and did not free
    /// while it ran (what the answer keeps), and the most that were live
    /// at once (#2070).
    pub(crate) fn sized<R>(f: impl FnOnce() -> R) -> (R, isize, isize) {
        BYTES.with(|c| c.set(Some((0, 0))));
        let r = f();
        let (live, peak) = BYTES.with(|c| c.replace(None)).unwrap_or((0, 0));
        (r, live, peak)
    }

    // (A layout's size, and `realloc`'s `new_size`, are at most
    // `isize::MAX` by `GlobalAlloc`'s contract, so the cast is exact.)
    #[allow(clippy::cast_possible_wrap)]
    fn signed(n: usize) -> isize {
        n as isize
    }

    fn note() {
        let _ = COUNT.try_with(|c| {
            if let Some(n) = c.get() {
                c.set(Some(n + 1));
            }
        });
    }

    struct Counting;

    // SAFETY: each method passes its arguments to `System`'s and returns
    // its answer, or returns null (an allocation failure, which `GlobalAlloc`
    // allows) without allocating; the count and the flag touch only
    // thread-local `Cell`s.
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            note();
            if fails() {
                return std::ptr::null_mut();
            }
            // SAFETY: the caller's contract for `alloc`, passed on.
            let p = unsafe { System.alloc(layout) };
            if !p.is_null() {
                grow(signed(layout.size()));
            }
            p
        }

        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            note();
            if fails() {
                return std::ptr::null_mut();
            }
            // SAFETY: the caller's contract for `alloc_zeroed`, passed on.
            let p = unsafe { System.alloc_zeroed(layout) };
            if !p.is_null() {
                grow(signed(layout.size()));
            }
            p
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            note();
            if fails() {
                return std::ptr::null_mut();
            }
            // SAFETY: the caller's contract for `realloc`, passed on.
            let p = unsafe { System.realloc(ptr, layout, new_size) };
            if !p.is_null() {
                grow(signed(new_size) - signed(layout.size()));
            }
            p
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            grow(-signed(layout.size()));
            // SAFETY: the caller's contract for `dealloc`, passed on.
            unsafe { System.dealloc(ptr, layout) }
        }
    }

    #[global_allocator]
    static COUNTING: Counting = Counting;

    /// `f`'s answer and the allocations this thread made while it ran.
    pub(crate) fn counted<R>(f: impl FnOnce() -> R) -> (R, usize) {
        COUNT.with(|c| c.set(Some(0)));
        let r = f();
        (r, COUNT.with(|c| c.replace(None)).unwrap_or(0))
    }

    /// `f`'s answer, with every allocation this thread makes while it runs
    /// failing (a null pointer).
    pub(crate) fn failing<R>(f: impl FnOnce() -> R) -> R {
        FAIL.with(|c| c.set(true));
        let r = f();
        FAIL.with(|c| c.set(false));
        r
    }
}

verus! {

/// `PCRE2_SIZE`
type Pcre2Size = usize;

/// `PCRE2_UNSET` / `PCRE2_ZERO_TERMINATED`
const PCRE2_UNSET: Pcre2Size = Pcre2Size::MAX;

// PCRE2_CONFIG_* keys (pcre2.h).
const CONFIG_BSR: u32 = 0;
const CONFIG_JIT: u32 = 1;
const CONFIG_JITTARGET: u32 = 2;
const CONFIG_LINKSIZE: u32 = 3;
const CONFIG_MATCHLIMIT: u32 = 4;
const CONFIG_NEWLINE: u32 = 5;
const CONFIG_PARENSLIMIT: u32 = 6;
const CONFIG_DEPTHLIMIT: u32 = 7;
const CONFIG_STACKRECURSE: u32 = 8;
const CONFIG_UNICODE: u32 = 9;
const CONFIG_UNICODE_VERSION: u32 = 10;
const CONFIG_VERSION: u32 = 11;
const CONFIG_HEAPLIMIT: u32 = 12;
const CONFIG_NEVER_BACKSLASH_C: u32 = 13;
const CONFIG_COMPILED_WIDTHS: u32 = 14;
const CONFIG_TABLES_LENGTH: u32 = 15;
const CONFIG_EFFECTIVE_LINKSIZE: u32 = 16;

// The answers cg-pcre2 defines outside `verus!` (`cg_pcre2::defaults` and the
// version strings), named here so verified code can use them; their values
// are not stated (S-cc2).
#[verifier::external_body]
const D_BSR: u32 = cg_pcre2::defaults::BSR;
#[verifier::external_body]
const D_LINK_SIZE: u32 = cg_pcre2::defaults::LINK_SIZE;
#[verifier::external_body]
const D_MATCH_LIMIT: u32 = cg_pcre2::defaults::MATCH_LIMIT;
#[verifier::external_body]
const D_NEWLINE: u32 = cg_pcre2::defaults::NEWLINE;
#[verifier::external_body]
const D_PARENS_NEST_LIMIT: u32 = cg_pcre2::defaults::PARENS_NEST_LIMIT;
#[verifier::external_body]
const D_DEPTH_LIMIT: u32 = cg_pcre2::defaults::DEPTH_LIMIT;
#[verifier::external_body]
const D_HEAP_LIMIT: u32 = cg_pcre2::defaults::HEAP_LIMIT;
#[verifier::external_body]
const D_TABLES_LENGTH: u32 = cg_pcre2::defaults::TABLES_LENGTH;
// `verus!` needs the lifetime a plain const would leave implicit.
/// `PCRE2_CONFIG_JITTARGET` where `exec` maps native code (design 4.7).
#[cfg(all(feature = "jit", not(miri), target_arch = "aarch64"))]
#[allow(clippy::redundant_static_lifetimes)]
#[verifier::external_body]
const JIT_TARGET: &'static str = "cg-pcre2 aarch64 (native code)";
/// `PCRE2_CONFIG_JITTARGET` where `exec` maps x86-64 native code (the
/// `x86-jit` feature, on x86-64 Linux; none is mapped on a processor
/// without BMI1).
#[cfg(all(feature = "x86-jit", not(miri), target_arch = "x86_64", target_os = "linux"))]
#[allow(clippy::redundant_static_lifetimes)]
#[verifier::external_body]
const JIT_TARGET: &'static str = "cg-pcre2 x86-64 (native code)";
/// `PCRE2_CONFIG_JITTARGET` where nothing maps native code.
#[cfg(not(any(
    all(feature = "jit", not(miri), target_arch = "aarch64"),
    all(feature = "x86-jit", not(miri), target_arch = "x86_64", target_os = "linux"),
)))]
#[allow(clippy::redundant_static_lifetimes)]
#[verifier::external_body]
const JIT_TARGET: &'static str = cg_pcre2::JIT_TARGET;
#[allow(clippy::redundant_static_lifetimes)]
#[verifier::external_body]
const UNICODE_VERSION: &'static str = cg_pcre2::UNICODE_VERSION;
#[allow(clippy::redundant_static_lifetimes)]
#[verifier::external_body]
const VERSION: &'static str = cg_pcre2::CONFIG_VERSION;

/// Runs `f`, turning a panic into `on_panic`. Every `extern "C"` body goes
/// through here (design 5.3): unwinding into C is undefined behaviour.
/// [`cancel::prepare`] runs first, so that no cancellation point inside
/// `f` can start a thread-cancellation unwind (design 5.3 rule 9).
///
/// A foreign unwind out of the caller's own code (a callout or allocator
/// that calls `pthread_exit` or throws a C++ exception; the pointers are
/// `C-unwind`) also ends here: `catch_unwind` cannot rethrow it, and the
/// process aborts instead of unwinding into C (design 5.3 rule 1,
/// ABI-019).
///
/// [`guard_unprepared`] around [`prepare_cancel`] and `f`.
fn guard<R>(on_panic: R, f: impl FnOnce() -> R) -> (r: R)
    requires
        f.requires(()),
    ensures
        f.ensures((), r) || r == on_panic,
{
    guard_unprepared(
        on_panic,
        move || -> (r: R)
            requires
                f.requires(()),
            ensures
                f.ensures((), r),
            {
                prepare_cancel();
                f()
            },
    )
}

/// [`guard`] without [`cancel::prepare`], for `pcre2_match` and
/// `pcre2_jit_match`, and for `pcre2_get_ovector_pointer` and
/// `pcre2_match_data_create`, which make no `RandomState`: the match bodies run [`prepare_cancel`] before each step
/// that may make a `RandomState` (a registry lookup, the matcher), so a
/// call answered from the match data's pattern by its native code skips
/// the thread-local read (`cancel.rs`).
///
/// [`guard_with`] with no state.
#[inline(always)]
fn guard_unprepared<R>(on_panic: R, f: impl FnOnce() -> R) -> (r: R)
    requires
        f.requires(()),
    ensures
        f.ensures((), r) || r == on_panic,
{
    let mut none = ();
    guard_with(
        &mut none,
        (),
        on_panic,
        move |_s: &mut (), _a: ()| -> (r: R)
            requires
                f.requires(()),
            ensures
                f.ensures((), r),
            { f() },
    )
}

/// [`guard_unprepared`] for a body that changes `s`: runs `f(s, a)`,
/// turning a panic into `on_panic`. The state is a parameter, not a
/// capture, because verified closures cannot capture a mutable reference.
///
/// Trusted (S-cc1): `catch_unwind`'s contract. The result is `f`'s, or
/// `on_panic` when `f` panicked; after a panic `s` holds whatever `f` left
/// in it.
#[verifier::external_body]
#[inline(always)]
fn guard_with<S, A, R>(s: &mut S, a: A, on_panic: R, f: impl FnOnce(&mut S, A) -> R) -> (r: R)
    requires
        f.requires((old(s), a)),
    ensures
        f.ensures((old(s), a), r) || r == on_panic,
{
    catch_unwind(AssertUnwindSafe(move || f(s, a))).unwrap_or(on_panic)
}

/// [`cancel::prepare`], for a body [`guard_unprepared`] runs.
#[inline(always)]
pub(crate) fn prepare_cancel() {
    cancel::prepare();
}

/// The answer to one `pcre2_config` key.
enum ConfigValue {
    Number(u32),
    Text(&'static str),
}

/// [`config_value`] for a width whose effective link size is
/// `effective_linksize`. The keys with an answer are exactly 0 to 16, the
/// string keys exactly `JITTARGET`, `UNICODE_VERSION` and `VERSION`, and
/// `EFFECTIVE_LINKSIZE` answers the width's.
fn config_value_for(what: u32, effective_linksize: u32) -> (r: Option<ConfigValue>)
    ensures
        r is Some <==> what <= CONFIG_EFFECTIVE_LINKSIZE,
        r matches Some(ConfigValue::Text(_)) <==> (what == CONFIG_JITTARGET || what
            == CONFIG_UNICODE_VERSION || what == CONFIG_VERSION),
        what == CONFIG_EFFECTIVE_LINKSIZE ==> r == Some(ConfigValue::Number(effective_linksize)),
{
    use ConfigValue::{Number, Text};
    Some(match what {
        CONFIG_BSR => Number(D_BSR),
        // JIT is reported available; the jit_* calls run the normal matcher
        // (design 4.7).
        CONFIG_JIT => Number(1),
        CONFIG_JITTARGET => Text(JIT_TARGET),
        CONFIG_LINKSIZE => Number(D_LINK_SIZE),
        CONFIG_MATCHLIMIT => Number(D_MATCH_LIMIT),
        CONFIG_NEWLINE => Number(D_NEWLINE),
        CONFIG_PARENSLIMIT => Number(D_PARENS_NEST_LIMIT),
        CONFIG_DEPTHLIMIT => Number(D_DEPTH_LIMIT),
        CONFIG_STACKRECURSE => Number(0),
        CONFIG_UNICODE => Number(1),
        CONFIG_UNICODE_VERSION => Text(UNICODE_VERSION),
        CONFIG_VERSION => Text(VERSION),
        CONFIG_HEAPLIMIT => Number(D_HEAP_LIMIT),
        CONFIG_NEVER_BACKSLASH_C => Number(0),
        // Bits 1, 2 and 4: libpcre2-8, -16 and -32 all ship (design 5.1),
        // as Wolfi's libpcre2 reports, whichever width is asked.
        CONFIG_COMPILED_WIDTHS => Number(7),
        CONFIG_TABLES_LENGTH => Number(D_TABLES_LENGTH),
        // Upstream's internal LINK_SIZE * sizeof(PCRE2_UCHAR).
        CONFIG_EFFECTIVE_LINKSIZE => Number(effective_linksize),
        _ => return None,
    })
}


/// The length of the first `k` pieces of an error message, as
/// [`OutBuf::extend`] counts it (saturating).
spec fn pieces_len(pieces: [&str; 3], k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        sat_add(pieces_len(pieces, k - 1), pieces[k - 1].spec_bytes().len() as int)
    }
}

/// The length of an error message.
spec fn message_len(pieces: [&str; 3]) -> int {
    pieces_len(pieces, 3)
}

/// The bytes of the first `k` pieces of an error message.
spec fn pieces_bytes(pieces: [&str; 3], k: int) -> Seq<u8>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        pieces_bytes(pieces, k - 1) + pieces[k - 1].spec_bytes()
    }
}

/// The bytes of an error message: its pieces, one after another.
spec fn message_bytes(pieces: [&str; 3]) -> Seq<u8> {
    pieces_bytes(pieces, 3)
}

/// A length as [`OutBuf::extend`]'s saturating count gives it.
spec fn count_of(n: int) -> int {
    if n > usize::MAX {
        usize::MAX as int
    } else {
        n
    }
}

/// Where [`OutBuf::finish_nul`] puts the terminator after `n` units in a
/// buffer of `cap`: at `n` when they fit, and otherwise in the last unit.
spec fn nul_at(n: int, cap: int) -> int {
    if n < cap {
        n
    } else {
        cap - 1
    }
}

/// `after` is the buffer `before` holding the message `m`, each byte as a
/// unit `unit` gives it, as far as it fits before the terminator `nul`
/// (at [`nul_at`]), with every unit past the terminator as it was.
spec fn holds_message<T, F: Fn(u8) -> T>(
    before: Seq<T>,
    after: Seq<T>,
    m: Seq<u8>,
    unit: F,
    nul: T,
) -> bool {
    let cap = before.len() as int;
    let t = nul_at(m.len() as int, cap);
    &&& after.len() == cap
    &&& forall|i: int| 0 <= i < t ==> unit.ensures((m[i],), #[trigger] after[i])
    &&& cap > 0 ==> after[t] == nul
    &&& forall|i: int| t < i < cap ==> #[trigger] after[i] == before[i]
}
/// The message copy of `pcre2_get_error_message` (and of `pcre2_config`'s
/// texts, as the message `[s, "", ""]`), into the caller's buffer of
/// `bufflen` units at `buffer`, each byte written as the unit `unit` gives
/// it: the message's length when it and its NUL fit, and
/// `PCRE2_ERROR_NOMEMORY` (truncated, still terminated) when they do not.
/// `Unit::from_ascii` is outside `verus!`, so the width's conversion comes
/// in as `unit`.
///
/// # Safety
///
/// `buf` is the token of the buffer at `buffer` ([`OutBuf::from_c`]'s
/// contract), valid for the call.
unsafe fn copy_message<T: Copy, F: Fn(u8) -> T>(
    buffer: *mut T,
    bufflen: usize,
    pieces: [&'static str; 3],
    unit: F,
    nul: T,
    Tracked(buf): Tracked<CBuf<T>>,
) -> (r: c_int)
    requires
        buf.is(buffer, bufflen),
        forall|b: u8| unit.requires((b,)),
    ensures
        r == codes::ERROR_NOMEMORY <==> message_len(pieces) >= c_capacity(buffer, bufflen),
        r >= 0 ==> r == message_len(pieces),
        r >= 0 || r == codes::ERROR_NOMEMORY || r == codes::ERROR_INTERNAL,
        message_len(pieces) < c_capacity(buffer, bufflen) && message_len(pieces) <= i32::MAX
            ==> r == message_len(pieces),
{
    // SAFETY: this function's contract; the writer lives for the call.
    let out = unsafe { OutBuf::from_c(buffer, bufflen, Tracked(buf)) };
    proof {
        lemma_c_capacity_fits(buffer, bufflen);
    }
    match write_message(out, pieces, unit, nul) {
        Ok(n) => c_int::try_from(n).unwrap_or(codes::ERROR_INTERNAL),
        Err(_) => codes::ERROR_NOMEMORY,
    }
}

/// [`c_capacity`] is a slice's length, so within `usize`.
proof fn lemma_c_capacity_fits<T>(ptr: *mut T, capacity: usize)
    ensures
        0 <= c_capacity(ptr, capacity) <= usize::MAX,
{
    let z = if size_of::<T>() == 0 { 1 } else { size_of::<T>() as int };
    assert(0 <= isize::MAX as int / z <= isize::MAX as int) by (nonlinear_arith)
        requires
            z >= 1,
    ;
}

/// [`copy_message`]'s copy into the writer `out`, which has written
/// nothing yet: each byte of the message as the unit `unit` gives it, then
/// the terminator `nul`, as [`OutBuf::finish_nul`] places it. The
/// writer's buffer ends holding the message as far as it fits
/// ([`holds_message`]); the result is `finish_nul`'s.
fn write_message<T: Copy, F: Fn(u8) -> T>(
    out: OutBuf<'_, T>,
    pieces: [&'static str; 3],
    unit: F,
    nul: T,
) -> (r: Result<usize, usize>)
    requires
        out.needed() == 0,
        out.contents().len() <= usize::MAX,
        forall|b: u8| unit.requires((b,)),
    ensures
        r is Ok <==> message_len(pieces) < out.contents().len(),
        r matches Ok(n) ==> n == message_len(pieces),
        holds_message(out.contents(), out.final_contents(), message_bytes(pieces), unit, nul),
{
    let ghost c0 = out.contents();
    let ghost f0 = out.final_contents();
    let ghost cap = c0.len() as int;
    let mut out = out;
    for piece in it: &pieces
        invariant
            out.contents().len() == cap,
            cap <= usize::MAX,
            out.final_contents() == f0,
            it.seq() == pieces@.as_ref(),
            out.needed() == pieces_len(pieces, it.index()),
            out.needed() == count_of(pieces_bytes(pieces, it.index() as int).len() as int),
            forall|i: int|
                0 <= i < cap && i < pieces_bytes(pieces, it.index() as int).len() ==> unit.ensures(
                    (pieces_bytes(pieces, it.index() as int)[i],),
                    #[trigger] out.contents()[i],
                ),
            forall|i: int|
                pieces_bytes(pieces, it.index() as int).len() <= i < cap ==> #[trigger] out.contents()[i]
                    == c0[i],
            forall|b: u8| unit.requires((b,)),
    {
        let bytes = piece.as_bytes();
        let ghost start = out.needed();
        let ghost pre = pieces_bytes(pieces, it.index() as int);
        let ghost q = pieces_bytes(pieces, it.index() + 1);
        assert(q == pre + piece.spec_bytes());
        for b in jt: bytes
            invariant
                out.contents().len() == cap,
                cap <= usize::MAX,
                out.final_contents() == f0,
                out.needed() == sat_add(start, jt.index() as int),
                out.needed() == count_of(pre.len() + jt.index()),
                jt.seq() == piece.spec_bytes().as_ref(),
                q == pre + piece.spec_bytes(),
                forall|i: int|
                    0 <= i < cap && i < pre.len() + jt.index() ==> unit.ensures(
                        (q[i],),
                        #[trigger] out.contents()[i],
                    ),
                forall|i: int| pre.len() + jt.index() <= i < cap ==> #[trigger] out.contents()[i] == c0[i],
                forall|b: u8| unit.requires((b,)),
        {
            let u = unit(*b);
            let ghost before = out.contents();
            let ghost a = pre.len() + jt.index();
            out.extend(&[u]);
            proof {
                assert(*b == q[a]);
                assert forall|i: int| 0 <= i < cap && i < a + 1 implies unit.ensures(
                    (q[i],),
                    #[trigger] out.contents()[i],
                ) by {
                    if i == a {
                        assert(out.contents()[i] == u);
                    } else {
                        assert(out.contents()[i] == before[i]);
                    }
                }
                assert forall|i: int| a + 1 <= i < cap implies #[trigger] out.contents()[i] == c0[i] by {
                    assert(out.contents()[i] == before[i]);
                }
            }
        }
        proof {
            assert(pre.len() + piece.spec_bytes().len() == q.len());
        }
    }
    proof {
        assert(pieces_bytes(pieces, 3) == message_bytes(pieces));
    }
    out.finish_nul(nul)
}

/// `pcre2_config`'s text `s`, as the message `[s, "", ""]` for
/// [`copy_message`], is `s.len()` long and fits the capacity `from_c` gives
/// a buffer of `s.len() + 1` units at `where_` (the length a NULL `where`
/// returns). Such a buffer is one C object, so at most `isize::MAX` bytes.
proof fn lemma_config_text_fits<T>(where_: *mut T, s: &str)
    requires
        where_@.addr != 0,
        0 < size_of::<T>(),
        (s.spec_bytes().len() + 1) * size_of::<T>() <= isize::MAX,
    ensures
        message_len([s, "", ""]) == s.spec_bytes().len(),
        s.spec_bytes().len() < c_capacity(where_, (s.spec_bytes().len() + 1) as usize),
{
    let z = size_of::<T>() as int;
    let m = s.spec_bytes().len() + 1;
    assert(m <= isize::MAX as int / z && m <= isize::MAX) by (nonlinear_arith)
        requires
            m * z <= isize::MAX as int,
            z > 0,
            m > 0,
    ;
    reveal_strlit("");
    let pieces = [s, "", ""];
    assert(pieces[0] == s && pieces[1] == "" && pieces[2] == "");
    assert(pieces_len(pieces, 0) == 0);
    assert(pieces_len(pieces, 1) == s.spec_bytes().len());
    assert(pieces_len(pieces, 2) == s.spec_bytes().len());
    assert(pieces_len(pieces, 3) == s.spec_bytes().len());
}

/// The answer to `pcre2_config`'s key `what` at width `U`. Outside
/// `verus!`, which does not see the `Unit` trait; [`config_value_for`] is
/// the verified body.
#[inline]
fn config_value<U: Unit>(what: u32) -> Option<ConfigValue> {
    config_value_for(what, U::EFFECTIVE_LINKSIZE)
}

/// The body of `pcre2_config`.
///
/// # Safety
///
/// As the exports below.
// `as_bytes().len()`, not `len()`: Verus relates only the former to the
// string's `spec_bytes`, which `copy_message` measures.
#[allow(clippy::needless_as_bytes)]
unsafe fn config<U: Unit>(what: u32, where_: *mut c_void) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        let Some(value) = config_value::<U>(what) else {
            return codes::ERROR_BADOPTION;
        };
        match value {
            ConfigValue::Number(n) => {
                if !where_.is_null() {
                    // SAFETY: the caller contract is c_where's: a uint32_t
                    // for numeric keys.
                    let w = unsafe { object::c_where(where_) };
                    // SAFETY: `w` is `where_`'s token; write_unaligned does
                    // not need alignment.
                    unsafe { object::where_write(where_.cast::<u32>(), n, w) };
                    return 0;
                }
                4
            }
            ConfigValue::Text(s) => {
                let Ok(len) = c_int::try_from(s.len().saturating_add(1)) else {
                    return codes::ERROR_INTERNAL;
                };
                // No config text comes near a slice's limit.
                if width::byte_len::<U>(s.as_bytes().len() + 1).is_none() {
                    return codes::ERROR_INTERNAL;
                }
                if !where_.is_null() {
                    let text = where_.cast::<U>();
                    let n = s.as_bytes().len() + 1;
                    // SAFETY: the caller's buffer holds at least the length
                    // this function returns for a NULL `where` (len + 1
                    // code units), aligned, and nothing else refers to it
                    // during the call.
                    let buf = unsafe { c_buffer(text, n) };
                    proof {
                        U::lemma_size();
                        lemma_config_text_fits(text, s);
                    }
                    // SAFETY: `buf` is the token of this buffer, minted just
                    // above, and the copy ends with the call.
                    let rc = unsafe {
                        copy_message(text, n, [s, "", ""], U::from_ascii, U::NUL, buf)
                    };
                    // The text and its NUL fill the buffer exactly.
                    proof {
                        assert(rc >= 0);
                    }
                    if rc < 0 {
                        return codes::ERROR_INTERNAL;
                    }
                }
                len
            }
        }
    })
}

/// The body of `pcre2_get_error_message`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_error_message<U: Unit>(
    errorcode: c_int,
    buffer: *mut U,
    bufflen: Pcre2Size,
) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        if bufflen == 0 {
            return codes::ERROR_NOMEMORY;
        }
        if buffer.is_null() {
            return codes::ERROR_NULL;
        }
        let Some(pieces) = cg_pcre2::error_message(errorcode, U::WIDTH) else {
            return codes::ERROR_BADDATA;
        };
        // SAFETY: the caller guarantees `bufflen` writable, aligned code
        // units at `buffer`, which is not NULL (checked above).
        let buf = unsafe { c_buffer(buffer, bufflen) };
        // SAFETY: `buf` is the token of this buffer, minted just above, and
        // the copy ends with the call.
        unsafe { copy_message(buffer, bufflen, pieces, U::from_ascii, U::NUL, buf) }
    })
}

} // verus!

width::exports! {
    /// `int pcre2_config(uint32_t what, void *where)`
    ///
    /// With `where` NULL, returns the space the answer needs: 4 for a
    /// number, the text length plus 1 (code units of the width) for a
    /// string. Texts are written in code units of the width.
    ///
    /// # Safety
    ///
    /// `where` is NULL, or points to a `uint32_t` for numeric keys, or to
    /// an aligned buffer of code units large enough for the string keys (as
    /// upstream: the caller asks for the length first).
    fn config [pcre2_config_8, pcre2_config_16, pcre2_config_32]
        (what: u32, where_: *mut c_void) -> c_int;

    /// `int pcre2_get_error_message(int errorcode, PCRE2_UCHAR *buffer, PCRE2_SIZE bufflen)`
    ///
    /// Upstream's contract: the message (upstream's text for the width)
    /// is copied NUL-terminated into a buffer of `bufflen` code units; if
    /// it does not fit, it is truncated (still terminated) and
    /// `PCRE2_ERROR_NOMEMORY` is returned. An unknown code gives
    /// `PCRE2_ERROR_BADDATA`, a zero-length buffer `PCRE2_ERROR_NOMEMORY`.
    ///
    /// # Safety
    ///
    /// `buffer` points to `bufflen` writable, aligned code units (it may be
    /// NULL only when `bufflen` is 0).
    fn get_error_message [
        pcre2_get_error_message_8,
        pcre2_get_error_message_16,
        pcre2_get_error_message_32
    ] (errorcode: c_int, buffer: *mut U, bufflen: Pcre2Size) -> c_int;
}

verus! {

/// cg-pcre2's own version, NUL-terminated ([`cg_pcre2_version`]). Its
/// value is the build's, which no contract reads (S-cc2, as `VERSION`).
/// `verus!` needs the lifetime a plain const would leave implicit.
#[allow(clippy::redundant_static_lifetimes)]
#[verifier::external_body]
const OWN_VERSION: &'static [u8] = concat!(env!("CARGO_PKG_VERSION"), "\0").as_bytes();

/// `const char *cg_pcre2_version(void)`: cg-pcre2's own version (design 5.2), as a
/// static NUL-terminated string.
#[verifier::assume_unsupported_attributes]
#[unsafe(no_mangle)]
pub extern "C" fn cg_pcre2_version() -> *const c_char {
    OWN_VERSION.as_ptr().cast()
}

} // verus!

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests {
    use super::*;
    use core::ptr;

    fn config_text(what: u32) -> String {
        // SAFETY: NULL `where` only asks for the length.
        let len = unsafe { pcre2_config_8(what, ptr::null_mut()) };
        let mut buf = vec![0xffu8; usize::try_from(len).unwrap()];
        // SAFETY: `buf` holds the length just returned.
        let rc = unsafe { pcre2_config_8(what, buf.as_mut_ptr().cast()) };
        assert_eq!(rc, len);
        assert_eq!(buf.pop(), Some(0));
        String::from_utf8(buf).unwrap()
    }

    fn config_number(what: u32) -> u32 {
        let mut n = 0u32;
        // SAFETY: a valid u32 out-parameter.
        assert_eq!(unsafe { pcre2_config_8(what, (&raw mut n).cast()) }, 0);
        n
    }

    #[test]
    fn config_answers() {
        assert_eq!(config_number(CONFIG_JIT), 1);
        assert_eq!(config_number(CONFIG_UNICODE), 1);
        #[cfg(not(feature = "hardened"))]
        assert_eq!(config_number(CONFIG_MATCHLIMIT), 10_000_000);
        assert_eq!(config_text(CONFIG_UNICODE_VERSION), "17.0.0");
        let target = if cfg!(all(feature = "jit", not(miri), target_arch = "aarch64")) {
            "cg-pcre2 aarch64 (native code)"
        } else if cfg!(all(
            feature = "x86-jit",
            not(miri),
            target_arch = "x86_64",
            target_os = "linux"
        )) {
            "cg-pcre2 x86-64 (native code)"
        } else {
            "cg-pcre2 (no machine code)"
        };
        assert_eq!(config_text(CONFIG_JITTARGET), target);
        assert_eq!(config_text(CONFIG_VERSION), "10.49 2026-09-28 (cg)");
    }

    // The match-time limits are upstream's build defaults, or the hardened
    // profile's with the `hardened` feature (design 7); the compile-time
    // limits are upstream's in both.
    #[test]
    fn config_reports_the_limits_profile() {
        let limits = (
            config_number(CONFIG_MATCHLIMIT),
            config_number(CONFIG_DEPTHLIMIT),
            config_number(CONFIG_HEAPLIMIT),
        );
        if cfg!(feature = "hardened") {
            assert_eq!(limits, (1_000_000, 1_000_000, 131_072));
        } else {
            assert_eq!(limits, (10_000_000, 10_000_000, 20_000_000));
        }
        assert_eq!(config_number(CONFIG_PARENSLIMIT), 250);
    }

    // Negative: unknown keys are refused with BADOPTION, NULL or not.
    #[test]
    fn config_rejects_unknown_keys() {
        let mut n = 7u32;
        for what in [17, 100, u32::MAX] {
            // SAFETY: NULL or a valid u32 out-parameter.
            unsafe {
                assert_eq!(
                    pcre2_config_8(what, ptr::null_mut()),
                    codes::ERROR_BADOPTION
                );
                assert_eq!(
                    pcre2_config_8(what, (&raw mut n).cast()),
                    codes::ERROR_BADOPTION
                );
            }
        }
        assert_eq!(n, 7, "an unknown key must not write");
    }

    fn message(code: c_int, size: usize) -> (c_int, Vec<u8>) {
        let mut buf = vec![0xffu8; size];
        // SAFETY: `buf` has `size` bytes.
        let rc = unsafe { pcre2_get_error_message_8(code, buf.as_mut_ptr(), size) };
        (rc, buf)
    }

    #[test]
    fn error_message_fits() {
        let (rc, buf) = message(codes::ERROR_NOMATCH, 64);
        assert_eq!(rc, 8);
        assert_eq!(&buf[..9], b"no match\0");
    }

    // Negative: truncation keeps the terminator inside the buffer and says
    // NOMEMORY; bad codes and empty buffers are refused without writing.
    #[test]
    fn error_message_bounds() {
        let (rc, buf) = message(codes::ERROR_NOMATCH, 4);
        assert_eq!(rc, codes::ERROR_NOMEMORY);
        assert_eq!(buf, b"no \0");
        let (rc, buf) = message(codes::ERROR_NOMATCH, 1);
        assert_eq!((rc, buf), (codes::ERROR_NOMEMORY, vec![0]));
        let (rc, buf) = message(50, 16);
        assert_eq!(rc, codes::ERROR_BADDATA);
        assert!(buf.iter().all(|&b| b == 0xff));
        // SAFETY: size 0, nothing is written.
        let rc = unsafe { pcre2_get_error_message_8(codes::ERROR_NOMATCH, ptr::null_mut(), 0) };
        assert_eq!(rc, codes::ERROR_NOMEMORY);
    }

    #[test]
    fn guard_catches_panics() {
        assert_eq!(guard(-44, || panic!("boom")), -44);
        assert_eq!(guard_unprepared(-45, || panic!("boom")), -45);
        assert_eq!(guard_unprepared(-45, || 9), 9);
    }

    #[test]
    fn guard_with_catches_panics_and_keeps_state() {
        let mut state = vec![3];
        let rc = guard_with(&mut state, 7, -44, |s: &mut Vec<i32>, a: i32| -> i32 {
            s.push(a);
            panic!("boom")
        });
        assert_eq!((rc, state), (-44, vec![3, 7]));
    }

    #[test]
    fn guard_with_passes_through() {
        let mut state = vec![3];
        let rc = guard_with(&mut state, 7, -44, |s: &mut Vec<i32>, a: i32| -> i32 {
            s.push(a);
            a * 2
        });
        assert_eq!((rc, state), (14, vec![3, 7]));
    }
}
