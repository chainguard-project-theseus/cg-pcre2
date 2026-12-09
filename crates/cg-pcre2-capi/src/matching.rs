//! `pcre2_match` and `pcre2_match_data` (design 5.3), at every code-unit
//! width (design 4.9 rule 7).
//!
//! [`begin`] runs upstream's argument checks for every match entry point
//! (`pcre2_match`, `pcre2_jit_match` and `pcre2_dfa_match`), each
//! passing its own permitted option mask; [`MatchCall::run`] runs the
//! matcher and records the result in the match data, applying the ovector
//! protocol (design 3.3). The match data block comes from the general
//! context's allocator, or the code's for
//! `pcre2_match_data_create_from_pattern` without one (design 5.3 rule 8).
//! Subject lengths and offsets are in code units of the width.

use core::ffi::{c_int, c_void};
use core::ptr;
use std::sync::Arc;

use cg_pcre2::options::{
    COPY_MATCHED_SUBJECT, ENDANCHORED, PARTIAL_HARD, PARTIAL_SOFT, PUBLIC_MATCH_OPTIONS,
    USE_OFFSET_LIMIT,
};
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::{MatchError, MatchOptions, MatchOutcome, MatchState, MatchStatus, Regex, codes};

use crate::code::{self, CCode, Code, RegistryKey};
use crate::context::{self, CalloutHook, GeneralContext, MatchContext};
use crate::object::{self, CObj, CSubject, Memctl, Object, vec_try_reserve};
use crate::width::{self, Unit};
use crate::{PCRE2_UNSET, Pcre2Size, guard, guard_unprepared};
use vstd::prelude::*;

thread_local! {
    /// An ovector a freed match data gave back ([`stash_ovector`]), for the
    /// next match data of its length on this thread ([`spare_ovector`]).
    static SPARE: core::cell::Cell<Option<Box<[Pcre2Size]>>> = const { core::cell::Cell::new(None) };
}

verus! {

/// Upstream caps the ovector at 65535 pairs.
const MAX_OVECSIZE: u32 = 65535;

} // verus!

verus! {

/// The subject a match data block refers to after a match (what the
/// substring functions read).
#[derive(Debug)]
pub(crate) enum Subject<U = u8> {
    /// No successful call yet, or the last call failed.
    None,
    /// The caller's subject; valid only as long as the caller keeps it.
    Borrowed { ptr: *const U, len: usize },
    /// A copy made for `PCRE2_COPY_MATCHED_SUBJECT`; dropping it is the
    /// only free.
    Owned(Box<[U]>),
}

/// `pcre2_match_data` of code units `U`: opaque to C. The ovector lives
/// here ([`Ovector`]) and C reads it through `pcre2_get_ovector_pointer`.
#[repr(C)]
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
pub struct MatchData<U: CodeUnit = u8> {
    pub(crate) magic: u64,
    pub(crate) memctl: Memctl,
    pub(crate) ovector: Ovector,
    pub(crate) state: MatchState,
    /// The pattern of the last match call; keeps it alive.
    pub(crate) code: Option<Arc<Regex<U>>>,
    /// The pattern `pcre2_match_data_create_from_pattern` borrowed from the
    /// thread's cache, which the first match call takes (`code_key`
    /// describes it while `code` is `None`), so that a match data made per
    /// call visits that cache once to match and once to be freed.
    pub(crate) lent: Option<Arc<Regex<U>>>,
    /// How the last match call found its pattern, so that the next one on
    /// the same code object can skip the lookup ([`code::resolve_cached_in`]).
    pub(crate) code_key: Option<RegistryKey>,
    pub(crate) subject: Subject<U>,
    /// Last mark name (into the mark table of the pattern `code` holds),
    /// or NULL. A mark kept from an earlier call stays only while it
    /// points into that pattern (#1766).
    pub(crate) mark: *const U,
    pub(crate) startchar: Pcre2Size,
    /// The leftmost code unit the last match or partial match inspected
    /// (upstream's private `leftchar`; `cg_pcre2_get_leftchar`).
    pub(crate) leftchar: Pcre2Size,
    /// One past the rightmost code unit it inspected (upstream's
    /// `rightchar`; `cg_pcre2_get_rightchar`).
    pub(crate) rightchar: Pcre2Size,
    /// The options of the last match call.
    pub(crate) options: u32,
    /// The return code of the last match call (next to `options`, so that
    /// the two share a word).
    pub(crate) rc: c_int,
    /// The start offset of the last match call (`pcre2_next_match`).
    pub(crate) start_offset: Pcre2Size,
    /// The patterns this match data was used with ([`code::MdCache`]), made
    /// when its pattern first changes. Last, with `rc` in `options`'s word
    /// and whether the DFA filled the block a bit of `options` ([`BY_DFA`]),
    /// so that the block is no larger and each earlier field keeps its offset.
    pub(crate) alt: Option<Box<code::MdCache<U>>>,
}

/// Options inside `allowed` are inside PUBLIC_MATCH_OPTIONS when `allowed` is.
proof fn lemma_allowed_within(options: u32, allowed: u32)
    requires
        options & !allowed == 0,
        allowed & !PUBLIC_MATCH_OPTIONS == 0,
    ensures
        options & !PUBLIC_MATCH_OPTIONS == 0,
{
    let p = PUBLIC_MATCH_OPTIONS;
    assert(options & !allowed == 0 && allowed & !p == 0 ==> options & !p == 0) by (bit_vector);
}

/// Options within `allowed`, a mask without [`BY_DFA`], have no `BY_DFA`
/// bit: a match call's options never set it ([`prepare_match`]).
proof fn lemma_allowed_clears(options: u32, allowed: u32)
    requires
        options & !allowed == 0,
        allowed & BY_DFA == 0,
    ensures
        options & BY_DFA == 0,
{
    assert(options & !allowed == 0 && allowed & 0x0800_0000u32 == 0 ==> options & 0x0800_0000u32 == 0) by (bit_vector);
}

/// `MatchData::options`'s bit for whether `pcre2_dfa_match` filled the block (upstream's `matchedby ==
/// PCRE2_MATCHEDBY_DFA_INTERPRETER`): the substring functions and
/// `PCRE2_SUBSTITUTE_MATCHED` then refuse it with `PCRE2_ERROR_DFA_UFUNC`.
/// No match option uses it, so a match call's options clear it.
pub(crate) const BY_DFA: u32 = 0x0800_0000;

/// A fresh match state (`MatchState::new()`).
#[inline(always)]
fn new_state() -> MatchState {
    MatchState::new()
}

/// The heap the match state holds (`state.heap_size()`).
#[inline(always)]
fn heap_size(state: &MatchState) -> usize {
    state.heap_size()
}

/// `size_of::<MatchData<U>>()`.
#[inline(always)]
fn match_data_bytes<U: Unit>() -> usize {
    size_of::<MatchData<U>>()
}

/// The ovector's first element (`(&raw mut **ovector).cast()`).
///
/// Taken from the box's own pointer, without a `&mut [T]` in between: C
/// writes the ovector through it between calls that read it through the
/// box, which would freeze a pointer made from a reborrow (Tree Borrows).
///
/// Trusted (S-cr3): the box's raw pointer; the pointer goes to C.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn ovector_ptr(ovector: &mut Box<[Pcre2Size]>) -> *mut Pcre2Size {
    (&raw mut **ovector).cast()
}

/// `slots` units of `PCRE2_UNSET` in a box of exactly that many, or `None`
/// when memory runs out: one allocation and a fill. A vector reserved from
/// empty and resized goes through `RawVecInner::finish_grow`, which the
/// compiler places with the cold code, on every
/// `pcre2_match_data_create_from_pattern` (a per-call match data's path).
///
/// Trusted (S-cr22): `std::alloc::alloc` with `Layout::array`, writes
/// inside the block, and `Box::from_raw` of it, with the layout a
/// `Box<[Pcre2Size]>` of that length frees with.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn unset_ovector(slots: usize) -> (r: Option<Box<[Pcre2Size]>>)
    ensures
        r matches Some(b) ==> b@ == Seq::new(slots as nat, |_i: int| PCRE2_UNSET),
{
    if slots == 0 {
        return Some(Box::new([]));
    }
    let layout = std::alloc::Layout::array::<Pcre2Size>(slots).ok()?;
    // SAFETY: `layout` has a non-zero size: `slots > 0` units of a
    // non-zero size.
    let p = unsafe { std::alloc::alloc(layout) }.cast::<Pcre2Size>();
    if p.is_null() {
        return None;
    }
    if slots == 2 {
        // One pair (journalctl's, #1280): two stores, not a call of memset.
        // SAFETY: unit 0 is inside the block of 2, aligned.
        unsafe { p.write(PCRE2_UNSET) };
        // SAFETY: unit 1 is inside the block of 2.
        let second = unsafe { p.add(1) };
        // SAFETY: `second` is in the block, aligned for `Pcre2Size`.
        unsafe { second.write(PCRE2_UNSET) };
    } else {
        for i in 0..slots {
            // SAFETY: `i < slots`, inside the block just allocated.
            let unit = unsafe { p.add(i) };
            // SAFETY: `unit` is in the block, aligned for `Pcre2Size`.
            unsafe { unit.write(PCRE2_UNSET) };
        }
    }
    // SAFETY: `p` is a Global allocation of `Layout::array::<Pcre2Size>(slots)`
    // with every unit written: what a `Box<[Pcre2Size]>` of length `slots`
    // owns.
    Some(unsafe { Box::from_raw(core::ptr::slice_from_raw_parts_mut(p, slots)) })
}

/// The ovectors [`stash_ovector`] keeps: up to 16 pairs.
const SPARE_SLOTS: usize = 32;

/// Swaps `ovector` with this thread's spare ovector, an empty box when
/// there is none; leaves it as it is once the thread's locals are gone.
///
/// Trusted (S-cr25): a `thread_local!` `Cell`, which Verus does not take
/// (nor Kani 0.68.0, whose compiler stops on the thread-local's
/// destructor). It states nothing of either box: [`spare_ovector`] checks
/// what it gets.
#[verifier::external_body]
#[inline(always)]
fn spare_swap(ovector: &mut Box<[Pcre2Size]>) {
    let _ = SPARE.try_with(|c| {
        let spare = c.take().unwrap_or_default();
        c.set(Some(core::mem::replace(ovector, spare)));
    });
}

/// Every unit of `units` set to `PCRE2_UNSET`.
fn fill_unset(units: &mut [Pcre2Size])
    ensures
        final(units)@ == Seq::new(old(units)@.len(), |_i: int| PCRE2_UNSET),
{
    let mut i = 0;
    while i < units.len()
        invariant
            units@.len() == old(units)@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] units@[j] == PCRE2_UNSET,
        decreases units@.len() - i,
    {
        units[i] = PCRE2_UNSET;
        i += 1;
    }
    proof {
        assert(units@ =~= Seq::new(old(units)@.len(), |_i: int| PCRE2_UNSET));
    }
}

/// This thread's spare ovector when it has `slots` units, set to
/// `PCRE2_UNSET`; else `None`, the spare left as it was. A match data
/// made and freed per call (systemd's journalctl, HAProxy) then allocates
/// and frees only its block, as libpcre2's does (#1280).
fn spare_ovector(slots: usize) -> (r: Option<Box<[Pcre2Size]>>)
    ensures
        r matches Some(b) ==> b@ == Seq::new(slots as nat, |_i: int| PCRE2_UNSET),
{
    if slots == 0 || slots > SPARE_SLOTS {
        return None;
    }
    // An empty box makes no allocation.
    let mut b = unset_ovector(0)?;
    spare_swap(&mut b);
    if b.len() != slots {
        spare_swap(&mut b);
        return None;
    }
    fill_unset(&mut b);
    Some(b)
}

/// `slots` units of `PCRE2_UNSET`: this thread's spare ([`spare_ovector`]),
/// else a new box ([`unset_ovector`]); `None` when memory runs out.
#[inline(always)]
fn fresh_ovector(slots: usize) -> (r: Option<Box<[Pcre2Size]>>)
    ensures
        r matches Some(b) ==> b@ == Seq::new(slots as nat, |_i: int| PCRE2_UNSET),
{
    match spare_ovector(slots) {
        Some(b) => Some(b),
        None => unset_ovector(slots),
    }
}

/// Makes `ovector`, of a match data being freed, this thread's spare when
/// it has 1 to [`SPARE_SLOTS`] units; the match data then holds the old
/// spare, or an empty box, for its drop to free.
#[inline(always)]
#[allow(clippy::len_zero)] // Verus specifies `len`, not `is_empty`.
fn stash_ovector(ovector: &mut Box<[Pcre2Size]>) {
    if ovector.len() == 0 || ovector.len() > SPARE_SLOTS {
        return;
    }
    spare_swap(ovector);
}

/// Units an ovector keeps in its match data's own block (four pairs), so
/// that such a match data is one allocation, as libpcre2's is (#1273).
pub(crate) const INLINE_SLOTS: usize = 8;

/// A match data's ovector: up to [`INLINE_SLOTS`] units in the block
/// itself, more in a box of their own.
#[repr(C)]
#[derive(Debug)]
pub(crate) struct Ovector {
    /// The units while `heap` is `None`: the first `len` of them.
    units: [Pcre2Size; INLINE_SLOTS],
    len: usize,
    heap: Option<Box<[Pcre2Size]>>,
}

/// The units of an inline ovector of `len` (at most [`INLINE_SLOTS`]).
pub(crate) open spec fn inline_len(len: usize) -> usize {
    if len <= INLINE_SLOTS {
        len
    } else {
        INLINE_SLOTS
    }
}

impl View for Ovector {
    type V = Seq<Pcre2Size>;

    closed spec fn view(&self) -> Seq<Pcre2Size> {
        match self.heap {
            Some(b) => b@,
            None => self.units@.subrange(0, inline_len(self.len) as int),
        }
    }
}

impl Ovector {
    /// `slots` units of `PCRE2_UNSET`, inline when they fit; otherwise
    /// this thread's spare when `spare` ([`fresh_ovector`]), else a new box.
    /// `None` when memory runs out.
    // Verus reads the match, not an `Option::map` closure.
    #[allow(clippy::manual_map)]
    #[inline(always)]
    fn unset(slots: usize, spare: bool) -> (r: Option<Ovector>)
        ensures
            r matches Some(o) ==> o@ == Seq::new(slots as nat, |_i: int| PCRE2_UNSET),
    {
        if slots <= INLINE_SLOTS {
            let o = Ovector { units: [PCRE2_UNSET; INLINE_SLOTS], len: slots, heap: None };
            proof {
                broadcast use vstd::array::group_array_axioms;

                assert(o@ =~= Seq::new(slots as nat, |_i: int| PCRE2_UNSET));
            }
            return Some(o);
        }
        let b = if spare {
            fresh_ovector(slots)
        } else {
            unset_ovector(slots)
        };
        match b {
            Some(b) => Some(Ovector::boxed(b)),
            None => None,
        }
    }

    /// The units of `b`, in `b`.
    pub(crate) fn boxed(b: Box<[Pcre2Size]>) -> (r: Ovector)
        ensures
            r@ == b@,
    {
        Ovector { units: [PCRE2_UNSET; INLINE_SLOTS], len: 0, heap: Some(b) }
    }

    /// The number of units.
    pub(crate) fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        match &self.heap {
            Some(b) => b.len(),
            None => if self.len <= INLINE_SLOTS {
                self.len
            } else {
                INLINE_SLOTS
            },
        }
    }

    /// The units.
    pub(crate) fn as_slice(&self) -> (r: &[Pcre2Size])
        ensures
            r@ == self@,
    {
        match &self.heap {
            Some(b) => b,
            None => {
                let n = if self.len <= INLINE_SLOTS {
                    self.len
                } else {
                    INLINE_SLOTS
                };
                vstd::slice::slice_subrange(self.units.as_slice(), 0, n)
            },
        }
    }

    /// The units in a box of their own: 0 for inline ones.
    fn boxed_len(&self) -> usize {
        match &self.heap {
            Some(b) => b.len(),
            None => 0,
        }
    }

    /// The units, to write.
    pub(crate) fn as_mut_slice(&mut self) -> (r: &mut [Pcre2Size])
        ensures
            r@ == old(self)@,
            final(self)@ == final(r)@,
    {
        let n = if self.len <= INLINE_SLOTS {
            self.len
        } else {
            INLINE_SLOTS
        };
        match &mut self.heap {
            Some(b) => b,
            None => prefix_mut(&mut self.units, n),
        }
    }

    /// The first unit, for C, of the ovector of the match data block at
    /// `md`: the box's own pointer ([`ovector_ptr`]), or [`inline_ptr`].
    #[inline(always)]
    fn c_ptr<U: CodeUnit>(&mut self, md: *mut MatchData<U>) -> *mut Pcre2Size {
        match &mut self.heap {
            Some(b) => ovector_ptr(b),
            None => inline_ptr(md),
        }
    }

    /// Makes a boxed ovector this thread's spare ([`stash_ovector`]); an
    /// inline one stays where it is.
    // A match, as the rest of this file's Verus code.
    #[allow(clippy::single_match)]
    #[inline(always)]
    fn stash(&mut self) {
        match &mut self.heap {
            Some(b) => stash_ovector(b),
            None => {},
        }
    }
}

/// The first `n` of `units`, to write (`&mut units[..n]`): the head of
/// `split_at_mut`, whose tail is dropped unchanged.
#[inline(always)]
fn prefix_mut(units: &mut [Pcre2Size; INLINE_SLOTS], n: usize) -> (r: &mut [Pcre2Size])
    requires
        n <= INLINE_SLOTS,
    ensures
        r@ == old(units)@.subrange(0, n as int),
        final(r)@.len() == n,
        final(units)@ == final(r)@ + old(units)@.subrange(n as int, INLINE_SLOTS as int),
{
    proof {
        broadcast use vstd::array::array_len_matches_n;

        assert(final(units)@.len() == INLINE_SLOTS);
    }
    let all: &mut [Pcre2Size] = units;
    let (head, _tail) = all.split_at_mut(n);
    head
}

/// The first inline unit of the ovector of the match data block at `md`
/// (`md` moved on to `ovector.units`), from the block's own pointer: C
/// writes the ovector through it between calls that read it through a
/// borrow of the block, which would freeze a pointer made from an earlier
/// borrow (Tree Borrows), as [`ovector_ptr`] says of the box.
///
/// Trusted (S-cr3): the pointer goes to C.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn inline_ptr<U: CodeUnit>(md: *mut MatchData<U>) -> *mut Pcre2Size {
    md.cast::<u8>().wrapping_add(core::mem::offset_of!(MatchData<U>, ovector.units)).cast()
}

// Unit is crate-private and sealed, as is everything in this impl.
#[allow(private_bounds)]
impl<U: Unit> MatchData<U> {
    /// A block with `pairs` ovector pairs, all `PCRE2_UNSET`, to be
    /// allocated with `memctl`; `None` if memory runs out.
    pub(crate) fn new(pairs: usize, memctl: Memctl) -> (r: Option<Self>)
        where Self: Object,
        ensures
            r matches Some(md) ==> md.ovector@ == Seq::new(2 * pairs as nat, |_i: int| PCRE2_UNSET),
    {
        let slots = pairs.checked_mul(2)?;
        Some(Self::with_ovector(Self::MAGIC, memctl, Ovector::unset(slots, false)?))
    }

    #[inline(always)]
    fn with_ovector(magic: u64, memctl: Memctl, ovector: Ovector) -> (r: Self)
        ensures
            r.magic == magic,
            r.memctl == memctl,
            r.ovector == ovector,
    {
        MatchData {
            magic,
            memctl,
            ovector,
            state: new_state(),
            code: None,
            lent: None,
            code_key: None,
            subject: Subject::None,
            mark: ptr::null(),
            startchar: 0,
            leftchar: 0,
            rightchar: 0,
            options: 0,
            start_offset: 0,
            rc: 0,
            alt: None,
        }
    }
}

/// Creates a match data block with `ovecsize` pairs, clamped to 1..=65535
/// as upstream, in a block from `memctl`. NULL if memory runs out.
fn create<U: Unit>(ovecsize: u32, memctl: Memctl) -> *mut MatchData<U>
    where MatchData<U>: Object,
{
    let pairs = ovecsize.clamp(1, MAX_OVECSIZE) as usize;
    let ovector = match pairs.checked_mul(2) {
        Some(slots) => match Ovector::unset(slots, true) {
            Some(o) => o,
            None => return ptr::null_mut(),
        },
        None => return ptr::null_mut(),
    };
    // Built in its block, not on the stack and copied (#1280).
    object::into_raw_with(
        memctl,
        move || -> (r: MatchData<U>)
            ensures
                r.memctl == memctl,
            { MatchData::with_ovector(MatchData::<U>::MAGIC, memctl, ovector) },
    )
}

/// `pcre2_match_data_create`'s body: NULL for a foreign general context.
fn match_data_create_in<U: Unit>(
    ovecsize: u32,
    gcontext: *const GeneralContext<U>,
    Tracked(g): Tracked<&CObj<GeneralContext<U>>>,
) -> (r: *mut MatchData<U>)
    where MatchData<U>: Object, GeneralContext<U>: Object,
    requires
        g.ptr() == gcontext as *mut GeneralContext<U>,
    ensures
        gcontext@.addr != 0 && !g.is_live() ==> r@.addr == 0,
{
    match context::memctl_of_in(gcontext, Tracked(g)) {
        Ok(memctl) => create(ovecsize, memctl),
        Err(_) => ptr::null_mut(),
    }
}

/// `pcre2_match_data_create_from_pattern`'s body: NULL for a NULL or
/// foreign code or a foreign general context; the block comes from the
/// general context's allocator, or the code's without one.
fn match_data_create_from_pattern_in<U: Unit>(
    code: *const Code<U>,
    gcontext: *const GeneralContext<U>,
    Tracked(c): Tracked<&CCode<U>>,
    Tracked(g): Tracked<&CObj<GeneralContext<U>>>,
) -> (r: *mut MatchData<U>)
    where MatchData<U>: Object, GeneralContext<U>: Object,
    requires
        c.ptr() == code,
        g.ptr() == gcontext as *mut GeneralContext<U>,
    ensures
        code@.addr == 0 || !c.is_live() ==> r@.addr == 0,
        gcontext@.addr != 0 && !g.is_live() ==> r@.addr == 0,
{
    // The pattern is borrowed from this thread's cache (code::resolve_for_md,
    // as resolve_cached_in with `take`) and kept in the new block as `lent`,
    // for its first match call to take: a match data made per call changes
    // no reference count and visits the cache once more, when it is freed.
    // A lazy decode's code that has not been used yet lends nothing: its
    // first match compiles it (LD1).
    let mut key = None;
    let (regex, captures) = match code::resolve_for_md(code, &mut key, Tracked(c)) {
        Ok(code::MdPattern::Found(regex)) => {
            let n = capture_count_of(&regex);
            (Some(regex), n)
        },
        Ok(code::MdPattern::Pending(n)) => (None, n),
        Err(_) => return ptr::null_mut(),
    };
    let pairs = captures.saturating_add(1);
    let memctl = match object::get_opt_in(gcontext, Tracked(g)) {
        Ok(Some(gc)) => gc.memctl(),
        Ok(None) => match code::header_in(code, Tracked(c)) {
            Ok(header) => code::header_memctl(header),
            Err(_) => {
                give_back_opt(regex, key);
                return ptr::null_mut();
            },
        },
        Err(_) => {
            give_back_opt(regex, key);
            return ptr::null_mut();
        },
    };
    let p = pairs.clamp(1, MAX_OVECSIZE) as usize;
    let ovector = match p.checked_mul(2) {
        Some(slots) => Ovector::unset(slots, true),
        None => None,
    };
    let ovector = match ovector {
        Some(o) => o,
        None => {
            give_back_opt(regex, key);
            return ptr::null_mut();
        },
    };
    // Built in its block (#1280). A block the allocator refuses drops the
    // closure, and with it the borrowed pattern, as a failed `into_raw`
    // dropped the match data holding it.
    object::into_raw_with(
        memctl,
        move || -> (r: MatchData<U>)
            ensures
                r.memctl == memctl,
            {
                let mut md = MatchData::with_ovector(MatchData::<U>::MAGIC, memctl, ovector);
                md.lent = regex;
                md.code_key = key;
                md
            },
    )
}

/// [`code::give_back`] of a pattern, if there is one.
fn give_back_opt<U: Unit>(regex: Option<Arc<Regex<U>>>, key: Option<code::RegistryKey>) {
    if let Some(r) = regex {
        code::give_back(r, key);
    }
}

/// The pattern's capture group count (`regex.capture_count()`, verified
/// in cg-pcre2).
#[inline(always)]
fn capture_count_of<U: Unit>(regex: &Regex<U>) -> u32 {
    regex.capture_count()
}

/// `pcre2_get_ovector_count`'s body: 0 for NULL or a foreign block.
fn ovector_count_in<U: Unit>(p: *const MatchData<U>, Tracked(obj): Tracked<&CObj<MatchData<U>>>) -> (r: u32)
    where MatchData<U>: Object,
    requires
        obj.ptr() == p as *mut MatchData<U>,
    ensures
        !obj.is_live() ==> r == 0,
        obj.is_live() && obj.value().ovector@.len() / 2 <= u32::MAX ==> r == obj.value().ovector@.len() / 2,
{
    match object::get_in(p, Tracked(obj)) {
        Ok(md) => {
            let n = md.ovector.len() / 2;
            if n > u32::MAX as usize {
                0
            } else {
                // At most u32::MAX, checked just above.
                #[allow(clippy::cast_possible_truncation)]
                let count = n as u32;
                count
            }
        },
        Err(_) => 0,
    }
}

/// `pcre2_get_ovector_pointer`'s body: NULL for NULL or a foreign block.
fn ovector_pointer_in<U: Unit>(p: *mut MatchData<U>, Tracked(obj): Tracked<&mut CObj<MatchData<U>>>) -> (r: *mut Pcre2Size)
    where MatchData<U>: Object,
    requires
        old(obj).ptr() == p,
    ensures
        !old(obj).is_live() ==> r@.addr == 0,
{
    match object::get_mut_in(p, Tracked(obj)) {
        Ok(md) => md.ovector.c_ptr(p),
        Err(_) => ptr::null_mut(),
    }
}

/// Which `Pcre2Size` field an accessor reads.
enum SizeField {
    StartChar,
    LeftChar,
    RightChar,
    Size,
    HeapFrames,
}

/// The size-valued accessors' shared body: 0 for NULL or a foreign block,
/// and otherwise the field `which` names.
fn size_field_in<U: Unit>(p: *const MatchData<U>, which: SizeField, Tracked(obj): Tracked<&CObj<MatchData<U>>>) -> (r: Pcre2Size)
    where MatchData<U>: Object,
    requires
        obj.ptr() == p as *mut MatchData<U>,
    ensures
        !obj.is_live() ==> r == 0,
        obj.is_live() && which is StartChar ==> r == obj.value().startchar,
        obj.is_live() && which is LeftChar ==> r == obj.value().leftchar,
        obj.is_live() && which is RightChar ==> r == obj.value().rightchar,
{
    match object::get_in(p, Tracked(obj)) {
        Ok(md) => match which {
            SizeField::StartChar => md.startchar,
            SizeField::LeftChar => md.leftchar,
            SizeField::RightChar => md.rightchar,
            SizeField::Size => {
                // The block, and the ovector's own box if it has one.
                let ovector = md.ovector.boxed_len().saturating_mul(size_of::<Pcre2Size>());
                match_data_bytes::<U>().saturating_add(ovector)
            },
            SizeField::HeapFrames => heap_size(&md.state),
        },
        Err(_) => 0,
    }
}

/// `pcre2_get_mark`'s body: NULL for NULL or a foreign block.
fn mark_in<U: Unit>(p: *const MatchData<U>, Tracked(obj): Tracked<&CObj<MatchData<U>>>) -> (r: *const U)
    where MatchData<U>: Object,
    requires
        obj.ptr() == p as *mut MatchData<U>,
    ensures
        !obj.is_live() ==> r@.addr == 0,
        obj.is_live() ==> r == obj.value().mark,
{
    match object::get_in(p, Tracked(obj)) {
        Ok(md) => md.mark,
        Err(_) => ptr::null(),
    }
}

} // verus!

verus! {

// SAFETY: #[repr(C)], and the first field is the u64 magic word, set to
// MAGIC by MatchData::new and only ever changed by object::free.
unsafe impl<U: Unit> Object for MatchData<U> {
    // Its value is the bytes below; verified code only compares it
    // (verus/theorems/SH1.md, S-cr20).
    #[verifier::external_body]
    const MAGIC: u64 = width::magic(*b"pcre3md", U::TAG);

    open spec fn spec_memctl(&self) -> Memctl {
        self.memctl
    }

    fn memctl(&self) -> Memctl {
        self.memctl
    }
}

} // verus!

#[allow(private_bounds)]
impl<U: Unit> MatchData<U> {
    /// How the last match call found its pattern, for tests.
    #[cfg(test)]
    pub(crate) fn code_key(&self) -> Option<RegistryKey> {
        self.code_key
    }

    /// A block of this width whose magic word is `magic`, for negative
    /// tests.
    #[cfg(test)]
    pub(crate) fn with_magic_as(magic: u64, pairs: usize) -> Self {
        Self::with_ovector(
            magic,
            Memctl::DEFAULT,
            Ovector::boxed(vec![PCRE2_UNSET; pairs * 2].into_boxed_slice()),
        )
    }
}

impl MatchData {
    /// An 8-bit block whose magic word is `magic`, for negative tests.
    #[cfg(test)]
    pub(crate) fn with_magic(magic: u64, pairs: usize) -> Self {
        Self::with_magic_as(magic, pairs)
    }
}

verus! {

/// The body of `pcre2_match_data_create`.
///
/// # Safety
///
/// As the exports below.
unsafe fn match_data_create<U: Unit>(
    ovecsize: u32,
    gcontext: *mut GeneralContext<U>,
) -> *mut MatchData<U> {
    // It makes no RandomState, so it skips the cancel check (cancel.rs).
    guard_unprepared(ptr::null_mut(), || {
        let g = gcontext.cast_const();
        // SAFETY: the caller contract is c_object's.
        match_data_create_in(ovecsize, g, unsafe { object::c_object(g) })
    })
}

/// The body of `pcre2_match_data_create_from_pattern`.
///
/// # Safety
///
/// As the exports below.
unsafe fn match_data_create_from_pattern<U: Unit>(
    code: *const Code<U>,
    gcontext: *mut GeneralContext<U>,
) -> *mut MatchData<U> {
    guard(ptr::null_mut(), || {
        let g = gcontext.cast_const();
        // SAFETY: the caller contract is c_code's.
        let c = unsafe { crate::code::c_code(code) };
        // SAFETY: the caller contract is c_object's.
        let gt = unsafe { object::c_object(g) };
        match_data_create_from_pattern_in(code, g, c, gt)
    })
}

/// Borrows a match data block, for the tests; `None` for NULL or a
/// foreign pointer.
///
/// # Safety
///
/// `md` is NULL or a live match data block from this library, not in use
/// elsewhere.
#[cfg(test)]
unsafe fn borrow<'a, U: Unit>(md: *mut MatchData<U>) -> Option<&'a mut MatchData<U>> {
    // SAFETY: caller contract above.
    unsafe { object::get_mut(md) }.ok()
}

/// Releases the pattern `md` holds ([`code::give_back`]): into the cache
/// of the thread freeing it when it was lent from there, so that a match
/// data made and freed per call (HAProxy's `regex_exec2`) changes no
/// reference count.
fn release_code<U: Unit>(md: &mut MatchData<U>)
    ensures
        final(md).code is None,
        final(md).lent is None,
{
    let key = md.code_key;
    if let Some(regex) = md.code.take() {
        code::give_back(regex, key);
    }
    if let Some(regex) = md.lent.take() {
        code::give_back(regex, key);
    }
    if md.alt.is_some() {
        code::drop_alt(&mut md.alt);
    }
}

/// The body of `pcre2_match_data_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn match_data_free<U: Unit>(match_data: *mut MatchData<U>) {
    guard((), || {
        // SAFETY: the caller contract is c_object_mut's (it is
        // c_object_owned's); the borrow ends before the free.
        let m = unsafe { object::c_object_mut(match_data) };
        if let Ok(md) = object::get_mut_in(match_data, m) {
            release_code(md);
            md.ovector.stash();
        }
        // SAFETY: the caller contract is c_object_owned's.
        object::free_in(match_data, unsafe { object::c_object_owned(match_data) })
    })
}

/// The body of `pcre2_get_ovector_count`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_ovector_count<U: Unit>(match_data: *mut MatchData<U>) -> u32 {
    guard(0, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        ovector_count_in(p, unsafe { object::c_object(p) })
    })
}

/// The body of `pcre2_get_ovector_pointer`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_ovector_pointer<U: Unit>(match_data: *mut MatchData<U>) -> *mut Pcre2Size {
    // Unprepared: the body reads the match data and makes no RandomState.
    guard_unprepared(ptr::null_mut(), || {
        // SAFETY: the caller contract is c_object_mut's.
        ovector_pointer_in(match_data, unsafe { object::c_object_mut(match_data) })
    })
}

/// A size-valued accessor's body.
///
/// # Safety
///
/// As the exports below.
unsafe fn size_field<U: Unit>(match_data: *mut MatchData<U>, which: SizeField) -> Pcre2Size {
    guard(0, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        size_field_in(p, which, unsafe { object::c_object(p) })
    })
}

/// The body of `pcre2_get_startchar`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_startchar<U: Unit>(match_data: *mut MatchData<U>) -> Pcre2Size {
    // SAFETY: caller contract.
    unsafe { size_field(match_data, SizeField::StartChar) }
}

/// The body of `cg_pcre2_get_leftchar`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_leftchar<U: Unit>(match_data: *mut MatchData<U>) -> Pcre2Size {
    // SAFETY: caller contract.
    unsafe { size_field(match_data, SizeField::LeftChar) }
}

/// The body of `cg_pcre2_get_rightchar`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_rightchar<U: Unit>(match_data: *mut MatchData<U>) -> Pcre2Size {
    // SAFETY: caller contract.
    unsafe { size_field(match_data, SizeField::RightChar) }
}

/// The body of `pcre2_get_mark`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_mark<U: Unit>(match_data: *mut MatchData<U>) -> *const U {
    guard(ptr::null(), || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        mark_in(p, unsafe { object::c_object(p) })
    })
}

/// The body of `pcre2_get_match_data_size`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_match_data_size<U: Unit>(match_data: *mut MatchData<U>) -> Pcre2Size {
    // SAFETY: caller contract.
    unsafe { size_field(match_data, SizeField::Size) }
}

/// The body of `pcre2_get_match_data_heapframes_size`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_match_data_heapframes_size<U: Unit>(match_data: *mut MatchData<U>) -> Pcre2Size {
    // SAFETY: caller contract.
    unsafe { size_field(match_data, SizeField::HeapFrames) }
}

} // verus!

verus! {

/// A match call whose arguments passed [`begin`].
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
pub(crate) struct MatchCall<'a, U: Unit = u8> {
    pub(crate) md: &'a mut MatchData<U>,
    pub(crate) regex: Arc<Regex<U>>,
    pub(crate) subject: &'a [U],
    /// The caller's subject pointer (recorded as the matched subject).
    pub(crate) subject_ptr: *const U,
    pub(crate) start: Pcre2Size,
    pub(crate) options: u32,
    /// The code object's header, whose recorded JIT modes decide whether
    /// a call with a JIT stack callback calls it ([`jit_stack_call`]);
    /// `None` for `pcre2_substitute`'s matches, which never do.
    pub(crate) header: Option<&'a Code<U>>,
}

/// [`begin`]'s body, over the match data's, the code's and the subject's
/// tokens. With `take`, a pattern the match data already holds for the
/// code object moves into the call rather than being shared
/// ([`code::resolve_cached_in`]). `header` is the code's header when the
/// caller has already checked it ([`code::header_in`]), which step 5 then
/// does not read again.
///
/// # Safety
///
/// `s` is the token of the subject at `subject` ([`object::c_subject`]'s
/// contract), and the caller chooses `'a` within it.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
unsafe fn begin_in<'a, U: Unit>(
    code: *const Code<U>,
    header: Option<&'a Code<U>>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    allowed: u32,
    match_data: *mut MatchData<U>,
    take: bool,
    Tracked(m): Tracked<&'a mut CObj<MatchData<U>>>,
    Tracked(c): Tracked<&'a CCode<U>>,
    Tracked(s): Tracked<&'a CSubject<U>>,
) -> (r: Result<MatchCall<'a, U>, c_int>)
    where MatchData<U>: Object,
    requires
        old(m).ptr() == match_data,
        c.ptr() == code,
        s.ptr() == subject,
        s.len() == length,
        header matches Some(h) ==> c.is_live() && *h == c.header(),
    ensures
        match_data@.addr == 0 ==> r is Err && r->Err_0 == codes::ERROR_NULL,
        match_data@.addr != 0 && old(m).magic() != MatchData::<U>::MAGIC ==> r is Err && r->Err_0
            == codes::ERROR_BADMAGIC,
        r is Ok ==> old(m).is_live() && c.is_live(),
        r matches Ok(call) ==> call.start == start_offset && call.options == options && start_offset
            <= call.subject@.len(),
        r matches Ok(call) ==> call.options & !allowed == 0,
{
    let md = object::get_mut_in(match_data, Tracked(m))?;
    // SAFETY: `s` is the subject's token, borrowed for 'a.
    match unsafe {
        check_in(code, header, subject, length, start_offset, options, allowed, &mut md.code, &mut md.lent, take, &mut md.code_key, &mut md.alt, Tracked(c), Tracked(s))
    } {
        Ok((regex, subject_slice, header)) => Ok(MatchCall {
            md,
            regex,
            subject: subject_slice,
            subject_ptr: subject,
            start: start_offset,
            options,
            header: Some(header),
        }),
        Err(rc) => {
            md.rc = rc;
            Err(rc)
        },
    }
}

/// Upstream's argument checks for a match entry point, in its order:
///
/// 1. NULL match data: `PCRE2_ERROR_NULL` (cg-pcre2 also refuses a block
///    without the match data magic word of the width,
///    `PCRE2_ERROR_BADMAGIC`);
/// 2. NULL `code`, or NULL `subject` with a non-zero length:
///    `PCRE2_ERROR_NULL` (NULL with length 0 is the empty subject);
/// 3. option bits outside `allowed`: `PCRE2_ERROR_BADOPTION`;
/// 4. `PCRE2_ZERO_TERMINATED` measured (up to the first zero unit);
///    `start_offset > length`: `PCRE2_ERROR_BADOFFSET`;
/// 5. `code` without the code magic word of the width:
///    `PCRE2_ERROR_BADMAGIC`, or `PCRE2_ERROR_BADMODE` for another
///    width's code object ([`code::mode_in`]).
///
/// From step 2 on, a failure is also recorded as the block's return code,
/// as upstream does; the ovector is never touched.
///
/// # Safety
///
/// `code` and `match_data` are NULL or live objects from this library,
/// `match_data` not in use elsewhere; `subject` points to `length` aligned
/// code units, or to a string ending in a zero unit when `length` is
/// `PCRE2_ZERO_TERMINATED`, and stays valid and unmodified for 'a.
pub(crate) unsafe fn begin<'a, U: Unit>(
    code: *const Code<U>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    allowed: u32,
    match_data: *mut MatchData<U>,
) -> (r: Result<MatchCall<'a, U>, c_int>)
    where MatchData<U>: Object,
    ensures
        r is Ok ==> code@.addr != 0,
        r matches Ok(call) ==> call.start == start_offset && call.options == options && start_offset <= call.subject@.len(),
        r matches Ok(call) ==> call.options & !allowed == 0,
{
    // SAFETY: caller contract above.
    unsafe { begin_taking(code, subject, length, start_offset, options, allowed, match_data, false) }
}

/// [`begin`]; with `take`, a pattern the match data already holds for the
/// code object moves into the call rather than being shared
/// ([`code::resolve_cached_in`]), so the match data's `code` may be `None`
/// until [`MatchCall::run_with_callout`] puts it back, or
/// [`MatchCall::fail`] does.
///
/// # Safety
///
/// As [`begin`].
#[allow(clippy::too_many_arguments)]
#[inline(always)]
unsafe fn begin_taking<'a, U: Unit>(
    code: *const Code<U>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    allowed: u32,
    match_data: *mut MatchData<U>,
    take: bool,
) -> (r: Result<MatchCall<'a, U>, c_int>)
    where MatchData<U>: Object,
    ensures
        r is Ok ==> code@.addr != 0,
        r matches Ok(call) ==> call.start == start_offset && call.options == options && start_offset <= call.subject@.len(),
        r matches Ok(call) ==> call.options & !allowed == 0,
{
    // SAFETY: caller contract above, which is c_object_mut's.
    let m = unsafe { object::c_object_mut(match_data) };
    // SAFETY: caller contract above, which is c_code's.
    let c = unsafe { code::c_code(code) };
    // SAFETY: caller contract above, which is c_subject's.
    let s = unsafe { object::c_subject(subject, length) };
    // SAFETY: the tokens are the arguments' own, borrowed for 'a.
    unsafe { begin_in(code, None, subject, length, start_offset, options, allowed, match_data, take, m, c, s) }
}

} // verus!

verus! {

/// Clears what the last call recorded and notes this call's options and
/// start (before the matcher runs). The pattern goes into the match data
/// in [`MatchCall::run_with_callout`], moved rather than cloned. The mark
/// stays: [`record_match`] sets it, except after an error before the
/// first attempt, which leaves an earlier call's mark, as libpcre2 10.49
/// does (#1766).
fn prepare_match<U: Unit>(md: &mut MatchData<U>, bits: u32, start: usize)
    requires
        bits & BY_DFA == 0,
    ensures
        final(md).options & BY_DFA == 0,
        final(md).ovector == old(md).ovector,
        final(md).subject is None,
        final(md).startchar == 0 && final(md).leftchar == 0 && final(md).rightchar == 0,
        final(md).mark == old(md).mark,
        final(md).options == bits && final(md).start_offset == start,
{
    md.subject = Subject::None;
    md.startchar = 0;
    md.leftchar = 0;
    md.rightchar = 0;
    md.options = bits;
    md.start_offset = start;
}

/// What a match call records before any engine runs (#1807): the return
/// code `PCRE2_ERROR_INTERNAL`, which `guard` also returns when the engine
/// panics, so that a panic leaves no earlier call's return code; and no
/// mark unless it points into `regex`, the call's pattern, which the
/// match data holds once the call returns. A mark into another pattern,
/// which the call may already have dropped, so goes before the engine
/// runs, not only after it ([`record_match`], `dfa::run`): a panic in
/// between never leaves a pointer into a freed pattern. A call that
/// returns sets both again, so no answer changes. The mark is usually
/// NULL, which costs one test.
#[inline(always)]
pub(crate) fn before_engine<U: Unit>(md: &mut MatchData<U>, regex: &Regex<U>)
    ensures
        final(md).rc == codes::ERROR_INTERNAL,
        final(md).mark == old(md).mark || final(md).mark@.addr == 0,
        final(md).ovector == old(md).ovector,
        final(md).options == old(md).options,
        final(md).start_offset == old(md).start_offset,
        final(md).subject == old(md).subject,
        final(md).startchar == old(md).startchar,
{
    md.rc = codes::ERROR_INTERNAL;
    if !md.mark.is_null() {
        drop_foreign_mark(md, regex);
    }
}

/// [`before_engine`]'s test of a mark that is not NULL: kept only while
/// it points into `regex`'s mark table. Cold and out of line.
#[cold]
#[inline(never)]
fn drop_foreign_mark<U: Unit>(md: &mut MatchData<U>, regex: &Regex<U>)
    ensures
        final(md).mark == old(md).mark || final(md).mark@.addr == 0,
        final(md).rc == old(md).rc,
        final(md).ovector == old(md).ovector,
        final(md).options == old(md).options,
        final(md).start_offset == old(md).start_offset,
        final(md).subject == old(md).subject,
        final(md).startchar == old(md).startchar,
{
    if crate::substitute::mark_of(regex, md.mark).is_none() {
        md.mark = ptr::null();
    }
}

/// Whether `code` is one of the errors pcre2_match gives only before its
/// first attempt, after which libpcre2 10.49 leaves the match data's mark
/// as an earlier call left it (#1766): a UTF check error
/// (`PCRE2_ERROR_UTF8_ERR1` to `PCRE2_ERROR_UTF32_ERR2`),
/// `PCRE2_ERROR_BADUTFOFFSET`, `PCRE2_ERROR_BADOFFSETLIMIT`,
/// `PCRE2_ERROR_BADOPTION`, `PCRE2_ERROR_BADOFFSET`, and the heap limit
/// checked before the first attempt. A callout can return any of them
/// too, which [`record_match`] tells apart (`MatchState::error_ran`).
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn early_error(code: c_int) -> bool {
    (codes::ERROR_UTF32_ERR2 <= code && code <= codes::ERROR_UTF8_ERR1) || code == codes::ERROR_BADUTFOFFSET
        || code == codes::ERROR_BADOFFSETLIMIT || code == codes::ERROR_BADOPTION || code
        == codes::ERROR_BADOFFSET || code == codes::ERROR_HEAPLIMIT
}

/// The mark name's first unit in the pattern's mark table, or NULL
/// (`table.as_ptr().wrapping_add(i)` for `i <= table.len()`).
///
/// The pointer is made from the whole table's, not from `table[i..]`'s:
/// a caller reads the name's length in the unit before it, as upstream
/// documents, so its provenance covers the table (Miri's aliasing
/// models).
///
/// Trusted (S-cr3): `<[U]>::as_ptr`; the pointer goes to C.
#[verifier::external_body]
#[inline(always)]
fn mark_ptr<U: Unit>(regex: &Regex<U>, mark: Option<usize>) -> *const U {
    // The table is read only for a mark: most calls have none, and its
    // line is otherwise one more cold load.
    let Some(i) = mark else { return ptr::null() };
    let table = regex.mark_table();
    if i <= table.len() { table.as_ptr().wrapping_add(i) } else { ptr::null() }
}

/// The matcher's result recorded in the match data: the return code,
/// `startchar` and the inspected span, the mark, the matched subject
/// (copied for `PCRE2_COPY_MATCHED_SUBJECT`) and the ovector protocol
/// ([`ovector_rc`]). Inlined into both of its callers: out of line, its
/// call and spills cost the matcher's path about 20 instructions.
///
/// `matcher` is whether the result is `Regex::match_deferred`'s, whose
/// error leaves a mark in the match state (`MatchState::error_mark`,
/// #1763): the last mark the matcher ran, which upstream's interpreter
/// also gives `pcre2_get_mark` after an error, a callout's
/// `PCRE2_ERROR_NOMATCH` included. A constant at each caller.
#[inline(always)]
fn record_match<U: Unit>(
    md: &mut MatchData<U>,
    result: Result<MatchOutcome, MatchError>,
    regex: &Regex<U>,
    subject_ptr: *const U,
    subject: &[U],
    bits: u32,
    matcher: bool,
) -> (r: c_int)
    requires
        result matches Err(e) ==> e.offset <= subject@.len(),
    ensures
        result matches Err(e) ==> final(md).startchar <= subject@.len(),
        final(md).rc == r,
        final(md).options & crate::matching::BY_DFA == old(md).options & crate::matching::BY_DFA,
        result matches Err(e) ==> r == e.code && final(md).startchar == e.offset && final(md).ovector
            == old(md).ovector,
        result matches Ok(o) ==> final(md).startchar == o.startchar,
        result matches Ok(o) ==> (o.status is NoMatch ==> r == codes::ERROR_NOMATCH && final(md).ovector
            == old(md).ovector),
        result matches Ok(o) ==> (o.status is Partial ==> r == codes::ERROR_PARTIAL && final(md).ovector
            == old(md).ovector),
        cg_pcre2::driver::ov_within(old(md).ovector@, final(md).ovector@, subject@.len() as int),
{
    let rc = match result {
        Ok(outcome) => {
            md.startchar = outcome.startchar;
            md.leftchar = outcome.leftchar;
            md.rightchar = outcome.rightchar;
            md.mark = mark_ptr(regex, outcome.mark);
            let borrowed = Subject::Borrowed { ptr: subject_ptr, len: subject.len() };
            match outcome.status {
                MatchStatus::Matched => {
                    let ghost before = md.ovector@;
                    let count = capture_count_of(regex);
                    let rc = ovector_rc(md.ovector.as_mut_slice(), outcome.captures, count);
                    proof {
                        let lo = 2 * (outcome.captures as int);
                        let hi = 2 * ovector_groups(before.len() as int, count);
                        assert forall|i: int| 0 <= i < md.ovector@.len() && #[trigger] md.ovector@[i] != before[i] implies cg_pcre2::driver::pair_within(md.ovector@, i / 2, subject@.len() as int) by {
                            let g = i / 2;
                            assert(lo <= i < hi);
                            assert(lo <= 2 * g && 2 * g + 1 < hi);
                            assert(md.ovector@[2 * g] == PCRE2_UNSET);
                            assert(md.ovector@[2 * g + 1] == PCRE2_UNSET);
                            assert(hi <= md.ovector@.len());
                            assert(PCRE2_UNSET == cg_pcre2::options::UNSET);
                        }
                    }
                    if bits & COPY_MATCHED_SUBJECT != 0 {
                        match copy_subject(subject) {
                            Some(copy) => md.subject = Subject::Owned(copy),
                            None => {
                                md.rc = codes::ERROR_NOMEMORY;
                                return codes::ERROR_NOMEMORY;
                            },
                        }
                    } else {
                        md.subject = borrowed;
                    }
                    rc
                },
                MatchStatus::Partial => {
                    md.subject = borrowed;
                    codes::ERROR_PARTIAL
                },
                MatchStatus::NoMatch => {
                    md.subject = borrowed;
                    codes::ERROR_NOMATCH
                },
            }
        },
        Err(e) => {
            md.startchar = e.offset;
            // #1766: an error before the first attempt keeps the mark an
            // earlier call left; a callout's return of the same code, after
            // the matcher's checks, does not. Only a mark into this
            // pattern's table is kept: the match data holds this pattern
            // from here on, and another pattern's may be freed (the
            // invariant on `MatchData::mark`).
            if matcher && md.state.error_ran() {
                md.mark = mark_ptr(regex, md.state.error_mark());
            } else if !early_error(e.code) {
                md.mark = if matcher {
                    mark_ptr(regex, md.state.error_mark())
                } else {
                    ptr::null()
                };
            } else if crate::substitute::mark_of(regex, md.mark).is_none() {
                md.mark = ptr::null();
            }
            e.code
        },
    };
    md.rc = rc;
    rc
}

impl<U: Unit> MatchCall<'_, U> {
    /// Runs the matcher, calling the match context's callout if one is set
    /// (`callout.rs`), and records the outcome in the match data: the
    /// return code, `startchar`, the mark, the matched subject (copied for
    /// `PCRE2_COPY_MATCHED_SUBJECT`) and the ovector protocol.
    pub(crate) fn run_with_callout(
        self,
        options: &MatchOptions,
        callout: CalloutHook,
    ) -> (r: c_int)
        requires
            self.options & BY_DFA == 0,
        ensures
            cg_pcre2::driver::ov_within(old(self.md).ovector@, final(self.md).ovector@, self.subject@.len() as int),
    {
        let (bits, start, subject, subject_ptr) = (self.options, self.start, self.subject, self.subject_ptr);
        let regex = self.regex;
        let md = self.md;
        prepare_match(md, bits, start);
        let result = crate::width::run_match::<U>(
            &regex,
            subject,
            start,
            options,
            &mut md.state,
            md.ovector.as_mut_slice(),
            callout,
        );
        let ghost mid = md.ovector@;
        let mut rc = record_match(md, result, &regex, subject_ptr, subject, bits, true);
        proof {
            cg_pcre2::driver::lemma_ov_within_chain(old(self.md).ovector@, mid, md.ovector@, subject@.len() as int);
        }
        // A match whose groups the linear engine takes from its span (CAP)
        // has pair 0 alone so far: its groups are written here, after the
        // matcher's frame is gone (`Regex::match_deferred`).
        if regex.deferred_pending(&md.state) {
            let ghost recorded = md.ovector@;
            rc = write_deferred(md, &regex, rc, subject);
            proof {
                cg_pcre2::driver::lemma_ov_within_chain(old(self.md).ovector@, recorded, md.ovector@, subject@.len() as int);
            }
        }
        // The match data holds the pattern from here on (moved, so no
        // reference count changes when `begin_taking` took it out).
        md.code = Some(regex);
        rc
    }
}

/// The call answered by the pattern's native code alone
/// (`Regex::match_native`), recorded in the match data as
/// [`MatchCall::run_with_callout`] records the matcher's outcome: the
/// return code, or `None` for the matcher (having written only the
/// ovector, as `Regex::match_native` may).
///
/// A call of its own, so that a call the entry does not take pays only
/// [`match_entry`]'s `Regex::native_may` check: inlined, the entry's
/// code (about 800 instructions) grows the frame of the matcher's path,
/// and its spills run on every call, also on those it does not take.
/// A callout handler in the match context is never skipped here: a
/// pattern with callout points gets no linear program (`engine`'s
/// `for_linear`), so it has no code this entry runs (docs/jit.md JS8).
#[inline(never)]
fn try_native<U: Unit>(
    md: &mut MatchData<U>,
    regex: &Regex<U>,
    subject: &[U],
    subject_ptr: *const U,
    start: Pcre2Size,
    bits: u32,
    options: &MatchOptions,
) -> (r: Option<c_int>)
    requires
        bits & BY_DFA == 0,
        options.options & !PUBLIC_MATCH_OPTIONS == 0,
        start <= subject@.len(),
    ensures
        cg_pcre2::driver::ov_within(old(md).ovector@, final(md).ovector@, subject@.len() as int),
{
    let r = crate::width::run_native::<U>(regex, subject, start, options, md.ovector.as_mut_slice());
    match r {
        Some(result) => {
            prepare_match(md, bits, start);
            let ghost mid = md.ovector@;
            let rc = record_match(md, result, regex, subject_ptr, subject, bits, false);
            proof {
                cg_pcre2::driver::lemma_ov_within_chain(old(md).ovector@, mid, md.ovector@, subject@.len() as int);
            }
            Some(rc)
        },
        None => None,
    }
}

/// [`try_native`] for the backtracking JIT's lean entry
/// (`Regex::match_bt_lean`, BT-E): the call recorded in the match data as
/// [`MatchCall::run_with_callout`] records the matcher's outcome, or `None`
/// for the matcher (having written only the ovector, as the entry may).
/// Out of line, as [`try_native`]. A callout handler in the match context
/// never runs here: native code steps over a callout point as with no
/// callout function (BT-callout-nop, #1831), so with one set (`hooked`)
/// a pattern with callout points goes to the matcher, which calls it
/// (docs/jit.md JS8). The lean entry takes no program with a callout
/// point anyway (`vm::bt::has_look`); the test keeps the rule in one
/// place for every native route.
#[inline(never)]
// Eight arguments: the call's seven plus `hooked` (BT-callout-nop);
// a struct of them would be built on every match call's path.
#[allow(clippy::too_many_arguments)]
fn try_bt_lean<U: Unit>(
    md: &mut MatchData<U>,
    regex: &Regex<U>,
    subject: &[U],
    subject_ptr: *const U,
    start: Pcre2Size,
    bits: u32,
    options: &MatchOptions,
    hooked: bool,
) -> (r: Option<c_int>)
    requires
        bits & BY_DFA == 0,
    ensures
        cg_pcre2::driver::ov_within(old(md).ovector@, final(md).ovector@, subject@.len() as int),
{
    if crate::width::native_off() || (hooked && !regex.callouts().is_empty()) {
        return None;
    }
    match regex.match_bt_lean(subject, start, options, &mut md.state, md.ovector.as_mut_slice()) {
        Some(result) => {
            prepare_match(md, bits, start);
            let ghost mid = md.ovector@;
            let rc = record_match(md, result, regex, subject_ptr, subject, bits, false);
            proof {
                cg_pcre2::driver::lemma_ov_within_chain(old(md).ovector@, mid, md.ovector@, subject@.len() as int);
            }
            Some(rc)
        },
        None => None,
    }
}

/// [`try_native`] for a call the fast route takes ([`Regex::match_fast`],
/// `run_begun`'s route 2): the return code, recorded as [`record_match`]
/// records a match or a miss with no mark, or `None` for the entry and the
/// matcher. The route has written the ovector as [`ovector_rc`] leaves it
/// ([`cg_pcre2::FastOut`]), so only the fields are set here. A call that copies
/// the matched subject takes the full path.
#[inline(never)]
fn fast_route<U: Unit>(
    md: &mut MatchData<U>,
    regex: &Regex<U>,
    subject: &[U],
    subject_ptr: *const U,
    start: Pcre2Size,
    bits: u32,
    options: &MatchOptions,
) -> (r: Option<c_int>)
    ensures
        cg_pcre2::driver::ov_within(old(md).ovector@, final(md).ovector@, subject@.len() as int),
        r matches Some(rc) ==> final(md).rc == rc && final(md).startchar <= subject@.len(),
{
    if bits & COPY_MATCHED_SUBJECT != 0 {
        return None;
    }
    match crate::width::run_fast::<U>(regex, subject, start, options, md.ovector.as_mut_slice()) {
        Some(fo) => {
            md.subject = Subject::Borrowed { ptr: subject_ptr, len: subject.len() };
            md.startchar = fo.start;
            md.leftchar = fo.left;
            md.rightchar = fo.right;
            md.mark = ptr::null();
            md.options = bits;
            md.start_offset = start;
            md.rc = fo.rc;
            Some(fo.rc)
        },
        None => None,
    }
}

/// Whether the copy of the gate's reject test that the match data's cache
/// handed out with the pattern ([`code::md_quick`]) rules the call out.
/// Out of line, so that a call without a copy pays only its flag's test.
#[inline(never)]
fn quick_rejects<U: Unit>(
    alt: &Option<Box<code::MdCache<U>>>,
    regex: &Arc<Regex<U>>,
    subject: &[U],
    start: usize,
    options: &MatchOptions,
) -> bool {
    match code::md_quick_now(alt, regex) {
        Some(q) => {
            let r = q.rejects(subject, start, options);
            if r {
                note_quick();
            }
            r
        },
        None => false,
    }
}

/// Counts a call the gate's copy ruled out ([`quick_rejects`]): nothing
/// in a shipped build; in a test build, the thread's count
/// (`quick_rejections_for_tests`).
#[cfg(not(test))]
#[inline(always)]
fn note_quick() {
}

/// [`note_quick`] in a test build: counts on the thread.
#[cfg(test)]
#[verifier::external_body]
fn note_quick() {
    QUICK.with(|c| c.set(c.get() + 1));
}

/// Where the tests make the engine panic, right after [`before_engine`]
/// (#1807): nothing in a shipped build.
#[cfg(not(test))]
#[inline(always)]
pub(crate) fn engine_hook() {
}

/// [`engine_hook`] in a test build: panics once if this thread's test
/// asked for it (`panic_engine_for_tests`).
#[cfg(test)]
#[verifier::external_body]
pub(crate) fn engine_hook() {
    if ENGINE_PANIC.with(|f| f.replace(false)) {
        panic!("forced engine panic (test hook)");
    }
}

/// A call the gate ruled out (`Regex::native_ready_at`), recorded as
/// [`fast_route`] records a miss.
#[inline(always)]
fn record_gate_miss<U: Unit>(md: &mut MatchData<U>, subject: &[U], subject_ptr: *const U, start: Pcre2Size, bits: u32) -> (r: c_int)
    ensures
        final(md).ovector == old(md).ovector,
        final(md).rc == r,
{
    md.subject = Subject::Borrowed { ptr: subject_ptr, len: subject.len() };
    md.startchar = 0;
    md.leftchar = 0;
    md.rightchar = 0;
    md.mark = ptr::null();
    md.options = bits;
    md.start_offset = start;
    md.rc = codes::ERROR_NOMATCH;
    codes::ERROR_NOMATCH
}

impl<U: Unit> MatchCall<'_, U> {
    /// Records a failure before the match runs: the return code `rc`, and
    /// the pattern back in the match data if [`begin_taking`] took it. The
    /// mark stays only while it points into the pattern the match data
    /// then holds (#1766): an earlier call's other pattern may be freed.
    pub(crate) fn fail(self, rc: c_int) -> c_int {
        if self.md.code.is_none() {
            self.md.code = Some(self.regex);
        }
        let keep = match &self.md.code {
            Some(held) => crate::substitute::mark_of(held, self.md.mark).is_some(),
            None => false,
        };
        if !keep {
            self.md.mark = ptr::null();
        }
        self.md.rc = rc;
        rc
    }
}


/// Steps 2 to 5 of [`begin`], over the code's and the subject's tokens.
/// `held`, `take` and `key` are the match data's pattern, whether to take
/// it, and how it was found, which step 5 reuses when it can
/// ([`code::resolve_cached_in`]); the result carries the key for the
/// pattern it gives. `header` is the code's, already checked, or `None` for
/// step 5 to check it.
///
/// # Safety
///
/// `s` is the token of the subject at `subject` ([`object::c_subject`]'s
/// contract), and the caller chooses `'a` within it.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[inline(always)]
unsafe fn check_in<'a, U: Unit>(
    code: *const Code<U>,
    header: Option<&'a Code<U>>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    allowed: u32,
    held: &mut Option<Arc<Regex<U>>>,
    lent: &mut Option<Arc<Regex<U>>>,
    take: bool,
    key: &mut Option<RegistryKey>,
    alt: &mut Option<Box<code::MdCache<U>>>,
    Tracked(c): Tracked<&'a CCode<U>>,
    Tracked(s): Tracked<&'a CSubject<U>>,
) -> (r: Result<(Arc<Regex<U>>, &'a [U], &'a Code<U>), c_int>)
    requires
        c.ptr() == code,
        s.ptr() == subject,
        s.len() == length,
        header matches Some(h) ==> c.is_live() && *h == c.header(),
    ensures
        code@.addr == 0 || (subject@.addr == 0 && length != 0) ==> r == Err::<(Arc<Regex<U>>, &'a [U], &'a Code<U>), c_int>(codes::ERROR_NULL),
        !(code@.addr == 0 || (subject@.addr == 0 && length != 0)) && options & !allowed != 0 ==> r == Err::<(Arc<Regex<U>>, &'a [U], &'a Code<U>), c_int>(codes::ERROR_BADOPTION),
        r matches Ok((_, sl, _)) ==> c.is_live() && start_offset <= sl@.len() && options & !allowed == 0,
        r matches Ok((_, sl, _)) ==> (subject@.addr != 0 && length != PCRE2_UNSET ==> sl@.len() == length),
        r matches Ok((_, sl, _)) ==> (subject@.addr == 0 ==> sl@.len() == 0),
{
    // A checked header is a non-NULL code object's (`header_in`).
    if (header.is_none() && code.is_null()) || (subject.is_null() && length != 0) {
        return Err(codes::ERROR_NULL);
    }
    if options & !allowed != 0 {
        return Err(codes::ERROR_BADOPTION);
    }
    let subject: &[U] = if subject.is_null() {
        &[]
    } else if length == PCRE2_UNSET {
        // SAFETY: with PCRE2_ZERO_TERMINATED the token's contract gives a
        // string ending in a zero unit (not NULL here).
        unsafe { object::c_subject_units(subject, Tracked(s)) }
    } else if width::byte_len::<U>(length).is_none() {
        // No buffer is that long; upstream would read past the end.
        return Err(codes::ERROR_BADDATA);
    } else {
        // SAFETY: the token's contract gives `length` readable, aligned
        // units at `subject` (not NULL here), and their size is at most
        // isize::MAX bytes (checked just above).
        unsafe { object::c_subject_slice(subject, length, Tracked(s)) }
    };
    if start_offset > subject.len() {
        return Err(codes::ERROR_BADOFFSET);
    }
    let header = match header {
        Some(h) => h,
        None => match code::header_in(code, Tracked(c)) {
            Ok(h) => h,
            Err(rc) => return Err(code::mode_in(code, rc, Tracked(c))),
        },
    };
    let regex = match code::resolve_cached_md(code, header, held, lent, take, key, alt, Tracked(c)) {
        Ok(x) => x,
        Err(rc) => return Err(code::mode_in(code, rc, Tracked(c))),
    };
    Ok((regex, subject, header))
}

/// A copy of the subject for `PCRE2_COPY_MATCHED_SUBJECT`; `None` if
/// memory runs out.
pub(crate) fn copy_subject<U: Copy>(subject: &[U]) -> (r: Option<Box<[U]>>)
    ensures
        r matches Some(b) ==> b@ == subject@,
{
    let mut v = Vec::new();
    if vec_try_reserve(&mut v, subject.len()).is_err() {
        return None;
    }
    object::vec_extend(&mut v, subject);
    object::boxed(v)
}

/// The ovector protocol after a complete match (design 3.3): pairs for
/// groups above the highest one set, up to the pattern's group count, are
/// `PCRE2_UNSET` where they fit; the return code is the number of pairs
/// set, or 0 when they do not all fit.
fn ovector_rc(ovector: &mut [Pcre2Size], captures: u32, capture_count: u32) -> (r: c_int)
    ensures
        final(ovector)@.len() == old(ovector)@.len(),
        r == (if captures as int > old(ovector)@.len() / 2 || captures as int > i32::MAX { 0 } else { captures as int }),
        forall|i: int| 0 <= i < old(ovector)@.len() ==> #[trigger] final(ovector)@[i] == (
            if 2 * (captures as int) <= i < 2 * ovector_groups(old(ovector)@.len() as int, capture_count) {
                PCRE2_UNSET
            } else {
                old(ovector)@[i]
            }),
{
    let pairs = ovector.len() / 2;
    let set = captures as usize;
    let groups = if (capture_count as usize) < pairs { capture_count as usize + 1 } else { pairs };
    let from = set.saturating_mul(2);
    let to = groups * 2;
    if from <= to {
        let mut i = from;
        while i < to && i < ovector.len()
            invariant
                from <= i <= to,
                to <= ovector@.len(),
                ovector@.len() == old(ovector)@.len(),
                forall|j: int| 0 <= j < ovector@.len() ==> #[trigger] ovector@[j] == (
                    if from <= j < i { PCRE2_UNSET } else { old(ovector)@[j] }),
            decreases to - i,
        {
            ovector[i] = PCRE2_UNSET;
            i += 1;
        }
    }
    if set > pairs || set > i32::MAX as usize {
        0
    } else {
        // At most i32::MAX, checked just above.
        #[allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]
        let rc = set as c_int;
        rc
    }
}

/// The number of pairs [`ovector_rc`] covers: the pattern's groups and
/// the whole match, at most the ovector's pairs.
pub(crate) open spec fn ovector_groups(len: int, capture_count: u32) -> int {
    if capture_count as int + 1 <= len / 2 { capture_count as int + 1 } else { len / 2 }
}

/// The checks and the matcher behind `pcre2_match` (and `pcre2_jit_match`,
/// with its narrower `allowed` mask). After [`begin`]'s checks the match
/// context is read: NULL means the default limits, and a pointer without
/// the match context magic word of the width is `PCRE2_ERROR_BADMAGIC`,
/// recorded in the match data like the other argument errors.
///
/// # Safety
///
/// As [`begin`]; `mcontext` is NULL or a live match context from this
/// library.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(crate) unsafe fn match_entry<U: Unit>(
    code: *const Code<U>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    allowed: u32,
    match_data: *mut MatchData<U>,
    mcontext: *const MatchContext<U>,
) -> c_int
    requires
        allowed & BY_DFA == 0,
        allowed & !PUBLIC_MATCH_OPTIONS == 0,
 {
    // SAFETY: caller contract above.
    let begun = unsafe {
        begin_taking(
            code,
            subject,
            length,
            start_offset,
            options,
            allowed,
            match_data,
            true,
        )
    };
    proof {
        if begun is Ok {
            lemma_allowed_clears(begun->Ok_0.options, allowed);
            lemma_allowed_within(begun->Ok_0.options, allowed);
        }
    }
    // SAFETY: caller contract above.
    unsafe { run_begun(begun, options, mcontext, false) }
}

/// [`match_entry`] for a code object whose header the caller has checked
/// ([`code::header_in`], with its token `c`), as `pcre2_jit_match` does to
/// read the recorded modes: the header is not read again.
///
/// # Safety
///
/// As [`match_entry`].
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(crate) unsafe fn match_entry_checked<'a, U: Unit>(
    code: *const Code<U>,
    header: &'a Code<U>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    allowed: u32,
    match_data: *mut MatchData<U>,
    mcontext: *const MatchContext<U>,
    Tracked(c): Tracked<&'a CCode<U>>,
) -> c_int
    requires
        c.ptr() == code,
        c.is_live(),
        *header == c.header(),
        allowed & BY_DFA == 0,
        allowed & !PUBLIC_MATCH_OPTIONS == 0,
{
    // SAFETY: caller contract above, which is c_object_mut's.
    let m = unsafe { object::c_object_mut(match_data) };
    // SAFETY: caller contract above, which is c_subject's.
    let s = unsafe { object::c_subject(subject, length) };
    // SAFETY: the tokens are the arguments' own, borrowed for 'a.
    let begun = unsafe {
        begin_in(code, Some(header), subject, length, start_offset, options, allowed, match_data, true, m, Tracked(c), s)
    };
    proof {
        if begun is Ok {
            lemma_allowed_clears(begun->Ok_0.options, allowed);
            lemma_allowed_within(begun->Ok_0.options, allowed);
        }
    }
    // SAFETY: caller contract above.
    unsafe { run_begun(begun, options, mcontext, true) }
}

/// Calls the match context's JIT stack callback (`pcre2_jit_stack_assign`)
/// where upstream's `pcre2_jit_match` would: on a `pcre2_jit_match` call
/// (`jit`, whose mode the caller checked), and on a `pcre2_match` call
/// whose mode `pcre2_jit_compile` recorded and whose options upstream's
/// JIT takes (`PUBLIC_JIT_MATCH_OPTIONS`, which has no `PCRE2_NO_JIT`)
/// and that upstream's argument checks let reach its JIT branch
/// ([`refused_before_jit`]). A context without a callback costs one test:
/// the rest is out of line ([`jit_stack_call_set`]).
#[allow(clippy::single_match)] // Verus takes `match`, not `if let`.
#[inline(always)]
fn jit_stack_call<U: Unit>(
    hook: context::JitHook<U>,
    header: Option<&Code<U>>,
    regex: &Regex<U>,
    match_options: &MatchOptions,
    options: u32,
    jit: bool,
) {
    match hook.f {
        Some(f) => jit_stack_call_set(f, hook.data, header, regex, match_options, options, jit),
        None => {},
    }
}

/// [`jit_stack_call`] for a context with a callback.
#[cold]
#[inline(never)]
fn jit_stack_call_set<U: Unit>(
    f: crate::jit::JitCallbackPtr<U>,
    data: *mut c_void,
    header: Option<&Code<U>>,
    regex: &Regex<U>,
    match_options: &MatchOptions,
    options: u32,
    jit: bool,
) {
    let runs = jit || match header {
        Some(h) => options & !cg_pcre2::options::PUBLIC_JIT_MATCH_OPTIONS == 0
            && code::header_modes(h) & crate::jit::mode_for(options) != 0
            && !refused_before_jit(regex.info().all_options, options, match_options.limits.offset_limit),
        None => false,
    };
    if runs {
        crate::callout::call_jit_stack(f, data);
    }
}

/// The argument checks upstream's `pcre2_match` makes before its JIT branch
/// that cg-pcre2 makes later, in the driver (`check_args`): partial
/// matching with `PCRE2_ENDANCHORED`, and an offset limit on a pattern
/// compiled without `PCRE2_USE_OFFSET_LIMIT`. Such a call is refused with
/// no callback call, as upstream's.
#[inline(always)]
fn refused_before_jit(compile_options: u32, options: u32, offset_limit: usize) -> bool {
    (options & (PARTIAL_HARD | PARTIAL_SOFT) != 0 && (compile_options | options) & ENDANCHORED != 0)
        || (offset_limit != PCRE2_UNSET && compile_options & USE_OFFSET_LIMIT == 0)
}

/// The rest of a match entry once [`begin`]'s checks are done: the match
/// context's options, the pattern's native code when it answers the call,
/// else the matcher with the context's callout. With `jit` (a `pcre2_jit_match`
/// call), a pattern with no linear program may take the backtracking
/// JIT's lean entry (BT-E, [`try_bt_lean`]).
///
/// # Safety
///
/// `mcontext` is NULL or a live match context from this library.
#[allow(clippy::single_match)] // Verus takes `match`, not `if let`.
#[inline(always)]
unsafe fn run_begun<U: Unit>(
    begun: Result<MatchCall<'_, U>, c_int>,
    options: u32,
    mcontext: *const MatchContext<U>,
    jit: bool,
) -> c_int
    requires
        begun matches Ok(call) ==> call.options & BY_DFA == 0,
        begun matches Ok(call) ==> options & !PUBLIC_MATCH_OPTIONS == 0 && call.start <= call.subject@.len(),
{
    match begun {
        // SAFETY: caller contract above.
        Ok(call) => match unsafe { context::match_options(mcontext, options) } {
            Ok((match_options, cx)) => {
                // No route has run yet; every one records the call (#1807).
                before_engine(&mut *call.md, &call.regex);
                engine_hook();
                // Everything the call takes from the context is read before
                // the JIT stack callback, which may change or free it, as
                // upstream's `pcre2_jit_match` reads it first.
                let callout = context::callout_of(cx);
                let jit_stack = context::jit_stack_of(cx);
                jit_stack_call(jit_stack, call.header, &call.regex, &match_options, call.options, jit);
                // The copy of the gate's reject test the match data's cache
                // handed out with the pattern, before anything reads the
                // pattern: most of PHP's router's calls end here (#1337).
                if code::md_state(&call.md.alt) == code::Q_COPY && quick_rejects(&call.md.alt, &call.regex, call.subject, call.start, &match_options) {
                    let rc = record_gate_miss(&mut *call.md, call.subject, call.subject_ptr, call.start, call.options);
                    call.md.code = Some(call.regex);
                    return rc;
                }
                // The pattern's native code, when its ready word takes the
                // call (`Regex::native_ready`): one load and compare. A
                // pattern with no mapper is one bit of the word, tested
                // first, so its calls pay one test. A call to an entry of
                // kind 5 or 6 goes to [`fast_route`] first
                // (`NativeWord::fast`): `takes` turns it away, so a call
                // to any other entry pays no test for the route.
                let (word, rejected) = call.regex.native_ready_at(call.subject, call.start, &match_options);
                // A call the gate rules out (most of PHP's router's calls),
                // before any route.
                if rejected {
                    if code::md_state(&call.md.alt) == code::Q_UNKNOWN {
                        code::md_note_quick(&mut call.md.alt, &call.regex);
                    }
                    let rc = record_gate_miss(&mut *call.md, call.subject, call.subject_ptr, call.start, call.options);
                    call.md.code = Some(call.regex);
                    return rc;
                }
                if word.mapped() && (word.takes(call.options) || word.fast(call.options)) {
                    // The dense route turns a long rest it never walks away
                    // first (`Regex::dense_declines`).
                    if !word.takes(call.options) && !(word.dense() && call.regex.dense_declines(call.subject.len() - call.start)) {
                        match fast_route(
                            &mut *call.md,
                            &call.regex,
                            call.subject,
                            call.subject_ptr,
                            call.start,
                            call.options,
                            &match_options,
                        ) {
                            Some(rc) => {
                                call.md.code = Some(call.regex);
                                return rc;
                            },
                            None => {},
                        }
                    }
                    // The dense route's word (kind 7) has no entry to try.
                    if !word.dense() {
                        match try_native(
                            &mut *call.md,
                            &call.regex,
                            call.subject,
                            call.subject_ptr,
                            call.start,
                            call.options,
                            &match_options,
                        ) {
                            Some(rc) => {
                                call.md.code = Some(call.regex);
                                return rc;
                            },
                            None => {},
                        }
                    }
                }
                // Else the matcher: the ready word is published whenever
                // the entry's state changes, so a call it turns away is
                // one the entry does not take, but for a call racing the
                // publication, which the matcher answers the same. The
                // matcher may make a RandomState (guard_unprepared), and so
                // may the ask, which may build the automaton: both run
                // after the prepare.
                match word.mapped() {
                    true => {
                        crate::prepare_cancel();
                        // A call the entry did not take asks for its code
                        // (`Regex::native_ask`): the eighth after
                        // `pcre2_jit_compile` decides it, out of line.
                        call.regex.native_ask(call.subject, call.start, &match_options);
                    },
                    false => {
                        // `pcre2_jit_match` only (`jit`, a constant where
                        // this inlines, so `pcre2_match` has no added test):
                        // the backtracking JIT's lean entry (BT-E).
                        if jit && call.regex.bt_lean_ready() {
                            match try_bt_lean(
                                &mut *call.md,
                                &call.regex,
                                call.subject,
                                call.subject_ptr,
                                call.start,
                                call.options,
                                &match_options,
                                callout.f.is_some(),
                            ) {
                                Some(rc) => {
                                    call.md.code = Some(call.regex);
                                    return rc;
                                },
                                None => {},
                            }
                        }
                        // A pattern without native code keeps a copy of its
                        // gate's reject test too, once its entry is decided
                        // (httpd's mod_rewrite, #1281).
                        if code::md_state(&call.md.alt) == code::Q_UNKNOWN {
                            code::md_note_quick(&mut call.md.alt, &call.regex);
                        }
                        crate::prepare_cancel()
                    },
                }
                call.run_with_callout(&match_options, callout)
            },
            Err(rc) => call.fail(rc),
        },
        Err(rc) => rc,
    }
}

/// The body of `pcre2_match`.
///
/// # Safety
///
/// As the exports below.
unsafe fn match_<U: Unit>(
    code: *const Code<U>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    match_data: *mut MatchData<U>,
    mcontext: *mut MatchContext<U>,
) -> c_int {
    guard_unprepared(codes::ERROR_INTERNAL, || {
        proof {
            assert(PUBLIC_MATCH_OPTIONS & BY_DFA == 0) by (compute);
            assert(PUBLIC_MATCH_OPTIONS & !PUBLIC_MATCH_OPTIONS == 0) by (compute);
        }
        // SAFETY: caller contract.
        unsafe {
            match_entry(
                code,
                subject,
                length,
                start_offset,
                options,
                PUBLIC_MATCH_OPTIONS,
                match_data,
                mcontext.cast_const(),
            )
        }
    })
}


/// [`MatchCall::run_with_callout`]'s groups for a match whose groups the
/// linear engine takes from its span (`Regex::write_deferred`) and
/// `subject`, within it: `rc`, the recorded return code, unless writing
/// them fails. Cold and out of line.
#[cold]
#[inline(never)]
fn write_deferred<U: Unit>(md: &mut MatchData<U>, regex: &Regex<U>, rc: c_int, subject: &[U]) -> (r: c_int)
    ensures
        cg_pcre2::driver::ov_within(old(md).ovector@, final(md).ovector@, subject@.len() as int),
{
    match regex.write_deferred(&mut md.state, rc >= 0, md.ovector.as_mut_slice(), subject) {
        Ok(()) => rc,
        // Recorded as [`record_match`] records an error, so the match
        // data no longer claims the match (the substring functions read
        // `md.rc`).
        Err(e) => {
            md.startchar = e.offset;
            md.rc = e.code;
            e.code
        },
    }
}
} // verus!

width::exports! {
    /// `pcre2_match_data *pcre2_match_data_create(uint32_t ovecsize, pcre2_general_context *gcontext)`
    ///
    /// `ovecsize` 0 is treated as 1 and values above 65535 are capped, as
    /// upstream. The block comes from `gcontext`'s allocator (libc's for
    /// NULL). Returns NULL if memory runs out or `gcontext` is foreign (or
    /// of another width).
    ///
    /// # Safety
    ///
    /// `gcontext` is NULL or a live general context from this library.
    fn match_data_create [
        pcre2_match_data_create_8,
        pcre2_match_data_create_16,
        pcre2_match_data_create_32
    ] (ovecsize: u32, gcontext: *mut GeneralContext<U>) -> *mut MatchData<U>;

    /// `pcre2_match_data *pcre2_match_data_create_from_pattern(const pcre2_code *code,
    ///   pcre2_general_context *gcontext)`
    ///
    /// One pair per capture group plus one for the whole match. The block
    /// comes from `gcontext`'s allocator, or the code's when `gcontext` is
    /// NULL, as upstream. NULL for a NULL (or foreign) `code` or
    /// `gcontext`.
    ///
    /// # Safety
    ///
    /// `code` is NULL or a live code object from this library; `gcontext`
    /// is NULL or a live general context from this library.
    fn match_data_create_from_pattern [
        pcre2_match_data_create_from_pattern_8,
        pcre2_match_data_create_from_pattern_16,
        pcre2_match_data_create_from_pattern_32
    ] (code: *const Code<U>, gcontext: *mut GeneralContext<U>) -> *mut MatchData<U>;

    /// `void pcre2_match_data_free(pcre2_match_data *match_data)`
    ///
    /// NULL is accepted; a pointer without the match data magic word of
    /// the width is ignored.
    ///
    /// # Safety
    ///
    /// `match_data` is NULL or a match data block from this library that
    /// is not in use.
    fn match_data_free [
        pcre2_match_data_free_8,
        pcre2_match_data_free_16,
        pcre2_match_data_free_32
    ] (match_data: *mut MatchData<U>);

    /// `uint32_t pcre2_get_ovector_count(pcre2_match_data *match_data)`
    ///
    /// # Safety
    ///
    /// `match_data` is a live match data block from this library.
    fn get_ovector_count [
        pcre2_get_ovector_count_8,
        pcre2_get_ovector_count_16,
        pcre2_get_ovector_count_32
    ] (match_data: *mut MatchData<U>) -> u32;

    /// `PCRE2_SIZE *pcre2_get_ovector_pointer(pcre2_match_data *match_data)`
    ///
    /// The offsets are in code units of the width.
    ///
    /// # Safety
    ///
    /// `match_data` is a live match data block from this library. The
    /// returned pointer is valid until the block is freed.
    fn get_ovector_pointer [
        pcre2_get_ovector_pointer_8,
        pcre2_get_ovector_pointer_16,
        pcre2_get_ovector_pointer_32
    ] (match_data: *mut MatchData<U>) -> *mut Pcre2Size;

    /// `PCRE2_SIZE pcre2_get_startchar(pcre2_match_data *match_data)`
    ///
    /// # Safety
    ///
    /// `match_data` is a live match data block from this library.
    fn get_startchar [pcre2_get_startchar_8, pcre2_get_startchar_16, pcre2_get_startchar_32]
        (match_data: *mut MatchData<U>) -> Pcre2Size;

    /// `PCRE2_SIZE cg_pcre2_get_leftchar(pcre2_match_data *match_data)`, a
    /// cg-pcre2 addition (`CG_PCRE2_0`): the offset of the leftmost code unit the
    /// last match or partial match inspected, which lookbehinds and `\b`
    /// can put before `ovector[0]` (upstream's private `leftchar`, which
    /// `pcre2test` shows with `allusedtext`). 0 after any other result, and
    /// for a NULL or foreign block.
    ///
    /// # Safety
    ///
    /// `match_data` is a live match data block from this library.
    fn get_leftchar [cg_pcre2_get_leftchar_8, cg_pcre2_get_leftchar_16, cg_pcre2_get_leftchar_32]
        (match_data: *mut MatchData<U>) -> Pcre2Size;

    /// `PCRE2_SIZE cg_pcre2_get_rightchar(pcre2_match_data *match_data)`, a
    /// cg-pcre2 addition (`CG_PCRE2_0`): one past the rightmost code unit the
    /// last match or partial match inspected, which lookaheads can put
    /// after `ovector[1]` (upstream's private `rightchar`). 0 after any
    /// other result, and for a NULL or foreign block.
    ///
    /// # Safety
    ///
    /// `match_data` is a live match data block from this library.
    fn get_rightchar [cg_pcre2_get_rightchar_8, cg_pcre2_get_rightchar_16, cg_pcre2_get_rightchar_32]
        (match_data: *mut MatchData<U>) -> Pcre2Size;

    /// `PCRE2_SPTR pcre2_get_mark(pcre2_match_data *match_data)`
    ///
    /// The name is zero-terminated and preceded by its length (one code
    /// unit), as upstream's.
    ///
    /// # Safety
    ///
    /// `match_data` is a live match data block from this library.
    fn get_mark [pcre2_get_mark_8, pcre2_get_mark_16, pcre2_get_mark_32]
        (match_data: *mut MatchData<U>) -> *const U;

    /// `PCRE2_SIZE pcre2_get_match_data_size(pcre2_match_data *match_data)`
    ///
    /// The block plus its ovector, in bytes (the layout is cg-pcre2's, design
    /// 3.3). 0 for a NULL or foreign pointer.
    ///
    /// # Safety
    ///
    /// `match_data` is a live match data block from this library.
    fn get_match_data_size [
        pcre2_get_match_data_size_8,
        pcre2_get_match_data_size_16,
        pcre2_get_match_data_size_32
    ] (match_data: *mut MatchData<U>) -> Pcre2Size;

    /// `PCRE2_SIZE pcre2_get_match_data_heapframes_size(pcre2_match_data *match_data)`
    ///
    /// # Safety
    ///
    /// `match_data` is a live match data block from this library.
    fn get_match_data_heapframes_size [
        pcre2_get_match_data_heapframes_size_8,
        pcre2_get_match_data_heapframes_size_16,
        pcre2_get_match_data_heapframes_size_32
    ] (match_data: *mut MatchData<U>) -> Pcre2Size;

    /// `int pcre2_match(const pcre2_code *code, PCRE2_SPTR subject, PCRE2_SIZE length,
    ///   PCRE2_SIZE startoffset, uint32_t options, pcre2_match_data *match_data,
    ///   pcre2_match_context *mcontext)`
    ///
    /// Argument checks as `begin` describes, then the matcher. Returns the
    /// number of ovector pairs set (0 if the ovector is too small),
    /// `PCRE2_ERROR_NOMATCH`, `PCRE2_ERROR_PARTIAL` or an error code.
    /// Lengths and offsets are in code units of the width.
    ///
    /// # Safety
    ///
    /// `code` and `match_data` are NULL or live objects from this library,
    /// `match_data` not in use by another thread; `subject` points to
    /// `length` aligned code units, or to a string ending in a zero unit
    /// when `length` is `PCRE2_ZERO_TERMINATED`; `mcontext` is NULL or a
    /// live match context from this library.
    fn match_ [pcre2_match_8, pcre2_match_16, pcre2_match_32] (
        code: *const Code<U>,
        subject: *const U,
        length: Pcre2Size,
        start_offset: Pcre2Size,
        options: u32,
        match_data: *mut MatchData<U>,
        mcontext: *mut MatchContext<U>,
    ) -> c_int;
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests {
    use super::*;

    /// Tiers `code`'s pattern up (`Regex::tier_up_for_tests`): for the tests
    /// of the full compile's routes (the linear engine's window).
    fn tier_up<U: crate::width::Unit>(code: *const crate::code::Code<U>) {
        // SAFETY: `code` is a live code object from `pcre2_compile`.
        unsafe { crate::code::resolve(code) }
            .unwrap()
            .regex()
            .tier_up_for_tests();
    }
    use crate::code::pcre2_code_free_8;
    use crate::object::DEAD_MAGIC;
    use cg_pcre2::CompileOptions;

    fn md_create(pairs: u32) -> *mut MatchData {
        // SAFETY: NULL general context.
        unsafe { pcre2_match_data_create_8(pairs, ptr::null_mut()) }
    }

    fn new_code(captures: u32) -> *mut Code {
        let re = Regex::for_tests(b"(a)(b)", &CompileOptions::default(), captures);
        Code::raw_for_tests(re)
    }

    fn ovector(md: *mut MatchData) -> Vec<Pcre2Size> {
        // SAFETY: md is live; the ovector has 2 * count slots.
        unsafe {
            let n = pcre2_get_ovector_count_8(md) as usize * 2;
            let ov = pcre2_get_ovector_pointer_8(md);
            assert!(!ov.is_null());
            core::slice::from_raw_parts(ov, n).to_vec()
        }
    }

    fn fill(md: *mut MatchData, v: Pcre2Size) {
        // SAFETY: md is live and not otherwise borrowed.
        unsafe { borrow(md) }
            .unwrap()
            .ovector
            .as_mut_slice()
            .fill(v);
    }

    fn rc_of(md: *mut MatchData) -> c_int {
        // SAFETY: md is live and not otherwise borrowed.
        unsafe { borrow(md) }.unwrap().rc
    }

    // The ovector getter makes no RandomState, so it leaves a fresh thread
    // unprepared (design 5.3 rule 9 prepares only before a step that may
    // make one): PHP reads it after every match.
    #[test]
    fn the_ovector_getter_leaves_the_thread_unprepared() {
        let md = md_create(3).expose_provenance();
        let (ov, ready) = std::thread::spawn(move || {
            assert!(
                !crate::cancel::ready(),
                "before: got = prepared, wanted = not"
            );
            // SAFETY: `md` is live; the thread that made it waits on the join.
            let ov = unsafe { pcre2_get_ovector_pointer_8(ptr::with_exposed_provenance_mut(md)) };
            (!ov.is_null(), crate::cancel::ready())
        })
        .join()
        .unwrap();
        assert!(ov, "ovector: got = NULL, wanted = the match data's");
        assert!(!ready, "after: got = prepared, wanted = not");
        // SAFETY: `md` is live and no longer used.
        unsafe { pcre2_match_data_free_8(ptr::with_exposed_provenance_mut(md)) };
    }

    #[test]
    fn the_ovector_is_exactly_its_units_unset() {
        // No match data has zero pairs (create rounds up to one), so the
        // empty box is reached only here.
        for slots in [0, 2, 6, 2 * 65535] {
            let b = unset_ovector(slots).unwrap();
            assert_eq!(b.len(), slots, "len: got = {}, wanted = {slots}", b.len());
            assert!(
                b.iter().all(|&u| u == PCRE2_UNSET),
                "{slots}: units: got = some set, wanted = all unset"
            );
        }
    }

    // A freed match data's boxed ovector is the next one of its length,
    // unset again; another length allocates its own (#1280).
    #[test]
    fn a_freed_ovector_is_reused_unset() {
        // A thread of its own, so that no other test's spare is there.
        std::thread::spawn(|| {
            let a = md_create(5);
            fill(a, 7);
            // SAFETY: a is live.
            let at = unsafe { pcre2_get_ovector_pointer_8(a) };
            // SAFETY: a is live and not used again.
            unsafe { pcre2_match_data_free_8(a) };
            let other = md_create(6);
            assert!(ovector(other).iter().all(|&v| v == PCRE2_UNSET));
            let b = md_create(5);
            // SAFETY: b is live.
            let got = unsafe { pcre2_get_ovector_pointer_8(b) };
            assert_eq!(got, at, "ovector: got = a new one, wanted = the freed one");
            assert!(
                ovector(b).iter().all(|&v| v == PCRE2_UNSET),
                "units: got = {:?}, wanted = all unset",
                ovector(b)
            );
            // SAFETY: both are live and not used again.
            unsafe {
                pcre2_match_data_free_8(other);
                pcre2_match_data_free_8(b);
            }
        })
        .join()
        .unwrap();
    }

    // Up to four pairs live in the match data's own block, where C reads
    // and writes them through the ovector pointer (#1273); five do not.
    #[test]
    fn a_small_ovector_is_in_its_block() {
        for pairs in 1..=5u32 {
            let md = md_create(pairs);
            let base = md.cast::<u8>();
            // SAFETY: md is live until the free below.
            let at = unsafe { pcre2_get_ovector_pointer_8(md) }.cast::<u8>();
            let inside = at >= base && at < base.wrapping_add(size_of::<MatchData>());
            assert_eq!(inside, pairs <= 4, "{pairs} pairs: in the block");
            let n = 2 * pairs as usize;
            // SAFETY: the ovector has `n` units.
            unsafe { core::slice::from_raw_parts_mut(at.cast::<Pcre2Size>(), n) }.fill(9);
            assert_eq!(ovector(md), vec![9; n]);
            // SAFETY: md is live and not used again.
            unsafe { pcre2_match_data_free_8(md) };
        }
    }

    // As above, through the constructor Suricata uses: a pattern of up to
    // four pairs has its ovector in the block and answers the block's
    // size; five are boxed and reach the spare (#1273).
    #[test]
    fn a_from_pattern_ovector_is_in_its_block() {
        // A thread of its own, so that no other test's spare is there.
        std::thread::spawn(|| {
            for pairs in 1..=5u32 {
                let code = new_code(pairs - 1);
                // SAFETY: code is live until the free below.
                let md = unsafe { pcre2_match_data_create_from_pattern_8(code, ptr::null_mut()) };
                assert!(!md.is_null());
                // The pointer first, so the getters below borrow the block
                // before C's writes through it (S-cr3, under Miri).
                // SAFETY: md is live until the free below.
                let at = unsafe { pcre2_get_ovector_pointer_8(md) };
                // SAFETY: md is live until the free below.
                let count = unsafe { pcre2_get_ovector_count_8(md) };
                // SAFETY: md is live until the free below.
                let size = unsafe { pcre2_get_match_data_size_8(md) };
                assert_eq!(count, pairs, "{pairs} pairs: count");
                let base = md.cast::<u8>();
                let a = at.cast::<u8>();
                let inside = a >= base && a < base.wrapping_add(size_of::<MatchData>());
                assert_eq!(inside, pairs <= 4, "{pairs} pairs: in the block");
                let boxed = if pairs <= 4 { 0 } else { 2 * pairs as usize };
                assert_eq!(
                    size,
                    size_of::<MatchData>() + boxed * size_of::<Pcre2Size>(),
                    "{pairs} pairs: size"
                );
                let n = 2 * pairs as usize;
                // SAFETY: the ovector has `n` units.
                unsafe { core::slice::from_raw_parts_mut(at, n) }.fill(9);
                assert_eq!(ovector(md), vec![9; n]);
                // SAFETY: md is live and not used again.
                unsafe { pcre2_match_data_free_8(md) };
                if pairs == 5 {
                    // SAFETY: code is live.
                    let again =
                        unsafe { pcre2_match_data_create_from_pattern_8(code, ptr::null_mut()) };
                    // SAFETY: again is live.
                    let got = unsafe { pcre2_get_ovector_pointer_8(again) };
                    assert_eq!(got, at, "ovector: got = a new one, wanted = the freed one");
                    assert!(ovector(again).iter().all(|&v| v == PCRE2_UNSET));
                    // SAFETY: again is live and not used again.
                    unsafe { pcre2_match_data_free_8(again) };
                }
                // SAFETY: code is live and not used again.
                unsafe { pcre2_code_free_8(code) };
            }
        })
        .join()
        .unwrap();
    }

    // ABI-030's figure, at every width: the block holds up to four pairs
    // (#1273).
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn the_match_data_block_is_abi_030s_size() {
        assert_eq!(size_of::<MatchData<u8>>(), 368);
        assert_eq!(size_of::<MatchData<u16>>(), 368);
        assert_eq!(size_of::<MatchData<u32>>(), 368);
    }

    #[test]
    fn match_data_round_trip() {
        for (asked, pairs) in [(0, 1), (3, 3), (70_000, 65_535)] {
            let md = md_create(asked);
            assert!(!md.is_null());
            // SAFETY: md is live until the free below.
            assert_eq!(unsafe { pcre2_get_ovector_count_8(md) }, pairs);
            assert!(ovector(md).iter().all(|&v| v == PCRE2_UNSET));
            // SAFETY: md is live until the free below.
            assert_eq!(unsafe { pcre2_get_startchar_8(md) }, 0);
            // SAFETY: md is live until the free below.
            assert!(unsafe { pcre2_get_mark_8(md) }.is_null());
            // SAFETY: md is live until the free below.
            assert_eq!(unsafe { pcre2_get_match_data_heapframes_size_8(md) }, 0);
            // Up to four pairs are in the block (#1273).
            let boxed = if pairs <= 4 { 0 } else { pairs as usize * 2 };
            assert_eq!(
                // SAFETY: md is live until the free below.
                unsafe { pcre2_get_match_data_size_8(md) },
                size_of::<MatchData>() + boxed * size_of::<usize>()
            );
            // SAFETY: md is live and not used again.
            unsafe { pcre2_match_data_free_8(md) };
        }
    }

    #[test]
    fn match_data_from_pattern() {
        let code = new_code(4);
        // SAFETY: code is live until freed below; md likewise.
        unsafe {
            let md = pcre2_match_data_create_from_pattern_8(code, ptr::null_mut());
            assert_eq!(pcre2_get_ovector_count_8(md), 5);
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
            assert!(pcre2_match_data_create_from_pattern_8(ptr::null(), ptr::null_mut()).is_null());
        }
    }

    #[test]
    fn match_reaches_the_engine() {
        let code = new_code(2);
        let md = md_create(3);
        fill(md, 7);
        // SAFETY: valid code, subject and match data.
        unsafe {
            let rc = pcre2_match_8(code, b"ab".as_ptr(), 2, 0, 0, md, ptr::null_mut());
            assert_eq!(rc, codes::ERROR_INTERNAL);
            assert_eq!(rc_of(md), rc);
            // Zero-terminated, and NULL with length 0 (the empty subject).
            let rc = pcre2_match_8(
                code,
                c"ab".as_ptr().cast(),
                PCRE2_UNSET,
                2,
                0,
                md,
                ptr::null_mut(),
            );
            assert_eq!(rc, codes::ERROR_INTERNAL);
            let rc = pcre2_match_8(code, ptr::null(), 0, 0, 0, md, ptr::null_mut());
            assert_eq!(rc, codes::ERROR_INTERNAL);
            // The match data keeps the pattern alive after code_free.
            pcre2_code_free_8(code);
            assert_eq!(
                borrow(md).unwrap().code.as_ref().map(|r| r.capture_count()),
                Some(2)
            );
            assert_eq!(ovector(md), vec![7; 6]);
            pcre2_match_data_free_8(md);
        }
    }

    // Negative: NULL and foreign objects, freed-object magic, a bad offset
    // and undefined option bits return upstream's codes and leave the
    // ovector untouched.
    #[test]
    fn match_rejects_bad_arguments() {
        let code = new_code(2);
        let md = md_create(2);
        fill(md, 7);
        let s = b"abc".as_ptr();
        let mut dead = Code::with_magic(
            Regex::for_tests(b"", &CompileOptions::default(), 0),
            DEAD_MAGIC,
        );
        let mut foreign_md = MatchData::with_magic(0x1234, 2);
        let mut dead_md = MatchData::with_magic(DEAD_MAGIC, 2);
        let m = |code: *const Code, subject, length, start, options, md| {
            // SAFETY: every pointer is NULL or a live object (possibly with
            // a wrong magic word); subjects are valid for the lengths given.
            unsafe { pcre2_match_8(code, subject, length, start, options, md, ptr::null_mut()) }
        };
        assert_eq!(m(code, s, 3, 0, 0, ptr::null_mut()), codes::ERROR_NULL);
        assert_eq!(
            m(code, s, 3, 0, 0, &raw mut foreign_md),
            codes::ERROR_BADMAGIC
        );
        assert_eq!(m(code, s, 3, 0, 0, &raw mut dead_md), codes::ERROR_BADMAGIC);
        assert_eq!(m(ptr::null(), s, 3, 0, 0, md), codes::ERROR_NULL);
        assert_eq!(rc_of(md), codes::ERROR_NULL);
        assert_eq!(m(code, ptr::null(), 3, 0, 0, md), codes::ERROR_NULL);
        assert_eq!(
            m(code, ptr::null(), PCRE2_UNSET, 0, 0, md),
            codes::ERROR_NULL
        );
        assert_eq!(
            m(code, s, 3, 0, 0x8000_0001 | 0x100, md),
            codes::ERROR_BADOPTION
        );
        assert_eq!(m(code, s, 3, 4, 0, md), codes::ERROR_BADOFFSET);
        assert_eq!(
            m(code, c"ab".as_ptr().cast(), PCRE2_UNSET, 3, 0, md),
            codes::ERROR_BADOFFSET
        );
        assert_eq!(m(code, s, PCRE2_UNSET - 1, 0, 0, md), codes::ERROR_BADDATA);
        // Option bits are checked before the offset and the magic.
        assert_eq!(
            m(&raw const dead, s, 3, 9, 0x100, md),
            codes::ERROR_BADOPTION
        );
        // The offset is checked before the code's magic, as upstream.
        assert_eq!(m(&raw const dead, s, 3, 9, 0, md), codes::ERROR_BADOFFSET);
        assert_eq!(m(&raw const dead, s, 3, 0, 0, md), codes::ERROR_BADMAGIC);
        assert_eq!(rc_of(md), codes::ERROR_BADMAGIC);
        // A match data block passed as the code object.
        let other = md_create(1);
        assert_eq!(
            m(other.cast::<Code>(), s, 3, 0, 0, md),
            codes::ERROR_BADMAGIC
        );
        // SAFETY: `other` is live and not used again.
        unsafe { pcre2_match_data_free_8(other) };
        assert_eq!(ovector(md), vec![7; 4]);
        assert!(
            foreign_md
                .ovector
                .as_slice()
                .iter()
                .all(|&v| v == PCRE2_UNSET)
        );
        assert_eq!((foreign_md.rc, dead_md.rc), (0, 0));
        // Accessors refuse foreign blocks.
        // SAFETY: a live block with a foreign magic word.
        assert_eq!(unsafe { pcre2_get_ovector_count_8(&raw mut foreign_md) }, 0);
        // SAFETY: a live block with the freed magic word.
        assert!(unsafe { pcre2_get_ovector_pointer_8(&raw mut dead_md) }.is_null());
        // SAFETY: a live block with a foreign magic word.
        assert_eq!(unsafe { pcre2_get_startchar_8(&raw mut foreign_md) }, 0);
        // SAFETY: a live block with a foreign magic word.
        assert!(unsafe { pcre2_get_mark_8(&raw mut foreign_md) }.is_null());
        // SAFETY: NULL.
        assert_eq!(unsafe { pcre2_get_match_data_size_8(ptr::null_mut()) }, 0);
        assert_eq!(
            // SAFETY: a live block with the freed magic word.
            unsafe { pcre2_get_match_data_heapframes_size_8(&raw mut dead_md) },
            0
        );
        // SAFETY: a live block with a foreign magic word, which the free refuses.
        unsafe { pcre2_match_data_free_8(&raw mut foreign_md) };
        // SAFETY: a live code object with the freed magic word, which the free refuses.
        unsafe { pcre2_code_free_8(&raw mut dead) };
        // SAFETY: `code` is live and not used again.
        unsafe { pcre2_code_free_8(code) };
        // SAFETY: `md` is live and not used again.
        unsafe { pcre2_match_data_free_8(md) };
        assert_eq!(dead_md.magic, DEAD_MAGIC);
        assert_eq!(foreign_md.magic, 0x1234);
    }

    // The match context's limits reach the engine: an offset limit on a
    // pattern compiled without PCRE2_USE_OFFSET_LIMIT is refused by the
    // engine's own check, and accepted with it.
    #[test]
    fn match_reads_the_match_context() {
        use crate::context::{
            pcre2_match_context_create_8, pcre2_match_context_free_8, pcre2_set_offset_limit_8,
        };
        let plain = new_code(0);
        let with_limit = Code::raw_for_tests(Regex::for_tests(
            b"a",
            &CompileOptions::with_options(cg_pcre2::options::USE_OFFSET_LIMIT),
            0,
        ));
        let md = md_create(1);
        // SAFETY: every object is live until freed below.
        unsafe {
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            let m = |code, mc| pcre2_match_8(code, b"a".as_ptr(), 1, 0, 0, md, mc);
            assert_eq!(m(plain, mc), codes::ERROR_INTERNAL);
            assert_eq!(pcre2_set_offset_limit_8(mc, 0), 0);
            assert_eq!(m(plain, mc), codes::ERROR_BADOFFSETLIMIT);
            assert_eq!(rc_of(md), codes::ERROR_BADOFFSETLIMIT);
            assert_eq!(m(with_limit, mc), codes::ERROR_INTERNAL);
            assert_eq!(m(plain, ptr::null_mut()), codes::ERROR_INTERNAL);
            // Negative: a foreign match context is refused and recorded.
            let mut dead = MatchData::with_magic(DEAD_MAGIC, 1);
            let foreign = (&raw mut dead).cast::<MatchContext>();
            assert_eq!(m(plain, foreign), codes::ERROR_BADMAGIC);
            assert_eq!(rc_of(md), codes::ERROR_BADMAGIC);
            // Argument errors come before the context is looked at.
            assert_eq!(
                pcre2_match_8(plain, b"a".as_ptr(), 1, 5, 0, md, foreign),
                codes::ERROR_BADOFFSET
            );
            pcre2_match_context_free_8(mc);
            pcre2_code_free_8(plain);
            pcre2_code_free_8(with_limit);
            pcre2_match_data_free_8(md);
        }
    }

    // #251: an argument error after the match data's pattern was taken
    // for the call (the key hit, then a foreign match context) puts it
    // back: the match data still keeps the pattern, and so the last
    // match's mark, alive after `pcre2_code_free`.
    #[test]
    fn a_refused_call_keeps_the_pattern() {
        use crate::code::pcre2_compile_8;
        let pattern = b"(*MARK:here)a";
        let (mut err, mut off) = (0, 0usize);
        // SAFETY: the pattern and out-parameters are valid; NULL context.
        let code = unsafe {
            pcre2_compile_8(
                pattern.as_ptr(),
                pattern.len(),
                0,
                &raw mut err,
                &raw mut off,
                ptr::null_mut(),
            )
        };
        assert!(!code.is_null());
        let md = md_create(1);
        let held = || {
            // SAFETY: `md` is live and not in use.
            unsafe { object::get(md.cast_const()) }
                .unwrap()
                .code
                .as_ref()
                .map(Arc::as_ptr)
        };
        // SAFETY: every object is live until freed below; the mark is read
        // while the match data keeps its pattern.
        unsafe {
            let m = |mc| pcre2_match_8(code, b"a".as_ptr(), 1, 0, 0, md, mc);
            assert_eq!(m(ptr::null_mut()), 1);
            assert_eq!(m(ptr::null_mut()), 1);
            let mark = pcre2_get_mark_8(md);
            let pattern_held = held();
            assert!(!mark.is_null() && pattern_held.is_some());
            let mut dead = MatchData::with_magic(DEAD_MAGIC, 1);
            let foreign = (&raw mut dead).cast::<MatchContext>();
            assert_eq!(m(foreign), codes::ERROR_BADMAGIC);
            assert_eq!(held(), pattern_held);
            assert_eq!(pcre2_get_mark_8(md), mark);
            pcre2_code_free_8(code);
            assert_eq!(core::ffi::CStr::from_ptr(mark.cast()).to_bytes(), b"here");
            pcre2_match_data_free_8(md);
        }
    }

    // #1766: an early error keeps an earlier call's mark only while it
    // points into the pattern the match data then holds. Another pattern's
    // mark is dropped, even once that pattern is freed (the PR #1772
    // review's sequence); the same pattern's stays, through a UTF error
    // and through a refused match context.
    #[test]
    fn a_kept_mark_never_outlives_its_pattern() {
        use crate::code::pcre2_compile_8;
        let compile = |p: &[u8], options: u32| {
            let (mut err, mut off) = (0, 0usize);
            // SAFETY: the pattern and out-parameters are valid; NULL context.
            let code = unsafe {
                pcre2_compile_8(
                    p.as_ptr(),
                    p.len(),
                    options,
                    &raw mut err,
                    &raw mut off,
                    ptr::null_mut(),
                )
            };
            assert!(!code.is_null());
            code
        };
        let name = |md: *mut MatchData| {
            // SAFETY: `md` is live; a non-NULL mark is a name in the
            // pattern the match data holds, ending in a zero unit.
            unsafe {
                let m = pcre2_get_mark_8(md);
                (!m.is_null()).then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec())
            }
        };
        let re = compile(b"(*MARK:mk)a", cg_pcre2::options::UTF);
        let md = md_create(1);
        let mut dead = MatchData::with_magic(DEAD_MAGIC, 1);
        let foreign = (&raw mut dead).cast::<MatchContext>();
        // SAFETY: every object is live until freed; `old` is not used after
        // its free.
        unsafe {
            let m = |code, s: &[u8], mc| pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, mc);
            // Steps 1 to 5: match `old`, free it, a UTF error on `re`.
            let old = compile(b"(*MARK:old)x", 0);
            assert_eq!(m(old, b"x", ptr::null_mut()), 1);
            assert_eq!(name(md).as_deref(), Some(&b"old"[..]));
            pcre2_code_free_8(old);
            assert_eq!(m(re, b"\xff", ptr::null_mut()), codes::ERROR_UTF8_ERR21);
            assert_eq!(name(md), None);
            // The same with a match context that fails the magic check.
            let old = compile(b"(*MARK:old)x", 0);
            assert_eq!(m(old, b"x", ptr::null_mut()), 1);
            pcre2_code_free_8(old);
            assert_eq!(m(re, b"a", foreign), codes::ERROR_BADMAGIC);
            assert_eq!(name(md), None);
            // `re`'s own mark stays through both.
            assert_eq!(m(re, b"a", ptr::null_mut()), 1);
            assert_eq!(name(md).as_deref(), Some(&b"mk"[..]));
            assert_eq!(m(re, b"\xff", ptr::null_mut()), codes::ERROR_UTF8_ERR21);
            assert_eq!(name(md).as_deref(), Some(&b"mk"[..]));
            assert_eq!(m(re, b"a", foreign), codes::ERROR_BADMAGIC);
            assert_eq!(name(md).as_deref(), Some(&b"mk"[..]));
            pcre2_code_free_8(re);
            pcre2_match_data_free_8(md);
        }
    }

    // #1807: before the engine runs, the match data keeps no mark into a
    // pattern other than the call's, and no earlier call's return code, so
    // a panic in the engine (`guard`'s PCRE2_ERROR_INTERNAL) leaves none.
    // `before_engine` is run as `dfa::run` runs it, after the match data
    // took the call's pattern and dropped the freed earlier one; the
    // engine's panic itself has no seam, so the test stops at that point.
    #[test]
    fn no_foreign_mark_or_old_rc_before_the_engine() {
        use crate::code::pcre2_compile_8;
        let compile = |p: &[u8]| {
            let (mut err, mut off) = (0, 0usize);
            // SAFETY: the pattern and out-parameters are valid; NULL context.
            let code = unsafe {
                pcre2_compile_8(
                    p.as_ptr(),
                    p.len(),
                    0,
                    &raw mut err,
                    &raw mut off,
                    ptr::null_mut(),
                )
            };
            assert!(!code.is_null());
            code
        };
        let re = compile(b"(*MARK:mk)a");
        let (md, holder) = (md_create(1), md_create(1));
        // SAFETY: every object is live until freed; `old` is not used after
        // its free, and its mark is compared, never read.
        unsafe {
            let m = |code, md| pcre2_match_8(code, b"ax".as_ptr(), 2, 0, 0, md, ptr::null_mut());
            assert_eq!(m(re, holder), 1);
            let regex = Arc::clone(borrow(holder).unwrap().code.as_ref().unwrap());
            // Another pattern's mark, that pattern then freed.
            let old = compile(b"(*MARK:old)x");
            assert_eq!(m(old, md), 1);
            pcre2_code_free_8(old);
            let d = borrow(md).unwrap();
            assert!(!d.mark.is_null());
            d.code = Some(Arc::clone(&regex));
            before_engine(d, &regex);
            assert!(d.mark.is_null(), "a mark into the freed pattern");
            assert_eq!(d.rc, codes::ERROR_INTERNAL, "the earlier call's rc");
            // The call's own pattern's mark stays, for the early errors
            // that keep it (#1766, #1770).
            assert_eq!(m(re, md), 1);
            let d = borrow(md).unwrap();
            let mark = d.mark;
            assert!(!mark.is_null());
            before_engine(d, &regex);
            assert_eq!(d.mark, mark, "the call's own pattern's mark");
            assert_eq!(d.rc, codes::ERROR_INTERNAL);
            // A NULL mark stays NULL.
            d.mark = ptr::null();
            before_engine(d, &regex);
            assert!(d.mark.is_null());
            drop(regex);
            pcre2_match_data_free_8(md);
            pcre2_match_data_free_8(holder);
            pcre2_code_free_8(re);
        }
    }

    // #1807, end to end: a panic right after `before_engine`
    // (`engine_hook`), in `pcre2_match`, `pcre2_dfa_match` and
    // `pcre2_substitute`'s match, after
    // a match on another pattern that was then freed, leaves no mark and
    // the return code PCRE2_ERROR_INTERNAL, as `guard` returns; the call's
    // own pattern's mark stays.
    #[test]
    fn an_engine_panic_leaves_no_foreign_mark_or_old_rc() {
        use crate::code::pcre2_compile_8;
        use crate::dfa::pcre2_dfa_match_8;
        let compile = |p: &[u8]| {
            let (mut err, mut off) = (0, 0usize);
            // SAFETY: the pattern and out-parameters are valid; NULL context.
            let code = unsafe {
                pcre2_compile_8(
                    p.as_ptr(),
                    p.len(),
                    0,
                    &raw mut err,
                    &raw mut off,
                    ptr::null_mut(),
                )
            };
            assert!(!code.is_null());
            code
        };
        let re = compile(b"(*MARK:mk)a");
        let md = md_create(1);
        let mut ws = [0; 100];
        // SAFETY: every object is live until freed; a freed pattern's mark
        // is compared, never read.
        unsafe {
            let m = |code| pcre2_match_8(code, b"ax".as_ptr(), 2, 0, 0, md, ptr::null_mut());
            let mut dfa = |code| {
                pcre2_dfa_match_8(
                    code,
                    b"ax".as_ptr(),
                    2,
                    0,
                    0,
                    md,
                    ptr::null_mut(),
                    ws.as_mut_ptr(),
                    ws.len(),
                )
            };
            let sub = |code| {
                let mut out = [0u8; 16];
                let mut len = out.len();
                crate::substitute::pcre2_substitute_8(
                    code,
                    b"ax".as_ptr(),
                    2,
                    0,
                    0,
                    md,
                    ptr::null_mut(),
                    b"-".as_ptr(),
                    1,
                    out.as_mut_ptr(),
                    &mut len,
                )
            };
            for entry in ["match", "dfa", "substitute"] {
                let old = compile(b"(*MARK:old)x");
                assert_eq!(m(old), 1);
                assert!(!pcre2_get_mark_8(md).is_null());
                pcre2_code_free_8(old);
                panic_engine_for_tests();
                let rc = match entry {
                    "match" => m(re),
                    "dfa" => dfa(re),
                    _ => sub(re),
                };
                assert_eq!(rc, codes::ERROR_INTERNAL, "{entry}");
                assert!(
                    pcre2_get_mark_8(md).is_null(),
                    "{entry}: a mark into the freed pattern"
                );
                assert_eq!(
                    rc_of(md),
                    codes::ERROR_INTERNAL,
                    "{entry}: the earlier call's rc"
                );
            }
            assert_eq!(m(re), 1);
            let mark = pcre2_get_mark_8(md);
            assert!(!mark.is_null());
            panic_engine_for_tests();
            assert_eq!(m(re), codes::ERROR_INTERNAL);
            assert_eq!(pcre2_get_mark_8(md), mark, "the call's own pattern's mark");
            assert_eq!(rc_of(md), codes::ERROR_INTERNAL);
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(re);
        }
    }

    // Match data blocks come from the general context's allocator, or the
    // code's when created from a pattern without one; freeing returns them.
    #[test]
    fn match_data_uses_the_allocator() {
        use crate::context::{pcre2_general_context_create_8, pcre2_general_context_free_8};
        use crate::object::tests::{Counts, counting, counting_free, counting_malloc};
        use crate::object::{FreePtr, MallocPtr};
        let code_counts = Counts::default();
        let code = Code::raw_with_memctl(
            Regex::for_tests(b"(a)", &CompileOptions::default(), 1),
            counting(&code_counts),
        );
        let counts = Counts::default();
        let data = counts.data();
        // SAFETY: every object is live until freed; the counters outlive
        // them.
        unsafe {
            let gc = pcre2_general_context_create_8(
                Some(MallocPtr(counting_malloc)),
                Some(FreePtr(counting_free)),
                data,
            );
            let a = pcre2_match_data_create_8(4, gc);
            let b = pcre2_match_data_create_from_pattern_8(code, gc);
            let c = pcre2_match_data_create_from_pattern_8(code, ptr::null_mut());
            assert!(!a.is_null() && !b.is_null() && !c.is_null());
            assert_eq!(pcre2_get_ovector_count_8(b), 2);
            assert_eq!((counts.mallocs.get(), code_counts.mallocs.get()), (3, 2));
            pcre2_match_data_free_8(a);
            pcre2_match_data_free_8(b);
            pcre2_match_data_free_8(c);
            pcre2_general_context_free_8(gc);
            assert_eq!((counts.frees.get(), code_counts.frees.get()), (3, 1));
            // Negative: a failing allocator gives NULL; a foreign general
            // context is refused.
            counts.fail.set(true);
            let gc = pcre2_general_context_create_8(
                Some(MallocPtr(counting_malloc)),
                Some(FreePtr(counting_free)),
                data,
            );
            assert!(gc.is_null());
            counts.fail.set(false);
            let gc = pcre2_general_context_create_8(
                Some(MallocPtr(counting_malloc)),
                Some(FreePtr(counting_free)),
                data,
            );
            counts.fail.set(true);
            assert!(pcre2_match_data_create_8(1, gc).is_null());
            assert!(pcre2_match_data_create_from_pattern_8(code, gc).is_null());
            counts.fail.set(false);
            pcre2_general_context_free_8(gc);
            let foreign = code.cast::<GeneralContext>();
            assert!(pcre2_match_data_create_8(1, foreign).is_null());
            assert!(pcre2_match_data_create_from_pattern_8(code, foreign).is_null());
            pcre2_code_free_8(code);
        }
        assert_eq!(counts.mallocs.get(), counts.frees.get());
        assert_eq!((code_counts.mallocs.get(), code_counts.frees.get()), (2, 2));
    }

    // ABI-030: the heapframes size is the VM state's heap, which only a
    // call that runs the VM makes. At 8 bits the linear-time engine
    // answers `abc` and the size stays 0; at 16 and 32 bits every call
    // runs the VM (design 4.9 rule 6). The exact figure depends on the
    // element sizes, so it is pinned on 64-bit targets (16-byte capture
    // slots, 8-byte registers, each reserved exactly): `abc` holds one
    // pair of slots, 32 bytes, and `(a)\1` two pairs and one register, 72.
    #[test]
    fn heapframes_size_follows_the_vm_state() {
        use crate::code::{
            pcre2_code_free_16, pcre2_code_free_32, pcre2_compile_8, pcre2_compile_16,
            pcre2_compile_32,
        };
        macro_rules! heapframes {
            ($u:ty, $compile:ident, $create:ident, $match_:ident, $size:ident, $free:ident, $code_free:ident) => {
                |pattern: &[u8], subject: &[u8]| -> Pcre2Size {
                    let pattern: Vec<$u> = pattern.iter().map(|&b| <$u>::from(b)).collect();
                    let subject: Vec<$u> = subject.iter().map(|&b| <$u>::from(b)).collect();
                    let (mut err, mut off) = (0, 0usize);
                    // SAFETY: the pattern, subject and out-parameters are
                    // valid; every object is live until freed below.
                    unsafe {
                        let code = $compile(
                            pattern.as_ptr(),
                            pattern.len(),
                            0,
                            &raw mut err,
                            &raw mut off,
                            ptr::null_mut(),
                        );
                        assert!(!code.is_null());
                        tier_up(code);
                        let md = $create(2, ptr::null_mut());
                        assert_eq!($size(md), 0);
                        let rc = $match_(
                            code,
                            subject.as_ptr(),
                            subject.len(),
                            0,
                            0,
                            md,
                            ptr::null_mut(),
                        );
                        assert!(rc > 0, "rc: got = {rc}, wanted > 0");
                        let size = $size(md);
                        $free(md);
                        $code_free(code);
                        size
                    }
                }
            };
        }
        let w8 = heapframes!(
            u8,
            pcre2_compile_8,
            pcre2_match_data_create_8,
            pcre2_match_8,
            pcre2_get_match_data_heapframes_size_8,
            pcre2_match_data_free_8,
            pcre2_code_free_8
        );
        let w16 = heapframes!(
            u16,
            pcre2_compile_16,
            pcre2_match_data_create_16,
            pcre2_match_16,
            pcre2_get_match_data_heapframes_size_16,
            pcre2_match_data_free_16,
            pcre2_code_free_16
        );
        let w32 = heapframes!(
            u32,
            pcre2_compile_32,
            pcre2_match_data_create_32,
            pcre2_match_32,
            pcre2_get_match_data_heapframes_size_32,
            pcre2_match_data_free_32,
            pcre2_code_free_32
        );
        // A fresh pattern's first call runs the VM (TIER's window), as
        // libpcre2's interpreter makes its frames. The pattern is one no
        // other test compiles: the compile cache would share one another
        // test had taken through its window.
        let (abc, backref): (Pcre2Size, Pcre2Size) = if cfg!(target_pointer_width = "64") {
            (32, 72)
        } else {
            (16, 36)
        };
        assert_eq!(w8(b"abc(?#heapframes first call)", b"xabcx"), abc);
        assert_eq!(w8(b"(a)\\1", b"aa"), backref);
        for f in [w16, w32] {
            assert_eq!(f(b"abc", b"xabcx"), abc);
            assert_eq!(f(b"(a)\\1", b"aa"), backref);
        }
        // A call the linear engine answers makes no VM state (8 bits only).
        cg_pcre2::linear::tier_off_for_tests();
        assert_eq!(w8(b"abc", b"xabcx"), 0);
    }

    // HL4's floor step against a trail that grows as the frame stack
    // shrinks. 200 nested atomic groups each push a frame; `\K`s inside the
    // innermost fill the trail, and each group's close cuts its frame
    // (`AtomicEnd`) while its `\K` records one more trail entry
    // (`Undo::Start`), an outer frame remaining. Under an 8 KiB heap limit
    // each close frees room for about one entry. Capped at the room alone
    // (a growth to whatever the limit leaves), the trail reallocated on
    // nearly every close: 209 allocations for the match, which ended in no
    // match. With the floor step it grows by an eighth or not at all: 10
    // allocations, and the growth it refuses is `PCRE2_ERROR_HEAPLIMIT`,
    // as libpcre2 10.49 returns here.
    #[test]
    fn trail_growth_near_the_heap_limit_takes_floor_steps() {
        use cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR;
        use cg_pcre2::{CompileOptions, MatchOptions, MatchState, Regex};
        let mut p = b"^(?:z|".to_vec();
        for _ in 0..200 {
            p.extend_from_slice(b"(?>a");
        }
        for _ in 0..54 {
            p.extend_from_slice(br"\K");
        }
        for _ in 0..200 {
            p.extend_from_slice(br"\K)");
        }
        p.extend_from_slice(b")(*FAIL)");
        let o = CompileOptions {
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            ..Default::default()
        };
        let re = Regex::new_tiered_up(&p, &o).unwrap();
        let mut st = MatchState::new();
        let mut ov = [0usize; 2];
        let mut mo = MatchOptions::default();
        mo.limits.heap_limit = 8;
        let subject = [b'a'; 200];
        let (r, allocations) =
            crate::alloc_count::counted(|| re.match_at(&subject, 0, &mo, &mut st, &mut ov));
        assert_eq!(
            r.map(|m| m.status).map_err(|e| e.code),
            Err(cg_pcre2::codes::ERROR_HEAPLIMIT)
        );
        assert_eq!(
            allocations, 10,
            "allocations: got = {allocations}, wanted = 10"
        );
    }

    // #2070: what the check counts for the lowering is not below what the
    // lowering keeps. A UTF class of `a` and 512 disjoint two-surrogate
    // ranges (`EXTRA_ALLOW_SURROGATE_ESCAPES`) lowers each range's
    // surrogates as their own byte form, alternated with the class; the
    // count is above the most bytes the lowering held at once, measured by
    // the test allocator, so a heap limit just below what the `Hir` keeps
    // sends the call to the VM before anything is lowered, and the answer
    // is the VM's.
    #[test]
    fn the_lowering_count_covers_each_ranges_surrogates() {
        use cg_pcre2::linear::{lower_kib_for_tests, lower_now_for_tests, runs_linear};
        use cg_pcre2::options::{EXTRA_ALLOW_SURROGATE_ESCAPES, UTF};
        use cg_pcre2::{CompileOptions, MatchOptions, MatchState, Regex};
        let mut p = b"[a".to_vec();
        // (Fewer under Miri, which interprets the lowering slowly; the
        // assertions hold at any count.)
        let ranges = if cfg!(miri) { 32u32 } else { 512 };
        for k in 0..ranges {
            let lo = 0xd800 + 4 * k;
            p.extend_from_slice(format!("\\x{{{lo:x}}}-\\x{{{:x}}}", lo + 1).as_bytes());
        }
        p.push(b']');
        let o = CompileOptions {
            options: UTF,
            extra_options: EXTRA_ALLOW_SURROGATE_ESCAPES,
            ..Default::default()
        };
        let re = Regex::new_tiered_up(&p, &o).unwrap();
        let kib = lower_kib_for_tests(&re).expect("a linear program");
        let (held, kept, peak) = crate::alloc_count::sized(|| lower_now_for_tests(&re));
        assert!(held.is_some(), "the lowering: got = none, wanted = an Hir");
        drop(held);
        let counted = isize::try_from(kib).unwrap() * 1024;
        // (443,392 counted; 248,017 kept, 301,398 at the peak.)
        assert!(
            counted >= peak && peak >= kept,
            "counted {counted} bytes, the Hir keeps {kept} (peak {peak})"
        );
        // A limit below what the `Hir` keeps.
        let mut mo = MatchOptions::default();
        mo.limits.heap_limit = u32::try_from(kept / 1024).unwrap();
        assert!(
            !runs_linear(&re, &mo),
            "{} KiB: got = the linear engine, wanted = the VM",
            mo.limits.heap_limit
        );
        let vm = Regex::new_tiered_up(
            &p,
            &CompileOptions {
                extra_options: EXTRA_ALLOW_SURROGATE_ESCAPES
                    | cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
                ..o
            },
        )
        .unwrap();
        for s in [&b"xxa"[..], b"xyz"] {
            let mut st = MatchState::new();
            let (mut ov, mut vov) = ([7usize; 2], [7usize; 2]);
            let got = re
                .match_at(s, 0, &mo, &mut st, &mut ov)
                .map(|m| m.status)
                .map_err(|e| e.code);
            let want = vm
                .match_at(s, 0, &mo, &mut st, &mut vov)
                .map(|m| m.status)
                .map_err(|e| e.code);
            assert_eq!((got, ov), (want, vov), "{s:?}");
        }
    }

    // #1658: the first VM run with a new match data makes the VM's match
    // state. When that allocation fails the call returns
    // `PCRE2_ERROR_NOMEMORY`, as libpcre2 does, and does not abort. A
    // first match with another state makes the code's tiers and prefilter
    // first, so the failing call's only allocation is the match state.
    #[test]
    fn a_failed_vm_state_allocation_is_nomemory() {
        use cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR;
        use cg_pcre2::{CompileOptions, MatchOptions, MatchState, Regex};
        let o = CompileOptions {
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            ..Default::default()
        };
        let re = Regex::new_tiered_up(b"(a|ab)(c|bcd)d", &o).unwrap();
        let mo = MatchOptions::default();
        let mut ov = [0usize; 6];
        let subject = b"xabcd";
        let mut warm = MatchState::new();
        assert!(re.match_at(subject, 0, &mo, &mut warm, &mut ov).is_ok());
        let mut st = MatchState::new();
        let r = crate::alloc_count::failing(|| re.match_at(subject, 0, &mo, &mut st, &mut ov));
        assert_eq!(
            r.map(|m| m.status).map_err(|e| e.code),
            Err(cg_pcre2::codes::ERROR_NOMEMORY)
        );
        // With memory, the same state then matches.
        let r = re.match_at(subject, 0, &mo, &mut st, &mut ov);
        assert!(r.is_ok_and(|m| m.status != cg_pcre2::MatchStatus::NoMatch));
    }

    /// #2497 (ABI-013, #954): after `pcre2_jit_compile`, a group-0 search
    /// whose cache bound passes the caller's heap limit answers on every
    /// call as without the JIT. The dense DFA's window (`dense_waits`) held
    /// the DFA back for its first 8 calls, which then went to the VM under
    /// the caller's low match or depth limit and returned its limit error,
    /// where call 9 on, and every call without the JIT, matched.
    #[test]
    fn a_low_heap_limit_answers_every_call_as_without_the_jit() {
        use crate::code::pcre2_compile_8;
        use crate::context::{
            pcre2_match_context_create_8, pcre2_match_context_free_8, pcre2_set_depth_limit_8,
            pcre2_set_heap_limit_8, pcre2_set_match_limit_8,
        };
        use crate::jit::pcre2_jit_compile_8;
        // (pattern, subject, match limit, depth limit, heap limit in KiB,
        // result), `None` for the default; the probe's rows (F1). A depth
        // limit below 2 trips every attempt, as libpcre2's (#1775).
        let dlimit = cg_pcre2::codes::ERROR_DEPTHLIMIT;
        #[allow(clippy::type_complexity)]
        let rows: [(&str, &[u8], Option<u32>, Option<u32>, u32, c_int); 4] = [
            ("x|y|z", b"z", Some(2), None, 50000, 1),
            ("foo|bar|baz", b"xxbaz", Some(1), None, 2, 1),
            ("a|b", b"b", None, Some(0), 1, dlimit),
            ("(?:a|b)*?c", b"ababc", None, Some(1), 30000, dlimit),
        ];
        let calls = 2 * cg_pcre2::linear::native::ENTRY_WINDOW as usize;
        // The results of `calls` matches of `p` on `s` under `mc`, on a
        // fresh code object, JIT-compiled when `jit`.
        let answers = |p: &str, s: &[u8], mc: *mut MatchContext, jit: bool| -> Vec<c_int> {
            let (mut err, mut off) = (0, 0usize);
            // SAFETY: the pattern, subject and out-parameters are valid;
            // every object is live until freed below.
            unsafe {
                let code = pcre2_compile_8(
                    p.as_ptr(),
                    p.len(),
                    0,
                    &raw mut err,
                    &raw mut off,
                    ptr::null_mut(),
                );
                assert!(!code.is_null(), "{p}");
                if jit {
                    assert_eq!(
                        pcre2_jit_compile_8(code, crate::jit::JIT_COMPLETE),
                        0,
                        "{p}"
                    );
                }
                let md = md_create(1);
                let got = (0..calls)
                    .map(|_| pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, mc))
                    .collect();
                pcre2_match_data_free_8(md);
                pcre2_code_free_8(code);
                got
            }
        };
        for (p, s, ml, dl, hl, want) in rows {
            // SAFETY: NULL general context; the context is live until freed.
            unsafe {
                let mc = pcre2_match_context_create_8(ptr::null_mut());
                if let Some(m) = ml {
                    assert_eq!(pcre2_set_match_limit_8(mc, m), 0);
                }
                if let Some(d) = dl {
                    assert_eq!(pcre2_set_depth_limit_8(mc, d), 0);
                }
                assert_eq!(pcre2_set_heap_limit_8(mc, hl), 0);
                let plain = answers(p, s, mc, false);
                assert_eq!(plain, vec![want; calls], "{p}: without the JIT");
                assert_eq!(
                    answers(p, s, mc, true),
                    plain,
                    "{p}: got = JIT, wanted = no JIT"
                );
                pcre2_match_context_free_8(mc);
            }
        }
    }

    /// ABI-013 and ABI-030 where the reuse score skips TIER's window: in a
    /// thread with no history a pattern's first match runs the VM (heap
    /// frames above 0, libpcre2's bounds for `\w+` on `the cat`: 0 to 4);
    /// after 100 patterns that each outlived their windows, the next four
    /// new patterns' first matches are the linear engine's (0, and bounds 0
    /// to 3). The test builds keep the score per thread. Under Miri the
    /// thread's score is set where the 100 patterns leave it
    /// (`reuse_for_tests`), since interpreting their 900 calls takes longer
    /// than the miri check allows.
    #[test]
    fn a_skipped_window_leaves_no_vm_state() {
        use crate::code::pcre2_compile_8;
        // (heap frames size, leftchar, rightchar) after `p`'s first match on
        // `s` with a fresh match data; `calls` more matches after it.
        fn first(p: &str, s: &[u8], calls: usize) -> (Pcre2Size, Pcre2Size, Pcre2Size) {
            let (mut err, mut off) = (0, 0usize);
            // SAFETY: the pattern, subject and out-parameters are valid;
            // every object is live until freed below.
            unsafe {
                let code = pcre2_compile_8(
                    p.as_ptr(),
                    p.len(),
                    0,
                    &raw mut err,
                    &raw mut off,
                    ptr::null_mut(),
                );
                assert!(!code.is_null(), "{p}");
                tier_up(code);
                let md = md_create(2);
                let run = || pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                assert!(run() > 0, "{p}: first match");
                // The size through the pointer first; then the bounds through a
                // borrow that ends before the pointer is used again.
                let size = pcre2_get_match_data_heapframes_size_8(md);
                let (left, right) = {
                    let m = borrow(md).unwrap();
                    (m.leftchar, m.rightchar)
                };
                let got = (size, left, right);
                for _ in 0..calls {
                    assert!(run() > 0, "{p}: later match");
                }
                pcre2_match_data_free_8(md);
                pcre2_code_free_8(code);
                got
            }
        }
        let window = std::thread::spawn(|| first(r"\w+(?#reuse fresh thread)", b"the cat", 0))
            .join()
            .unwrap();
        assert!(window.0 > 0, "no history: heap frames: got = 0, wanted > 0");
        assert_eq!((window.1, window.2), (0, 4), "no history: the VM's bounds");
        if cfg!(miri) {
            // Under Miri the 900 calls that raise the score take over 20
            // minutes: the thread is set where they leave it (a score past
            // the threshold, and a start count past the kept window at 0).
            cg_pcre2::linear::reuse_for_tests(100, 1);
        } else {
            let window_calls = cg_pcre2::linear::native::ENTRY_WINDOW as usize;
            for i in 0..100 {
                let p = format!("reuse-warm-{i}-x");
                first(&p, p.as_bytes(), window_calls);
            }
        }
        let seen: Vec<_> = (0..4)
            .map(|k| first(&format!(r"\w+(?#reuse after {k})"), b"the cat", 0))
            .collect();
        // Each skips: none of their start counts is a multiple of
        // `REUSE_PROBE`, whose kept windows
        // `linear::tests::patterns_that_outlive_their_windows_skip_the_next_ones`
        // pins.
        assert_eq!(
            seen,
            vec![(0, 0, 3); 4],
            "after outlived windows: (heap frames size, leftchar, rightchar), wanted the linear engine's"
        );
    }

    /// ABI-030 across TIER's window at 8 bits: a match data that ran the VM
    /// in the window keeps its state, so its heap frames size stays above 0
    /// once the linear engine answers; only a match data that never ran the
    /// VM reports 0 after the window.
    #[test]
    fn heapframes_size_after_the_window_is_the_match_datas() {
        use crate::code::pcre2_compile_8;
        let (mut err, mut off) = (0, 0usize);
        let s = b"xabcx";
        // SAFETY: the pattern, subject and out-parameters are valid; every
        // object is live until freed below.
        unsafe {
            // A pattern no other test compiles: the compile cache would share
            // one another test had taken through its window.
            let p = b"abc(?#heapframes after the window)";
            let code = pcre2_compile_8(
                p.as_ptr(),
                p.len(),
                0,
                &raw mut err,
                &raw mut off,
                ptr::null_mut(),
            );
            assert!(!code.is_null());
            tier_up(code);
            let run = |md: *mut MatchData| {
                let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
                assert_eq!(rc, 1, "rc");
                pcre2_get_match_data_heapframes_size_8(md)
            };
            let used = pcre2_match_data_create_8(2, ptr::null_mut());
            let window: Vec<_> = (0..cg_pcre2::linear::native::ENTRY_WINDOW)
                .map(|_| run(used))
                .collect();
            assert!(
                window.iter().all(|&n| n > 0),
                "the window's calls: got = {window:?}, wanted = each above 0"
            );
            let after = run(used);
            assert_eq!(
                after,
                window[window.len() - 1],
                "the match data that ran the VM, after the window"
            );
            let fresh = pcre2_match_data_create_8(2, ptr::null_mut());
            assert_eq!(run(fresh), 0, "a fresh match data, after the window");
            pcre2_match_data_free_8(fresh);
            pcre2_match_data_free_8(used);
            pcre2_code_free_8(code);
        }
    }

    /// CAP's deferred write: one that fails is the call's error in the
    /// match data too (`md.rc`, which the substring functions read), not
    /// only in the return code; and a mark a call left set (a panic before
    /// the write) is not the next call's.
    #[test]
    fn a_failed_deferred_write_is_recorded_and_a_left_mark_cleared() {
        use crate::code::pcre2_compile_8;
        // The automata this thread builds have no CAP state, so a write
        // asked for by a mark fails (`linear::cap_done`).
        cg_pcre2::linear::cap_off_for_tests();
        let (mut err, mut off) = (0, 0usize);
        let p = b"(a)b";
        let s = b"xab";
        // SAFETY: the pattern, subject and out-parameters are valid; every
        // object is live until freed below, and `m` is the only borrow of
        // `md` while it is used.
        unsafe {
            let code = pcre2_compile_8(
                p.as_ptr(),
                p.len(),
                0,
                &raw mut err,
                &raw mut off,
                ptr::null_mut(),
            );
            assert!(!code.is_null());
            tier_up(code);
            let md = md_create(2);
            let call = || pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
            assert_eq!(call(), 2, "a match");
            let m = borrow(md).unwrap();
            let regex = Arc::clone(m.code.as_ref().unwrap());
            m.state.cap_mark_for_tests();
            let rc = write_deferred(m, &regex, 2, s);
            assert_eq!(rc, codes::ERROR_INTERNAL, "the write's return code");
            assert_eq!(m.rc, codes::ERROR_INTERNAL, "md.rc after the write");
            drop(regex);
            borrow(md).unwrap().state.cap_mark_for_tests();
            assert_eq!(call(), 2, "the call after a mark was left");
            assert_eq!(rc_of(md), 2, "md.rc after it");
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(code);
        }
    }

    #[test]
    fn ovector_protocol() {
        // Two groups set out of four, five pairs: trailing groups unset,
        // the pair beyond the pattern's groups untouched.
        let mut ov = [1, 2, 3, 4, 9, 9, 9, 9, 9, 9];
        assert_eq!(ovector_rc(&mut ov, 2, 3), 2);
        assert_eq!(
            ov,
            [
                1,
                2,
                3,
                4,
                PCRE2_UNSET,
                PCRE2_UNSET,
                PCRE2_UNSET,
                PCRE2_UNSET,
                9,
                9
            ]
        );
        // Negative: too small an ovector gives rc 0 and no write past it.
        let mut storage = [5usize; 6];
        assert_eq!(ovector_rc(&mut storage[..4], 3, 5), 0);
        assert_eq!(storage, [5; 6]);
        let mut ov = [1, 2];
        assert_eq!(ovector_rc(&mut ov, 1, 0), 1);
        assert_eq!(ovector_rc(&mut ov, u32::MAX, u32::MAX), 0);
        assert_eq!(ov, [1, 2]);
    }

    #[test]
    fn copied_subject() {
        assert_eq!(copy_subject(b"abc").as_deref(), Some(&b"abc"[..]));
        assert_eq!(copy_subject(b"").as_deref(), Some(&b""[..]));
    }
}

#[cfg(test)]
thread_local! {
    /// Holds `pcre2_match` and `pcre2_jit_match` to the matcher, for the
    /// differential against the native code's entry.
    pub(crate) static NATIVE_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The calls the gate's copy ruled out on this thread ([`note_quick`]).
    static QUICK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Makes the next [`engine_hook`] on this thread panic.
    static ENGINE_PANIC: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Makes the next match call on this thread panic right after
/// [`before_engine`] ([`engine_hook`]).
#[cfg(test)]
pub(crate) fn panic_engine_for_tests() {
    ENGINE_PANIC.with(|f| f.set(true));
}

/// The calls the gate's copy ruled out on this thread since the last
/// call ([`note_quick`]).
#[cfg(test)]
pub(crate) fn quick_rejections_for_tests() -> u64 {
    QUICK.with(|c| c.replace(0))
}

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/matching.rs"]
mod kani_proofs;
