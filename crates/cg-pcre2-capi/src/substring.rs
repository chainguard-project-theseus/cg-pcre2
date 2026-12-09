//! The substring functions: extraction by number and by name, the
//! substring list, and name table lookup (design 5.3), at every
//! code-unit width (design 4.9 rule 7). Names, substrings, buffer sizes
//! and lengths are in code units of the width.
//!
//! Each follows upstream's `pcre2_substring.c` check for check and returns
//! its codes: the match's own failure code, `PCRE2_ERROR_PARTIAL` for a
//! group other than 0 after a partial match, `PCRE2_ERROR_NOSUBSTRING` for
//! a group the pattern does not have, `PCRE2_ERROR_UNAVAILABLE` for one the
//! ovector cannot hold, `PCRE2_ERROR_UNSET` for one that did not take part,
//! `PCRE2_ERROR_NOMEMORY` for a short buffer or a failed allocation, and
//! `PCRE2_ERROR_NOUNIQUESUBSTRING` for a duplicate name where only a unique
//! one will do.
//!
//! What upstream leaves undefined is refused instead (design 5.3): a NULL
//! or foreign match data or code pointer and a NULL required out-pointer
//! return `PCRE2_ERROR_NULL` / `PCRE2_ERROR_BADMAGIC`, and an ovector the
//! caller has edited to point outside the subject returns
//! `PCRE2_ERROR_INVALIDOFFSET` from every function (upstream checks only
//! in `pcre2_substring_length_bynumber` and reads out of bounds in
//! `pcre2_substring_list_get`). Nothing is written on any error.
//!
//! Blocks handed to C (`pcre2_substring_get_*`, `pcre2_substring_list_get`)
//! come from the match data's allocator, as upstream, behind a private
//! [`Header`] that records that allocator and a magic word per block kind
//! and width, so the free functions ignore a pointer of the other kind or
//! another width. The list block's layout from the list pointer on is
//! upstream's (design 3.3).

use core::ffi::{c_int, c_void};
use core::ptr;

#[cfg(verus_keep_ghost)]
use cg_pcre2::budget::spec_capacity;
use cg_pcre2::{Regex, Width, codes};

use crate::code::{CCode, Code};
use crate::matching::{MatchData, Subject};
#[cfg(verus_keep_ghost)]
use crate::object::CBuf;
use crate::object::{
    self, CDealloc, CName, CObj, COut, CSized, DEAD_MAGIC, MemBlock, Memctl, Object, OutBuf,
};
use crate::width::{self, Unit};
use crate::{PCRE2_UNSET, Pcre2Size, guard};
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, PointsToRaw, ptr_mut_write, ptr_ref};

verus! {

/// The magic word of a `pcre2_substring_get_*` block of `U`'s width.
pub(crate) uninterp spec fn spec_string_magic<U>() -> u64;

/// The magic word of a `pcre2_substring_list_get` block of `U`'s width.
pub(crate) uninterp spec fn spec_list_magic<U>() -> u64;

/// Magic word of a `pcre2_substring_get_*` block of the width.
///
/// Trusted (verus/theorems/CE4.md, S-ce7): `width::magic` is a
/// `from_be_bytes`, which Verus does not evaluate, so the value is named,
/// not stated.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn string_magic<U: Unit>() -> (r: u64)
    ensures
        r == spec_string_magic::<U>(),
{
    width::magic(*b"pcre3ss", U::TAG)
}

/// Magic word of a `pcre2_substring_list_get` block of the width.
///
/// Trusted (verus/theorems/CE4.md, S-ce7), as [`string_magic`].
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn list_magic<U: Unit>() -> (r: u64)
    ensures
        r == spec_list_magic::<U>(),
{
    width::magic(*b"pcre3sl", U::TAG)
}

/// The magic words of the blocks [`alloc_block`] makes at the width of
/// `U`, the kinds [`free_block`] frees: the substring and list blocks',
/// `pcre2_pattern_convert`'s (convert.rs) and `pcre2_serialize_encode`'s
/// (serialize.rs).
pub(crate) open spec fn block_kind<U: Unit>(m: u64) -> bool {
    ||| m == spec_string_magic::<U>()
    ||| m == spec_list_magic::<U>()
    ||| m == crate::convert::converted_magic::<U>()
    ||| m == crate::serialize::stream_magic::<U>()
}

/// What precedes every block [`alloc_block`] hands to C (the substring
/// functions', the converted patterns and the serialized streams), in the
/// role of upstream's `pcre2_memctl` header.
#[repr(C)]
#[derive(Debug)]
struct Header {
    magic: u64,
    memctl: Memctl,
}

/// Bytes from the start of a block to the pointer C gets. A multiple of 8,
/// so the list's pointers and lengths, and every width's units, are
/// aligned.
// Verus does not evaluate size_of in a const: the value is given by
// axiom_header_size (S-ce7).
#[verifier::external_body]
pub(crate) const HEADER: usize = size_of::<Header>();

/// Trusted (verus/theorems/CE4.md, S-ce7): [`HEADER`] is
/// `size_of::<Header>()`, by its definition, and below `isize::MAX`.
axiom fn axiom_header_size()
    ensures
        HEADER == vstd::layout::size_of::<Header>(),
        HEADER < isize::MAX,
;

/// A block's header and the right to free the block, which
/// [`alloc_block`] hands back with the payload's bytes: the success paths
/// send them to C with the block ([`axiom_block`] brings them back for a
/// free).
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct Fresh {
    tracked hdr: PointsTo<Header>,
    tracked blk: MemBlock,
}

impl Fresh {
    /// The magic word the block's header holds.
    pub(crate) closed spec fn magic(self) -> u64 {
        self.hdr.value().magic
    }

    /// The allocator the block's header records.
    pub(crate) closed spec fn memctl(self) -> Memctl {
        self.hdr.value().memctl
    }

    /// The tokens of the block whose payload starts at `p`: the header's
    /// initialised permission just before it, of `p`'s provenance, and the
    /// right to free the whole block (`HEADER` bytes and `payload`).
    pub(crate) closed spec fn of(self, p: *mut u8, payload: int) -> bool {
        &&& self.hdr.ptr() == hdr_at(p)
        &&& p@.addr >= HEADER
        &&& self.hdr.ptr()@.addr != 0
        &&& self.hdr.is_init()
        &&& self.blk.ptr() == hdr_block(self.hdr.ptr())
        &&& self.blk.size() == HEADER + payload
        &&& self.blk.memctl() == self.hdr.value().memctl
    }
}

/// A header's address as the block's.
spec fn hdr_block(h: *mut Header) -> *mut c_void {
    vstd::raw_ptr::ptr_mut_from_data::<c_void>(
        vstd::raw_ptr::PtrData::<c_void> { addr: h@.addr, provenance: h@.provenance, metadata: () },
    )
}

/// The header pointer `HEADER` bytes before a payload pointer.
spec fn hdr_at(p: *mut u8) -> *mut Header {
    vstd::raw_ptr::ptr_mut_from_data::<Header>(
        vstd::raw_ptr::PtrData::<Header> { addr: (p@.addr - HEADER) as usize, provenance: p@.provenance, metadata: () },
    )
}

/// The payload pointer `HEADER` bytes into a block
/// (`block.cast::<u8>().add(HEADER)`), and the block's permission back.
///
/// Trusted (verus/theorems/CE4.md, S-ce7): `<*mut u8>::add` within the
/// block, whose permission covers its first `HEADER` bytes, so the offset
/// stays inside it.
///
/// # Safety
///
/// `raw` is the permission of the block at `block` from
/// [`Memctl::malloc_block`], at least `HEADER` bytes.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn payload_of(block: *mut c_void, raw: Tracked<PointsToRaw>) -> (r: (*mut u8, Tracked<PointsToRaw>))
    requires
        forall|i: int| block@.addr <= i < block@.addr + HEADER ==> raw@.dom().contains(i),
        raw@.provenance() == block@.provenance,
    ensures
        r.0@.addr == block@.addr + HEADER,
        r.0@.provenance == block@.provenance,
        r.1@ == raw@,
{
    // SAFETY: the block's first HEADER bytes are its permission's, so the
    // result is within it (or one past its end for an empty payload).
    (unsafe { block.cast::<u8>().add(HEADER) }, raw)
}

/// Zeroes the `len` bytes at `p` (`p.write_bytes(0, len)`), and gives the
/// permission back.
///
/// Trusted (verus/theorems/CE4.md, S-ce7): the permission covers those
/// bytes.
///
/// # Safety
///
/// `raw` is the permission of a block from [`Memctl::malloc_block`] that
/// holds the `len` bytes at `p`.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn zero(p: *mut u8, len: usize, raw: Tracked<PointsToRaw>) -> (r: Tracked<PointsToRaw>)
    requires
        forall|i: int| p@.addr <= i < p@.addr + len ==> raw@.dom().contains(i),
        raw@.provenance() == p@.provenance,
    ensures
        r@ == raw@,
{
    // SAFETY: the `len` bytes at `p` are in the block and nothing else
    // refers to them (their permission).
    unsafe { p.write_bytes(0, len) };
    raw
}

/// The buffer token of bytes verified code owns: a permission to exactly
/// the `len` bytes at `p`, of `p`'s provenance, used up.
///
/// Trusted (verus/theorems/CE4.md, S-ce7): what a `PointsToRaw` stands
/// for, in the terms of [`object::CBuf`]'s contract (`len` writable bytes
/// that nothing else accesses), which [`OutBuf::from_c`] turns into a
/// slice.
pub(crate) axiom fn axiom_raw_cbuf(tracked raw: PointsToRaw, p: *mut u8, len: usize) -> (tracked r: CBuf<u8>)
    requires
        raw.is_range(p@.addr as int, len as int),
        raw.provenance() == p@.provenance,
    ensures
        r.is(p, len),
;

/// Allocates `payload` zeroed bytes behind a [`Header`] from `memctl` and
/// returns the payload pointer, with the permission to its bytes and the
/// block's other tokens ([`Fresh`]). `None` if the size overflows, the
/// allocator fails, or its block is not aligned for the header (design 5.3
/// rule 8). The payload starts a multiple of 8 bytes into an aligned
/// block, so it is aligned for every code unit's width.
pub(crate) fn alloc_block(memctl: Memctl, magic: u64, payload: usize) -> (r: Option<(*mut u8, Tracked<PointsToRaw>, Tracked<Fresh>)>)
    ensures
        r matches Some((p, raw, fresh)) ==> {
            &&& raw@.is_range(p@.addr as int, payload as int)
            &&& raw@.provenance() == p@.provenance
            &&& fresh@.of(p, payload as int)
            &&& fresh@.magic() == magic
            &&& fresh@.memctl() == memctl
            &&& p@.addr != 0
        },
{
    broadcast use vstd::raw_ptr::axiom_ptr_mut_from_data;

    let total = HEADER.checked_add(payload)?;
    let (block, Tracked(raw), Tracked(blk)) = memctl.malloc_block(total);
    if block.is_null() {
        return None;
    }
    let header = block.cast::<Header>();
    if !header.is_aligned() {
        // SAFETY: `raw` and `blk` are the tokens `malloc_block` gave for
        // `block`.
        unsafe { memctl.free_block(block, Tracked(raw), Tracked(blk)) };
        return None;
    }
    proof {
        axiom_header_size();
    }
    // SAFETY: `raw` is the block's permission, from malloc_block, over
    // its `total` bytes, HEADER of them first.
    let (p, Tracked(raw)) = unsafe { payload_of(block, Tracked(raw)) };
    // SAFETY: `raw` covers the payload's bytes, the last `payload` of the
    // block's.
    let Tracked(raw) = unsafe { zero(p, payload, Tracked(raw)) };
    let ghost a = block@.addr as int;
    let tracked (hraw, praw) = raw.split(Set::range(a, a + HEADER as int));
    proof {
        assert(praw.dom() =~= Set::range(a + HEADER as int, a + total as int));
    }
    let tracked mut hdr = hraw.into_typed::<Header>(header@.addr);
    // `header` is non-NULL, aligned (checked above) and the block holds
    // at least HEADER bytes.
    ptr_mut_write(header, Tracked(&mut hdr), Header { magic, memctl });
    Some((p, Tracked(praw), Tracked(Fresh { hdr, blk })))
}

/// The first 8 bytes of the header before a payload pointer C hands back,
/// during the call.
pub(crate) uninterp spec fn magic_before(p: *mut u8) -> u64;

/// The header before a non-NULL block pointer
/// (`p.wrapping_sub(HEADER).cast::<Header>()`).
///
/// Trusted (verus/theorems/CE4.md, S-ce7): `wrapping_sub` keeps the
/// provenance and subtracts the address.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn header_of(p: *mut u8) -> (h: *mut Header)
    ensures
        h == hdr_at(p),
{
    p.wrapping_sub(HEADER).cast::<Header>()
}

/// Reads the magic word of the header before a non-NULL block pointer,
/// and gives `p`'s token back.
///
/// Trusted (verus/theorems/CE4.md, S-ce8): the frees' caller contract
/// (`pcre2_substring_free`, `pcre2_substring_list_free`,
/// `pcre2_converted_pattern_free`, `pcre2_serialize_free`) gives the
/// `HEADER` bytes before it as readable; `read_unaligned` does not rely
/// on alignment.
///
/// # Safety
///
/// `tok` is `p`'s token from [`object::c_dealloc`]: `p` is a block
/// pointer the frees' caller contract covers.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
#[allow(unused_variables)]
unsafe fn block_magic(p: *mut u8, header: *mut Header, tok: Tracked<CDealloc>) -> (r: (u64, Tracked<CDealloc>))
    requires
        tok@.ptr() == p as *mut c_void,
        header == hdr_at(p),
        p@.addr != 0,
    ensures
        r.0 == magic_before(p),
        r.1@ == tok@,
{
    // SAFETY: caller contract: the HEADER bytes before `p` are the header
    // alloc_block wrote; read_unaligned does not rely on alignment.
    (unsafe { header.cast::<u64>().read_unaligned() }, tok)
}

/// Trusted (verus/theorems/CE4.md, S-ce8, the C contract of the frees): a
/// non-NULL pointer C hands back to a free ([`object::c_dealloc`]'s
/// token) whose header holds a block kind's magic word of the width
/// ([`block_kind`]) is a block of that kind [`alloc_block`] made and C has
/// not freed: its tokens, which the success paths sent to C with it, and
/// the permission to its payload.
axiom fn axiom_block<U: Unit>(tracked tok: CDealloc, p: *mut u8) -> (tracked r: (PointsToRaw, Fresh))
    requires
        tok.ptr() == p as *mut c_void,
        p@.addr != 0,
        block_kind::<U>(magic_before(p)),
    ensures
        r.1.of(p, r.1.blk.size() - HEADER),
        r.1.blk.size() >= HEADER,
        r.0.is_range(p@.addr as int, r.1.blk.size() - HEADER),
        r.0.provenance() == p@.provenance,
        r.1.hdr.value().magic == magic_before(p),
;

/// Returns a block to the allocator its header records, after overwriting
/// the header's magic word, with all of its tokens: so each block is freed
/// at most once, and its magic is gone first.
///
/// # Safety
///
/// `payload` and `fresh` are the block's tokens, as [`alloc_block`] made
/// them (or [`axiom_block`] gives them back), not used again.
// `p` names the payload in the contract only.
#[allow(unused_variables)]
unsafe fn release(p: *mut u8, header: *mut Header, Tracked(payload): Tracked<PointsToRaw>, Tracked(fresh): Tracked<Fresh>)
    requires
        header == hdr_at(p),
        fresh.of(p, fresh.blk.size() - HEADER),
        fresh.blk.size() >= HEADER,
        payload.is_range(p@.addr as int, fresh.blk.size() - HEADER),
        payload.provenance() == p@.provenance,
{
    broadcast use vstd::raw_ptr::axiom_ptr_mut_from_data;

    let tracked Fresh { mut hdr, blk } = fresh;
    let memctl = ptr_ref(header, Tracked(&hdr)).memctl;
    // A header is plain data: its bytes go back raw once the magic word
    // is gone.
    ptr_mut_write(header, Tracked(&mut hdr), Header { magic: DEAD_MAGIC, memctl });
    proof {
        hdr.leak_contents();
        axiom_header_size();
    }
    let tracked hraw = hdr.into_raw();
    let tracked raw = hraw.join(payload);
    proof {
        assert(raw.dom() =~= Set::range(header@.addr as int, header@.addr + blk.size()));
    }
    // SAFETY: `raw` and `blk` are the whole block's tokens.
    unsafe { memctl.free_block(header.cast::<c_void>(), Tracked(raw), Tracked(blk)) };
}

/// Frees a block from [`alloc_block`] given its payload pointer. NULL is
/// ignored, as upstream's frees ignore it, and so is a pointer whose
/// header lacks `magic`, the kind's word of the width (design 5.3: a
/// foreign or freed pointer, or a block of another kind or width), which
/// upstream frees regardless (ABI-037). Whether the block was freed:
/// exactly when `p` is non-NULL and its header holds `magic`.
///
/// # Safety
///
/// `tok` is `p`'s token from [`object::c_dealloc`] (the frees' caller
/// contract: NULL or a block from [`alloc_block`], not used again).
pub(crate) unsafe fn free_block<U: Unit>(p: *mut u8, magic: u64, Tracked(tok): Tracked<CDealloc>) -> (freed: bool)
    requires
        tok.ptr() == p as *mut c_void,
        block_kind::<U>(magic),
    ensures
        freed == (p@.addr != 0 && magic_before(p) == magic),
{
    if p.is_null() {
        return false;
    }
    let header = header_of(p);
    // SAFETY: the caller contract above: `tok` is `p`'s c_dealloc token.
    let (m, Tracked(tok)) = unsafe { block_magic(p, header, Tracked(tok)) };
    if m != magic {
        return false;
    }
    let tracked (payload, fresh) = axiom_block::<U>(tok, p);
    // SAFETY: `axiom_block` gave back the block's own tokens, used once.
    unsafe { release(p, header, Tracked(payload), Tracked(fresh)) };
    true
}

} // verus!

const _: () = assert!(HEADER.is_multiple_of(align_of::<*mut u8>()));

verus! {

/// `a` is before `b` in `PRIV(strcmp)`'s order, at `k`: the units before
/// `k` are the same, and at `k` either `a`'s unit has the smaller value or
/// `a` has ended and `b` has not (`a` a strict prefix of `b`).
spec fn less_at<U: Unit>(a: Seq<U>, b: Seq<U>, k: int) -> bool {
    &&& 0 <= k <= a.len()
    &&& k <= b.len()
    &&& forall|j: int| 0 <= j < k ==> a[j] == b[j]
    &&& (k < a.len() && k < b.len() && a[k].spec_value() < b[k].spec_value()) || (k == a.len() && k < b.len())
}

/// `a` is before `b` in `PRIV(strcmp)`'s order.
spec fn names_less<U: Unit>(a: Seq<U>, b: Seq<U>) -> bool {
    exists|k: int| #[trigger] less_at(a, b, k)
}

/// No two names are each before the other, and no name is before itself.
proof fn lemma_names_less_asym<U: Unit>(a: Seq<U>, b: Seq<U>)
    ensures
        !(names_less(a, b) && names_less(b, a)),
        names_less(a, b) ==> a != b,
{
    if names_less(a, b) {
        let k1 = choose|k: int| #[trigger] less_at(a, b, k);
        if names_less(b, a) {
            let k2 = choose|k: int| #[trigger] less_at(b, a, k);
            if k1 < k2 {
                assert(b[k1] == a[k1]);
            } else if k2 < k1 {
                assert(a[k2] == b[k2]);
            }
        }
    }
}

/// `a` against `b` unit by unit, by value, as `PRIV(strcmp)`: the first
/// unit that differs decides, then the shorter string is less. (An index
/// loop: vstd does not specify `Iterator::cmp`.)
#[inline(always)]
fn cmp_names<U: Unit>(a: &[U], b: &[U]) -> (r: core::cmp::Ordering)
    ensures
        r == core::cmp::Ordering::Equal <==> a@ == b@,
        r == core::cmp::Ordering::Less <==> names_less(a@, b@),
        r == core::cmp::Ordering::Greater <==> names_less(b@, a@),
{
    proof {
        lemma_names_less_asym(a@, b@);
        lemma_names_less_asym(b@, a@);
    }
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0;
    while i < n
        invariant
            n <= a@.len(),
            n <= b@.len(),
            n == a@.len() || n == b@.len(),
            i <= n,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases n - i,
    {
        let x = a[i].value();
        let y = b[i].value();
        if x < y {
            proof {
                assert(less_at(a@, b@, i as int));
            }
            return core::cmp::Ordering::Less;
        }
        if x > y {
            proof {
                assert(less_at(b@, a@, i as int));
            }
            return core::cmp::Ordering::Greater;
        }
        proof {
            U::lemma_value_injective(a@[i as int], b@[i as int]);
        }
        i += 1;
    }
    if a.len() < b.len() {
        proof {
            assert(less_at(a@, b@, i as int));
        }
        core::cmp::Ordering::Less
    } else if a.len() > b.len() {
        proof {
            assert(less_at(b@, a@, i as int));
        }
        core::cmp::Ordering::Greater
    } else {
        proof {
            assert(a@ =~= b@);
        }
        core::cmp::Ordering::Equal
    }
}

/// What the substring functions read from a match data block.
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
struct MatchView<'a, U: Unit> {
    rc: c_int,
    /// The last match was `pcre2_dfa_match`'s ([`crate::matching::BY_DFA`]).
    by_dfa: bool,
    regex: Option<&'a Regex<U>>,
    ovector: &'a [Pcre2Size],
    subject: &'a [U],
    memctl: Memctl,
}

impl<'a, U: Unit> MatchView<'a, U> {
    /// Upstream's `pcre2_substring_length_bynumber` checks, returning the
    /// substring itself. A start beyond the end (`\K` in a lookahead) gives
    /// the empty string, as upstream. After `pcre2_dfa_match` the ovector
    /// holds alternative matches, not groups: upstream skips the group
    /// checks and reports pairs at or above the return code as unset.
    fn by_number(&self, n: u32) -> (r: Result<&'a [U], c_int>)
        ensures
            self.rc == codes::ERROR_PARTIAL && n > 0 ==> r == Err::<&[U], c_int>(codes::ERROR_PARTIAL),
            self.rc != codes::ERROR_PARTIAL && self.rc < 0 ==> r == Err::<&[U], c_int>(self.rc),
            r matches Ok(s) ==> s@.len() <= self.subject@.len(),
    {
        let count = if self.rc == codes::ERROR_PARTIAL {
            if n > 0 {
                return Err(codes::ERROR_PARTIAL);
            }
            0
        } else if self.rc < 0 {
            return Err(self.rc);
        } else {
            self.rc.unsigned_abs()
        };
        if self.by_dfa {
            if usize::try_from(n).map_or(true, |i: usize| -> (b: bool) ensures b == (i >= self.ovector@.len() / 2) { i >= self.ovector.len() / 2 }) {
                return Err(codes::ERROR_UNAVAILABLE);
            }
            if count != 0 && n >= count {
                return Err(codes::ERROR_UNSET);
            }
            return self.pair(n);
        }
        // No match call yet: there is no pattern, so no group either
        // (upstream dereferences a NULL code here).
        let Some(regex) = self.regex else {
            return Err(codes::ERROR_NOSUBSTRING);
        };
        if n > regex.capture_count() {
            return Err(codes::ERROR_NOSUBSTRING);
        }
        self.pair(n)
    }

    /// The substring of ovector pair `n`: `PCRE2_ERROR_UNAVAILABLE` beyond
    /// the ovector, `PCRE2_ERROR_UNSET` for an unset pair.
    fn pair(&self, n: u32) -> (r: Result<&'a [U], c_int>)
        ensures
            n as int * 2 + 2 > self.ovector@.len() ==> r == Err::<&[U], c_int>(codes::ERROR_UNAVAILABLE),
            n as int * 2 + 2 <= self.ovector@.len() && self.ovector@[n as int * 2] == PCRE2_UNSET
                ==> r == Err::<&[U], c_int>(codes::ERROR_UNSET),
            r matches Ok(s) ==> s@.len() <= self.subject@.len(),
    {
        let i = usize::try_from(n).map_err(|_| codes::ERROR_UNAVAILABLE)?;
        proof {
            // An ovector has at most usize::MAX entries, so a pair inside
            // it has offsets that do not overflow.
            vstd::slice::axiom_spec_len(self.ovector);
        }
        // (A `get(at..at.checked_add(2)?)` chain and a `&[left, right]`
        // pattern.)
        let pair = match i.checked_mul(2) {
            Some(at) => match at.checked_add(2) {
                Some(end) => self.ovector.get(at..end),
                None => None,
            },
            None => None,
        };
        let Some(pair) = pair else {
            return Err(codes::ERROR_UNAVAILABLE);
        };
        let (Some(&left), Some(&right)) = (pair.first(), pair.last()) else {
            return Err(codes::ERROR_UNAVAILABLE);
        };
        if left == PCRE2_UNSET {
            return Err(codes::ERROR_UNSET);
        }
        self.slice(left, right).ok_or(codes::ERROR_INVALIDOFFSET)
    }

    /// The subject between two ovector offsets, empty when `left >=
    /// right`; `None` if either lies outside the subject.
    fn slice(&self, left: Pcre2Size, right: Pcre2Size) -> (r: Option<&'a [U]>)
        ensures
            r is None <==> left > self.subject@.len() || right > self.subject@.len(),
            r matches Some(s) ==> left <= right ==> s@ == self.subject@.subrange(left as int, right as int),
            r matches Some(s) ==> left >= right ==> s@.len() == 0,
    {
        if left > self.subject.len() || right > self.subject.len() {
            return None;
        }
        // (A `right.max(left)`.)
        let end = if right >= left { right } else { left };
        self.subject.get(left..end)
    }

    /// Upstream's by-name rule: the first group with the name that is set,
    /// else `PCRE2_ERROR_UNSET` if any such group fits the ovector, else
    /// `PCRE2_ERROR_UNAVAILABLE`. Returns the group number, to go through
    /// [`MatchView::by_number`].
    fn by_name(&self, name: &[U]) -> (r: Result<u32, c_int>)
        ensures
            self.regex is None ==> r == Err::<u32, c_int>(codes::ERROR_NOSUBSTRING),
    {
        let Some(regex) = self.regex else {
            return Err(codes::ERROR_NOSUBSTRING);
        };
        let names = NameTable::of(regex);
        let (first, last) = names.scan(name)?;
        let pairs = self.ovector.len() / 2;
        let mut fail = codes::ERROR_UNAVAILABLE;
        // Each entry with the name (a `for e in first..=last` loop).
        let mut e = first;
        while e <= last
            invariant
                last < names.count,
                first <= e <= last + 1,
                self.regex is Some,
                pairs == self.ovector@.len() / 2,
            decreases last + 1 - e,
        {
            let n = names.group(e).ok_or(codes::ERROR_INTERNAL)?;
            if usize::from(n) < pairs {
                // (An `is_some_and` on `get`.)
                let set = match self.ovector.get(usize::from(n) * 2) {
                    Some(&l) => l != PCRE2_UNSET,
                    None => false,
                };
                if set {
                    return Ok(u32::from(n));
                }
                fail = codes::ERROR_UNSET;
            }
            e += 1;
        }
        Err(fail)
    }
}

/// A pattern's name table in upstream's layout for the width (design
/// 3.3): each entry is the group number (two big-endian bytes at 8 bits,
/// one unit at 16 and 32, upstream's `IMM2_SIZE`), then the name and its
/// zero units.
#[derive(Debug)]
struct NameTable<'a, U> {
    table: &'a [U],
    entry: usize,
    count: usize,
}

/// Units an entry's group number takes (upstream's `IMM2_SIZE`).
spec fn spec_head_len<U: Unit>() -> usize {
    match U::WIDTH {
        Width::W8 => 2,
        _ => 1,
    }
}

/// [`spec_head_len`].
fn head_len<U: Unit>() -> (r: usize)
    ensures
        r == spec_head_len::<U>(),
        1 <= r <= 2,
{
    if matches!(U::WIDTH, Width::W8) {
        2
    } else {
        1
    }
}

impl<'a, U: Unit> NameTable<'a, U> {
    fn of(regex: &'a Regex<U>) -> Self {
        Self::with_table(regex, regex.name_table())
    }

    /// `regex`'s table as laid out in `table` (a code block's copy).
    fn with_table(regex: &Regex<U>, table: &'a [U]) -> (r: Self)
        ensures
            r.table@ == table@,
    {
        let info = regex.info_current();
        let (entry, count) = (info.name_entry_size, info.name_count);
        NameTable {
            table,
            entry: usize::try_from(entry).unwrap_or(0),
            count: usize::try_from(count).unwrap_or(0),
        }
    }

    /// The units of entry `i`; `None` outside the table.
    fn entry(&self, i: usize) -> (r: Option<&'a [U]>)
        ensures
            r matches Some(e) ==> e@.len() == self.entry
                && e@ == self.table@.subrange(i * self.entry, i * self.entry + self.entry),
    {
        let start = i.checked_mul(self.entry)?;
        self.table.get(start..start.checked_add(self.entry)?)
    }

    /// The group number of entry `i`: its head units, big-endian by
    /// value (a `try_fold` over them).
    fn group(&self, i: usize) -> (r: Option<u16>)
        ensures
            r is Some ==> self.entry >= spec_head_len::<U>(),
    {
        let head = self.entry(i)?.get(..head_len::<U>())?;
        let mut n: u32 = 0;
        let mut k = 0;
        while k < head.len()
            invariant
                k <= head@.len(),
            decreases head@.len() - k,
        {
            n = n.checked_mul(256)?.checked_add(head[k].value())?;
            k += 1;
        }
        u16::try_from(n).ok()
    }

    /// The name of entry `i`, up to its zero unit.
    fn name(&self, i: usize) -> (r: Option<&'a [U]>)
        ensures
            r matches Some(s) ==> forall|k: int| 0 <= k < s@.len() ==> (#[trigger] s@[k]).spec_value() != 0,
    {
        let rest = self.entry(i)?.get(head_len::<U>()..)?;
        // The zero unit, or the end (an `iter().position(..).unwrap_or`).
        let mut end = 0;
        while end < rest.len()
            invariant
                end <= rest@.len(),
                forall|k: int| 0 <= k < end ==> (#[trigger] rest@[k]).spec_value() != 0,
            decreases rest@.len() - end,
        {
            if rest[end].value() == 0 {
                break;
            }
            end += 1;
        }
        rest.get(..end)
    }

    /// Entry `i` names `name`.
    fn same(&self, i: usize, name: &[U]) -> bool {
        match self.name(i) {
            Some(n) => matches!(cmp_names(n, name), core::cmp::Ordering::Equal),
            None => false,
        }
    }

    /// Upstream's `pcre2_substring_nametable_scan` search: a binary chop
    /// for `name` (compared unit by unit, as `PRIV(strcmp)`), then out to
    /// the neighbouring entries with the same name. The first and last
    /// entry indexes, or `PCRE2_ERROR_NOSUBSTRING`.
    fn scan(&self, name: &[U]) -> (r: Result<(usize, usize), c_int>)
        ensures
            r matches Ok((f, l)) ==> f <= l < self.count,
            r is Err ==> r == Err::<(usize, usize), c_int>(codes::ERROR_NOSUBSTRING),
    {
        let (mut bot, mut top) = (0, self.count);
        while top > bot
            invariant
                bot <= top <= self.count,
            decreases top - bot,
        {
            let mid = bot + (top - bot) / 2;
            let here = self.name(mid).ok_or(codes::ERROR_NOSUBSTRING)?;
            match cmp_names(name, here) {
                core::cmp::Ordering::Equal => {
                    let mut first = mid;
                    while first > 0 && self.same(first - 1, name)
                        invariant
                            first <= mid,
                        decreases first,
                    {
                        first -= 1;
                    }
                    let mut last = mid;
                    while last + 1 < self.count && self.same(last + 1, name)
                        invariant
                            mid <= last < self.count,
                        decreases self.count - last,
                    {
                        last += 1;
                    }
                    return Ok((first, last));
                },
                core::cmp::Ordering::Greater => bot = mid + 1,
                core::cmp::Ordering::Less => top = mid,
            }
        }
        Err(codes::ERROR_NOSUBSTRING)
    }
}

/// Converts a length or count to `c_int`, as a return value.
fn int(n: usize) -> (r: c_int)
    ensures
        n <= i32::MAX ==> r == n,
        n > i32::MAX ==> r == codes::ERROR_INTERNAL,
{
    c_int::try_from(n).unwrap_or(codes::ERROR_INTERNAL)
}

} // verus!

verus! {

/// The caller's subject of the last match, `len` units at `ptr`
/// (`slice::from_raw_parts`); empty for NULL or 0.
///
/// Trusted (verus/theorems/CE3.md, S-ce6): upstream's contract that the
/// subject of the last match stays valid while the match data is read
/// (unless it was copied), and a span `pcre2_match` already checked.
///
/// # Safety
///
/// `ptr` is NULL or points to `len` readable, aligned units, valid and
/// unchanged for `'a`.
#[verifier::external_body]
#[inline(always)]
unsafe fn borrowed_units<'a, U>(ptr: *const U, len: usize) -> &'a [U] {
    if ptr.is_null() || len == 0 {
        &[]
    } else {
        // SAFETY: the contract above.
        unsafe { core::slice::from_raw_parts(ptr, len) }
    }
}

/// Borrows the parts of a match data block the substring functions read:
/// `PCRE2_ERROR_NULL` / `PCRE2_ERROR_BADMAGIC` for a NULL or foreign
/// pointer (or one of another width).
///
/// # Safety
///
/// `obj` is the token of `md` ([`object::c_object`]'s contract); unless the
/// last match used `PCRE2_COPY_MATCHED_SUBJECT`, its subject is still
/// valid for `'a` (upstream's contract).
unsafe fn view_in<'a, U: Unit>(md: *const MatchData<U>, Tracked(obj): Tracked<&'a CObj<MatchData<U>>>) -> (r:
    Result<MatchView<'a, U>, c_int>)
    where MatchData<U>: Object,
    requires
        obj.ptr() == md as *mut MatchData<U>,
    ensures
        md@.addr == 0 ==> r == Err::<MatchView<'a, U>, c_int>(codes::ERROR_NULL),
        md@.addr != 0 && !obj.is_live() ==> r == Err::<MatchView<'a, U>, c_int>(codes::ERROR_BADMAGIC),
        r is Ok <==> obj.is_live(),
{
    let md: &'a MatchData<U> = object::get_in(md, Tracked(obj))?;
    let subject: &'a [U] = match &md.subject {
        Subject::None => &[],
        Subject::Owned(copy) => copy,
        // SAFETY: the caller contract above.
        Subject::Borrowed { ptr, len } => unsafe { borrowed_units(*ptr, *len) },
    };
    let regex: Option<&'a Regex<U>> = match &md.code {
        Some(code) => Some(&**code),
        None => None,
    };
    Ok(MatchView {
        rc: md.rc,
        by_dfa: md.options & crate::matching::BY_DFA != 0,
        regex,
        ovector: md.ovector.as_slice(),
        subject,
        memctl: md.memctl(),
    })
}

/// Reads a name ending in a zero unit: `PCRE2_ERROR_NULL` for NULL.
///
/// # Safety
///
/// `tok` is the token of `name` ([`object::c_name`]'s contract), and the
/// slice lives no longer than its borrow.
unsafe fn name_arg_in<U: Unit>(name: *const U, Tracked(tok): Tracked<&CName<U>>) -> (r: Result<&[U], c_int>)
    requires
        tok.ptr() == name,
    ensures
        name@.addr == 0 ==> r == Err::<&[U], c_int>(codes::ERROR_NULL),
{
    if name.is_null() {
        return Err(codes::ERROR_NULL);
    }
    // SAFETY: the caller contract above; not NULL.
    Ok(unsafe { object::c_name_units(name, Tracked(tok)) })
}

impl<'a, U: Unit> MatchView<'a, U> {
    /// Resolves a name argument to a group number, then the substring.
    /// After `pcre2_dfa_match` there are no groups to name:
    /// `PCRE2_ERROR_DFA_UFUNC` before anything else, as upstream.
    ///
    /// # Safety
    ///
    /// As [`name_arg_in`].
    unsafe fn by_name_arg_in(&self, name: *const U, Tracked(tok): Tracked<&CName<U>>) -> (r: Result<
        &'a [U],
        c_int,
    >)
        requires
            tok.ptr() == name,
        ensures
            self.by_dfa ==> r == Err::<&[U], c_int>(codes::ERROR_DFA_UFUNC),
            !self.by_dfa && name@.addr == 0 ==> r == Err::<&[U], c_int>(codes::ERROR_NULL),
    {
        if self.by_dfa {
            return Err(codes::ERROR_DFA_UFUNC);
        }
        // SAFETY: the caller contract above.
        let name = unsafe { name_arg_in(name, Tracked(tok)) }?;
        let n = self.by_name(name)?;
        self.by_number(n)
    }
}

/// Copies `s` and a zero unit into the caller's buffer of `*sizeptr`
/// units and sets `*sizeptr` to its length; `PCRE2_ERROR_NOMEMORY`,
/// writing nothing, when it does not fit.
///
/// # Safety
///
/// `sized` is the token of `buffer` and `sizeptr` ([`object::c_sized`]'s
/// contract).
unsafe fn copy_out_in<U: Unit>(s: &[U], buffer: *mut U, sizeptr: *mut Pcre2Size, Tracked(sized): Tracked<CSized<U>>) -> (r:
    c_int)
    requires
        sized.buf() == buffer,
        sized.lenp() == sizeptr,
        sizeptr@.addr != 0,
{
    let tracked (mut len_perm, buf) = sized.into_parts();
    let capacity = *ptr_ref(sizeptr, Tracked(&len_perm));
    let needed = match s.len().checked_add(1) {
        Some(needed) if needed <= capacity => needed,
        _ => return codes::ERROR_NOMEMORY,
    };
    if buffer.is_null() {
        return codes::ERROR_NULL;
    }
    // The slice spans the units written, within a slice's limit (a span
    // past it could not hold `s`, so this is never taken).
    if width::byte_len::<U>(needed).is_none() {
        return codes::ERROR_INTERNAL;
    }
    // SAFETY: the token's contract: `capacity >= needed` writable units at
    // `buffer`, which is not NULL.
    let mut out = OutBuf::new(unsafe { object::c_slice(buffer, needed, Tracked(buf)) });
    out.extend(s);
    match out.finish_nul(U::NUL) {
        Ok(len) => {
            ptr_mut_write(sizeptr, Tracked(&mut len_perm), len);
            0
        },
        Err(_) => codes::ERROR_INTERNAL,
    }
}

/// Writes `len` through an optional out-pointer (`if !p.is_null() { *p = len }`).
fn write_len_opt(p: *mut Pcre2Size, len: usize, Tracked(out): Tracked<COut<Pcre2Size>>)
    requires
        out.ptr() == p,
{
    if !p.is_null() {
        let tracked mut perm = out.into_perm();
        ptr_mut_write(p, Tracked(&mut perm), len);
    }
}

/// The body of `pcre2_substring_length_bynumber`, over its tokens.
///
/// # Safety
///
/// As [`view_in`].
unsafe fn length_bynumber_in<U: Unit>(
    match_data: *const MatchData<U>,
    number: u32,
    sizeptr: *mut Pcre2Size,
    Tracked(obj): Tracked<&CObj<MatchData<U>>>,
    Tracked(out): Tracked<COut<Pcre2Size>>,
) -> (r: c_int)
    where MatchData<U>: Object,
    requires
        obj.ptr() == match_data as *mut MatchData<U>,
        out.ptr() == sizeptr,
    ensures
        match_data@.addr == 0 ==> r == codes::ERROR_NULL,
{
    // SAFETY: the caller contract above.
    let v = match unsafe { view_in(match_data, Tracked(obj)) } {
        Ok(v) => v,
        Err(rc) => return rc,
    };
    let s = match v.by_number(number) {
        Ok(s) => s,
        Err(rc) => return rc,
    };
    write_len_opt(sizeptr, s.len(), Tracked(out));
    0
}

/// The body of `pcre2_substring_length_byname`, over its tokens.
///
/// # Safety
///
/// As [`view_in`] and [`name_arg_in`].
unsafe fn length_byname_in<U: Unit>(
    match_data: *const MatchData<U>,
    name: *const U,
    sizeptr: *mut Pcre2Size,
    Tracked(obj): Tracked<&CObj<MatchData<U>>>,
    Tracked(tok): Tracked<&CName<U>>,
    Tracked(out): Tracked<COut<Pcre2Size>>,
) -> (r: c_int)
    where MatchData<U>: Object,
    requires
        obj.ptr() == match_data as *mut MatchData<U>,
        tok.ptr() == name,
        out.ptr() == sizeptr,
    ensures
        match_data@.addr == 0 ==> r == codes::ERROR_NULL,
{
    // SAFETY: the caller contract above.
    let v = match unsafe { view_in(match_data, Tracked(obj)) } {
        Ok(v) => v,
        Err(rc) => return rc,
    };
    // SAFETY: the caller contract above.
    let s = match unsafe { v.by_name_arg_in(name, Tracked(tok)) } {
        Ok(s) => s,
        Err(rc) => return rc,
    };
    write_len_opt(sizeptr, s.len(), Tracked(out));
    0
}

/// The body of `pcre2_substring_copy_bynumber`, over its tokens.
///
/// # Safety
///
/// As [`view_in`] and [`copy_out_in`].
unsafe fn copy_bynumber_in<U: Unit>(
    match_data: *const MatchData<U>,
    number: u32,
    buffer: *mut U,
    bufflen: *mut Pcre2Size,
    Tracked(obj): Tracked<&CObj<MatchData<U>>>,
    Tracked(sized): Tracked<CSized<U>>,
) -> (r: c_int)
    where MatchData<U>: Object,
    requires
        obj.ptr() == match_data as *mut MatchData<U>,
        sized.buf() == buffer,
        sized.lenp() == bufflen,
    ensures
        match_data@.addr == 0 ==> r == codes::ERROR_NULL,
        match_data@.addr != 0 && obj.is_live() && bufflen@.addr == 0 ==> r == codes::ERROR_NULL,
{
    // SAFETY: the caller contract above.
    let v = match unsafe { view_in(match_data, Tracked(obj)) } {
        Ok(v) => v,
        Err(rc) => return rc,
    };
    if bufflen.is_null() {
        return codes::ERROR_NULL;
    }
    match v.by_number(number) {
        // SAFETY: the caller contract above; `bufflen` is not NULL.
        Ok(s) => unsafe { copy_out_in(s, buffer, bufflen, Tracked(sized)) },
        Err(rc) => rc,
    }
}

/// The body of `pcre2_substring_copy_byname`, over its tokens.
///
/// # Safety
///
/// As [`view_in`], [`name_arg_in`] and [`copy_out_in`].
unsafe fn copy_byname_in<U: Unit>(
    match_data: *const MatchData<U>,
    name: *const U,
    buffer: *mut U,
    bufflen: *mut Pcre2Size,
    Tracked(obj): Tracked<&CObj<MatchData<U>>>,
    Tracked(tok): Tracked<&CName<U>>,
    Tracked(sized): Tracked<CSized<U>>,
) -> (r: c_int)
    where MatchData<U>: Object,
    requires
        obj.ptr() == match_data as *mut MatchData<U>,
        tok.ptr() == name,
        sized.buf() == buffer,
        sized.lenp() == bufflen,
    ensures
        match_data@.addr == 0 ==> r == codes::ERROR_NULL,
        match_data@.addr != 0 && obj.is_live() && bufflen@.addr == 0 ==> r == codes::ERROR_NULL,
{
    // SAFETY: the caller contract above.
    let v = match unsafe { view_in(match_data, Tracked(obj)) } {
        Ok(v) => v,
        Err(rc) => return rc,
    };
    if bufflen.is_null() {
        return codes::ERROR_NULL;
    }
    // SAFETY: the caller contract above.
    match unsafe { v.by_name_arg_in(name, Tracked(tok)) } {
        // SAFETY: the caller contract above; `bufflen` is not NULL.
        Ok(s) => unsafe { copy_out_in(s, buffer, bufflen, Tracked(sized)) },
        Err(rc) => rc,
    }
}

/// The body of `pcre2_substring_length_bynumber`.
///
/// # Safety
///
/// As the exports below.
unsafe fn length_bynumber<U: Unit>(match_data: *mut MatchData<U>, number: u32, sizeptr: *mut Pcre2Size) -> c_int
    where MatchData<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        let obj = unsafe { object::c_object(p) };
        // SAFETY: the caller contract is c_out's.
        let out = unsafe { object::c_out(sizeptr) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { length_bynumber_in(p, number, sizeptr, obj, out) }
    })
}

/// The body of `pcre2_substring_length_byname`.
///
/// # Safety
///
/// As the exports below.
unsafe fn length_byname<U: Unit>(match_data: *mut MatchData<U>, name: *const U, sizeptr: *mut Pcre2Size) -> c_int
    where MatchData<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        let obj = unsafe { object::c_object(p) };
        // SAFETY: the caller contract is c_name's.
        let tok = unsafe { object::c_name(name) };
        // SAFETY: the caller contract is c_out's.
        let out = unsafe { object::c_out(sizeptr) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { length_byname_in(p, name, sizeptr, obj, tok, out) }
    })
}

/// The body of `pcre2_substring_copy_bynumber`.
///
/// # Safety
///
/// As the exports below.
unsafe fn copy_bynumber<U: Unit>(
    match_data: *mut MatchData<U>,
    number: u32,
    buffer: *mut U,
    bufflen: *mut Pcre2Size,
) -> c_int
    where MatchData<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        let obj = unsafe { object::c_object(p) };
        // SAFETY: the caller contract is c_sized's.
        let sized = unsafe { object::c_sized(buffer, bufflen) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { copy_bynumber_in(p, number, buffer, bufflen, obj, sized) }
    })
}

/// The body of `pcre2_substring_copy_byname`.
///
/// # Safety
///
/// As the exports below.
unsafe fn copy_byname<U: Unit>(
    match_data: *mut MatchData<U>,
    name: *const U,
    buffer: *mut U,
    bufflen: *mut Pcre2Size,
) -> c_int
    where MatchData<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        let obj = unsafe { object::c_object(p) };
        // SAFETY: the caller contract is c_name's.
        let tok = unsafe { object::c_name(name) };
        // SAFETY: the caller contract is c_sized's.
        let sized = unsafe { object::c_sized(buffer, bufflen) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { copy_byname_in(p, name, buffer, bufflen, obj, tok, sized) }
    })
}

/// The bytes of units `s`, in native byte order
/// (`slice::from_raw_parts(s.as_ptr().cast::<u8>(), size_of_val(s))`).
///
/// Trusted (verus/theorems/CE4.md, S-ce7): a code unit is a plain
/// integer with no padding, so its bytes are initialised, and the span is
/// the slice's own.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub(crate) fn unit_bytes<U: Unit>(s: &[U]) -> (r: &[u8])
    ensures
        r@.len() == s@.len() * size_of::<U>(),
{
    // SAFETY: as above; u8 needs no alignment.
    unsafe { core::slice::from_raw_parts(s.as_ptr().cast::<u8>(), size_of_val(s)) }
}

/// Puts `s` and a zero unit in a new block from the match data's
/// allocator and stores its address through `stringptr` and, unless
/// `sizeptr` is NULL, its length. The payload is written only through
/// the writer over exactly its bytes, which the substring and its zero
/// unit fill.
fn get_out_in<U: Unit>(
    view: &MatchView<'_, U>,
    s: &[U],
    stringptr: *mut *mut U,
    sizeptr: *mut Pcre2Size,
    Tracked(sp): Tracked<COut<*mut U>>,
    Tracked(lp): Tracked<COut<Pcre2Size>>,
) -> (r: c_int)
    requires
        sp.ptr() == stringptr,
        stringptr@.addr != 0,
        lp.ptr() == sizeptr,
    ensures
        r == 0 || r == codes::ERROR_NOMEMORY,
{
    let Some(units) = s.len().checked_add(1) else {
        return codes::ERROR_NOMEMORY;
    };
    let Some(size) = width::byte_len::<U>(units) else {
        return codes::ERROR_NOMEMORY;
    };
    let Some((block, Tracked(raw), Tracked(_fresh))) = alloc_block(view.memctl, string_magic::<U>(), size) else {
        return codes::ERROR_NOMEMORY;
    };
    // SAFETY: the token is for the payload's `size` bytes, from
    // `alloc_block`, and the writer lives no longer than this call.
    let mut out = unsafe { OutBuf::from_c(block, size, Tracked(axiom_raw_cbuf(raw, block, size))) };
    out.extend(unit_bytes(s));
    out.extend(unit_bytes(core::slice::from_ref(&U::NUL)));
    // The block and its tokens go to C with `block`;
    // pcre2_substring_free gives them back.
    write_out(stringptr, block.cast::<U>(), Tracked(sp));
    write_len_opt(sizeptr, s.len(), Tracked(lp));
    0
}

/// The body of `pcre2_substring_get_bynumber`, over its tokens: NULL
/// `bufferptr` is `PCRE2_ERROR_NULL`.
///
/// # Safety
///
/// As [`view_in`].
unsafe fn get_bynumber_in<U: Unit>(
    match_data: *const MatchData<U>,
    number: u32,
    bufferptr: *mut *mut U,
    bufflen: *mut Pcre2Size,
    Tracked(obj): Tracked<&CObj<MatchData<U>>>,
    Tracked(sp): Tracked<COut<*mut U>>,
    Tracked(lp): Tracked<COut<Pcre2Size>>,
) -> (r: c_int)
    where MatchData<U>: Object,
    requires
        obj.ptr() == match_data as *mut MatchData<U>,
        sp.ptr() == bufferptr,
        lp.ptr() == bufflen,
    ensures
        match_data@.addr == 0 ==> r == codes::ERROR_NULL,
        match_data@.addr != 0 && obj.is_live() && bufferptr@.addr == 0 ==> r == codes::ERROR_NULL,
{
    // SAFETY: the caller contract above.
    let v = match unsafe { view_in(match_data, Tracked(obj)) } {
        Ok(v) => v,
        Err(rc) => return rc,
    };
    if bufferptr.is_null() {
        return codes::ERROR_NULL;
    }
    match v.by_number(number) {
        Ok(s) => get_out_in(&v, s, bufferptr, bufflen, Tracked(sp), Tracked(lp)),
        Err(rc) => rc,
    }
}

/// The body of `pcre2_substring_get_byname`, over its tokens: NULL
/// `bufferptr` is `PCRE2_ERROR_NULL`.
///
/// # Safety
///
/// As [`view_in`] and [`name_arg_in`].
#[allow(clippy::too_many_arguments)]
unsafe fn get_byname_in<U: Unit>(
    match_data: *const MatchData<U>,
    name: *const U,
    bufferptr: *mut *mut U,
    bufflen: *mut Pcre2Size,
    Tracked(obj): Tracked<&CObj<MatchData<U>>>,
    Tracked(tok): Tracked<&CName<U>>,
    Tracked(sp): Tracked<COut<*mut U>>,
    Tracked(lp): Tracked<COut<Pcre2Size>>,
) -> (r: c_int)
    where MatchData<U>: Object,
    requires
        obj.ptr() == match_data as *mut MatchData<U>,
        tok.ptr() == name,
        sp.ptr() == bufferptr,
        lp.ptr() == bufflen,
    ensures
        match_data@.addr == 0 ==> r == codes::ERROR_NULL,
        match_data@.addr != 0 && obj.is_live() && bufferptr@.addr == 0 ==> r == codes::ERROR_NULL,
{
    // SAFETY: the caller contract above.
    let v = match unsafe { view_in(match_data, Tracked(obj)) } {
        Ok(v) => v,
        Err(rc) => return rc,
    };
    if bufferptr.is_null() {
        return codes::ERROR_NULL;
    }
    // SAFETY: the caller contract above.
    match unsafe { v.by_name_arg_in(name, Tracked(tok)) } {
        Ok(s) => get_out_in(&v, s, bufferptr, bufflen, Tracked(sp), Tracked(lp)),
        Err(rc) => rc,
    }
}

/// The body of `pcre2_substring_get_bynumber`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_bynumber<U: Unit>(
    match_data: *mut MatchData<U>,
    number: u32,
    bufferptr: *mut *mut U,
    bufflen: *mut Pcre2Size,
) -> c_int
    where MatchData<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        let obj = unsafe { object::c_object(p) };
        // SAFETY: the caller contract is c_out's, for bufferptr.
        let sp = unsafe { object::c_out(bufferptr) };
        // SAFETY: as above, for bufflen.
        let lp = unsafe { object::c_out(bufflen) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { get_bynumber_in(p, number, bufferptr, bufflen, obj, sp, lp) }
    })
}

/// The body of `pcre2_substring_get_byname`.
///
/// # Safety
///
/// As the exports below.
unsafe fn get_byname<U: Unit>(
    match_data: *mut MatchData<U>,
    name: *const U,
    bufferptr: *mut *mut U,
    bufflen: *mut Pcre2Size,
) -> c_int
    where MatchData<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        let obj = unsafe { object::c_object(p) };
        // SAFETY: the caller contract is c_name's.
        let tok = unsafe { object::c_name(name) };
        // SAFETY: the caller contract is c_out's, for bufferptr.
        let sp = unsafe { object::c_out(bufferptr) };
        // SAFETY: as above, for bufflen.
        let lp = unsafe { object::c_out(bufflen) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { get_byname_in(p, name, bufferptr, bufflen, obj, tok, sp, lp) }
    })
}

/// The body of `pcre2_substring_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn substring_free<U: Unit>(buffer: *mut U) {
    guard((), || {
        let p = buffer.cast::<u8>();
        // SAFETY: the caller contract is c_dealloc's (S-ce8): NULL or a
        // block from pcre2_substring_get_*, not used again.
        let tok = unsafe { object::c_dealloc(p as *mut c_void) };
        // SAFETY: `tok` is `p`'s c_dealloc token, minted just above.
        unsafe { free_block::<U>(p, string_magic::<U>(), tok) };
    })
}

/// Where the list block's lengths start: after `count + 1` pointers.
fn list_lengths_at(count: usize) -> (r: Option<usize>)
    ensures
        r matches Some(at) ==> at == (count + 1) * size_of::<*mut u8>(),
        r is Some <==> (count + 1) * size_of::<*mut u8>() <= usize::MAX,
{
    broadcast use vstd::layout::layout_of_references_and_pointers_for_sized_types;

    let Some(n) = count.checked_add(1) else {
        proof {
            let w = size_of::<*mut u8>() as int;
            assert((count + 1) * w >= count + 1) by (nonlinear_arith)
                requires
                    w >= 1,
            ;
        }
        return None;
    };
    n.checked_mul(size_of::<*mut u8>())
}

/// [`list_strings_at`]'s value: `count + 1` pointers and, if `lengths`,
/// `count` lengths.
spec fn strings_at(count: int, lengths: bool) -> int {
    (count + 1) * size_of::<*mut u8>() + if lengths { count * size_of::<Pcre2Size>() } else { 0 }
}

/// Where the list block's strings start: after the pointers and, if
/// `lengths`, `count` lengths.
fn list_strings_at(count: usize, lengths: bool) -> (r: Option<usize>)
    ensures
        r matches Some(at) ==> at == strings_at(count as int, lengths),
        r is Some <==> strings_at(count as int, lengths) <= usize::MAX,
{
    proof {
        broadcast use vstd::layout::layout_of_references_and_pointers_for_sized_types;
        assert(0 <= count * size_of::<Pcre2Size>()) by (nonlinear_arith);
    }
    let at = list_lengths_at(count)?;
    if lengths {
        at.checked_add(count.checked_mul(size_of::<Pcre2Size>())?)
    } else {
        Some(at)
    }
}

/// Bytes a substring and its zero unit take in the list block.
spec fn string_size<U>(s: &[U]) -> int {
    (s@.len() + 1) * size_of::<U>()
}

/// Bytes the list's strings take.
spec fn strings_len<U>(subs: Seq<&[U]>) -> int
    decreases subs.len(),
{
    if subs.len() == 0 {
        0
    } else {
        strings_len(subs.drop_last()) + string_size(subs.last())
    }
}

/// Every string's size is within a slice's limit.
spec fn strings_ok<U>(subs: Seq<&[U]>) -> bool {
    forall|i: int| 0 <= i < subs.len() ==> string_size(#[trigger] subs[i]) <= isize::MAX
}

/// The first `k + 1` strings take the first `k`'s bytes and string `k`'s.
proof fn lemma_strings_len_step<U>(subs: Seq<&[U]>, k: int)
    requires
        0 <= k < subs.len(),
    ensures
        strings_len(subs.take(k + 1)) == strings_len(subs.take(k)) + string_size(subs[k]),
{
    assert(subs.take(k + 1).drop_last() =~= subs.take(k));
}

/// [`strings_len`] grows with the prefix.
proof fn lemma_strings_len_prefix<U: Unit>(subs: Seq<&[U]>, k: int)
    requires
        0 <= k <= subs.len(),
    ensures
        0 <= strings_len(subs.take(k)) <= strings_len(subs),
    decreases subs.len() - k,
{
    if k == subs.len() {
        assert(subs.take(k) =~= subs);
        lemma_strings_len_nonneg(subs);
    } else {
        lemma_strings_len_prefix(subs, k + 1);
        lemma_strings_len_step(subs, k);
        lemma_strings_len_nonneg(subs.take(k));
        U::lemma_size();
        assert(0 <= string_size(subs[k])) by (nonlinear_arith)
            requires
                size_of::<U>() > 0,
        ;
    }
}

/// [`strings_len`] is never negative.
proof fn lemma_strings_len_nonneg<U: Unit>(subs: Seq<&[U]>)
    ensures
        strings_len(subs) >= 0,
    decreases subs.len(),
{
    if subs.len() > 0 {
        lemma_strings_len_nonneg(subs.drop_last());
        U::lemma_size();
        let s = subs.last();
        assert(0 <= string_size(s)) by (nonlinear_arith)
            requires
                size_of::<U>() > 0,
        ;
    }
}

/// Writes the list block's payload for a block at `base`, upstream's
/// layout (`pcre2_substring_list_get`): `count + 1` pointers (the last
/// NULL), then `count` lengths (in units) if `lengths`, then each
/// substring and a zero unit, in native-order units. `false` if an offset
/// overflows, which it cannot once [`list_size`] succeeded.
fn list_payload<U: Unit>(out: &mut OutBuf<'_, u8>, base: *mut u8, subs: &[&[U]], lengths: bool) -> (r: bool)
    requires
        strings_at(subs@.len() as int, lengths) + strings_len(subs@) <= usize::MAX,
        strings_ok(subs@),
    ensures
        r,
        final(out).contents().len() == old(out).contents().len(),
        final(out).final_contents() == old(out).final_contents(),
{
    proof {
        lemma_strings_len_nonneg(subs@);
        U::lemma_size();
    }
    let Some(mut at) = list_strings_at(subs.len(), lengths) else {
        return false;
    };
    let ghost at0 = at as int;
    let mut k = 0;
    while k < subs.len()
        invariant
            k <= subs@.len(),
            at0 == strings_at(subs@.len() as int, lengths),
            at0 + strings_len(subs@) <= usize::MAX,
            at == at0 + strings_len(subs@.take(k as int)),
            strings_ok(subs@),
            out.contents().len() == old(out).contents().len(),
            out.final_contents() == old(out).final_contents(),
        decreases subs@.len() - k,
    {
        // A pointer store, so C (and Miri) can read through it (#632).
        out.extend_ptr(base.wrapping_add(at));
        proof {
            lemma_strings_len_step(subs@, k as int);
            lemma_strings_len_prefix(subs@, k + 1);
        }
        let Some(n) = list_string_size(subs[k]) else {
            return false;
        };
        let Some(next) = at.checked_add(n) else {
            return false;
        };
        at = next;
        k += 1;
    }
    out.extend_addr(0);
    if lengths {
        let mut k = 0;
        while k < subs.len()
            invariant
                k <= subs@.len(),
                out.contents().len() == old(out).contents().len(),
                out.final_contents() == old(out).final_contents(),
            decreases subs@.len() - k,
        {
            out.extend_addr(subs[k].len());
            k += 1;
        }
    }
    let mut k = 0;
    while k < subs.len()
        invariant
            k <= subs@.len(),
            out.contents().len() == old(out).contents().len(),
            out.final_contents() == old(out).final_contents(),
        decreases subs@.len() - k,
    {
        out.extend(unit_bytes(subs[k]));
        out.extend(unit_bytes(core::slice::from_ref(&U::NUL)));
        k += 1;
    }
    true
}

/// The body of `pcre2_substring_list_get`, over its tokens: NULL
/// `listptr` is `PCRE2_ERROR_NULL`, a failed match gives its own code,
/// and the block, from the match data's allocator, holds the list and
/// nothing past it.
///
/// # Safety
///
/// As [`view_in`].
// Verus does not support let chains, the form clippy asks for.
#[allow(clippy::collapsible_if)]
unsafe fn list_get_in<U: Unit>(
    match_data: *const MatchData<U>,
    listptr: *mut *mut *mut U,
    lengthsptr: *mut *mut Pcre2Size,
    Tracked(obj): Tracked<&CObj<MatchData<U>>>,
    Tracked(lp): Tracked<COut<*mut *mut U>>,
    Tracked(np): Tracked<COut<*mut Pcre2Size>>,
) -> (r: c_int)
    where MatchData<U>: Object,
    requires
        obj.ptr() == match_data as *mut MatchData<U>,
        lp.ptr() == listptr,
        np.ptr() == lengthsptr,
    ensures
        match_data@.addr == 0 ==> r == codes::ERROR_NULL,
        match_data@.addr != 0 && obj.is_live() && listptr@.addr == 0 ==> r == codes::ERROR_NULL,
{
    // SAFETY: the caller contract above.
    let v = match unsafe { view_in(match_data, Tracked(obj)) } {
        Ok(v) => v,
        Err(rc) => return rc,
    };
    if listptr.is_null() {
        return codes::ERROR_NULL;
    }
    let Ok(count) = usize::try_from(v.rc) else {
        return v.rc;
    };
    let chunks: &[[Pcre2Size; 2]] = v.ovector.as_chunks::<2>().0;
    let pairs = chunks.len();
    let count = if count == 0 { pairs } else if count < pairs { count } else { pairs };
    let mut subs: Vec<&[U]> = Vec::new();
    if object::vec_try_reserve(&mut subs, count).is_err() {
        return codes::ERROR_NOMEMORY;
    }
    let mut i = 0;
    while i < count
        invariant
            i <= count,
            count <= chunks@.len(),
            match_data@.addr != 0,
            obj.is_live(),
            listptr@.addr != 0,
            subs@.len() == i,
            spec_capacity(&subs) >= count,
        decreases count - i,
    {
        // (Always `Some`: `i < count <= chunks.len()`.)
        let Some(pair) = chunks.get(i) else {
            break;
        };
        let (left, right) = (pair[0], pair[1]);
        // Unset pairs, and starts beyond the end, are empty.
        let s = if right > left {
            match v.slice(left, right) {
                Some(s) => s,
                None => return codes::ERROR_INVALIDOFFSET,
            }
        } else {
            &[]
        };
        // Within the room reserved above, so it does not reallocate
        // (verus/theorems/HL2.md).
        object::vec_push(&mut subs, s);
        i += 1;
    }
    let lengths = !lengthsptr.is_null();
    let Some(size) = list_size(subs.as_slice(), lengths) else {
        return codes::ERROR_NOMEMORY;
    };
    let Some((block, Tracked(raw), Tracked(_fresh))) = alloc_block(v.memctl, list_magic::<U>(), size) else {
        return codes::ERROR_NOMEMORY;
    };
    // SAFETY: the token is for the payload's `size` bytes, from
    // `alloc_block`, and the writer lives no longer than this call.
    let mut out = unsafe { OutBuf::from_c(block, size, Tracked(axiom_raw_cbuf(raw, block, size))) };
    // The payload fills the block exactly (list_size), and list_payload
    // cannot fail once list_size succeeded.
    if !list_payload(&mut out, block, subs.as_slice(), lengths) {
        return codes::ERROR_INTERNAL;
    }
    // The block and its tokens go to C with `block`;
    // pcre2_substring_list_free gives them back.
    write_out(listptr, block.cast::<*mut U>(), Tracked(lp));
    if lengths {
        if let Some(at) = list_lengths_at(subs.len()) {
            // The lengths start `at` bytes into the block (list_payload).
            write_out(lengthsptr, block.wrapping_add(at).cast::<Pcre2Size>(), Tracked(np));
        }
    }
    0
}

/// The body of `pcre2_substring_list_get`.
///
/// # Safety
///
/// As the exports below.
unsafe fn list_get<U: Unit>(
    match_data: *mut MatchData<U>,
    listptr: *mut *mut *mut U,
    lengthsptr: *mut *mut Pcre2Size,
) -> c_int
    where MatchData<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        let obj = unsafe { object::c_object(p) };
        // SAFETY: the caller contract is c_out's, for listptr.
        let lp = unsafe { object::c_out(listptr) };
        // SAFETY: as above, for lengthsptr.
        let np = unsafe { object::c_out(lengthsptr) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { list_get_in(p, listptr, lengthsptr, obj, lp, np) }
    })
}

/// The body of `pcre2_substring_list_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn list_free<U: Unit>(list: *mut *mut U) {
    guard((), || {
        let p = list.cast::<u8>();
        // SAFETY: the caller contract is c_dealloc's (S-ce8): NULL or a
        // block from pcre2_substring_list_get, not used again.
        let tok = unsafe { object::c_dealloc(p as *mut c_void) };
        // SAFETY: as for pcre2_substring_free.
        unsafe { free_block::<U>(p, list_magic::<U>(), tok) };
    })
}

/// The address of entry `s`'s first unit (`s.as_ptr()`), for C.
///
/// Trusted (verus/theorems/CE3.md, S-ce11): `<[T]>::as_ptr`, an address
/// only.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn entry_ptr<U>(s: &[U]) -> *const U {
    s.as_ptr()
}

/// Writes `v` through a non-NULL out-pointer's token
/// (`p.write(v)`).
fn write_out<T>(p: *mut T, v: T, Tracked(out): Tracked<COut<T>>)
    requires
        out.ptr() == p,
        p@.addr != 0,
{
    let tracked mut perm = out.into_perm();
    ptr_mut_write(p, Tracked(&mut perm), v);
}

/// The body of `pcre2_substring_nametable_scan`, over its tokens.
///
/// # Safety
///
/// `name`'s token is [`object::c_name`]'s; the entries handed out point
/// into the code block, which C keeps while it uses them.
#[allow(clippy::too_many_arguments)]
unsafe fn nametable_scan_in<U: Unit>(
    code: *const Code<U>,
    name: *const U,
    first: *mut *const U,
    last: *mut *const U,
    Tracked(c): Tracked<&CCode<U>>,
    Tracked(tok): Tracked<&CName<U>>,
    Tracked(fo): Tracked<COut<*const U>>,
    Tracked(lo): Tracked<COut<*const U>>,
) -> (r: c_int)
    requires
        c.ptr() == code,
        tok.ptr() == name,
        fo.ptr() == first,
        lo.ptr() == last,
    ensures
        code@.addr == 0 ==> r == codes::ERROR_NULL,
        code@.addr != 0 && !c.is_live() ==> r == codes::ERROR_BADMAGIC,
{
    let code = match crate::code::resolve_in(code, Tracked(c)) {
        Ok(c) => c,
        Err(rc) => return rc,
    };
    // SAFETY: the caller contract above.
    let name = match unsafe { name_arg_in(name, Tracked(tok)) } {
        Ok(n) => n,
        Err(rc) => return rc,
    };
    // The entries handed out point into the code block's own copy of
    // the table, which lives as long as the block (design 5.3).
    let names = NameTable::with_table(&**code.regex(), code.name_table());
    let (f, l) = match names.scan(name) {
        Ok(range) => range,
        Err(rc) => return rc,
    };
    if first.is_null() {
        if f != l {
            return codes::ERROR_NOUNIQUESUBSTRING;
        }
        return match names.group(f) {
            Some(g) => g as c_int,
            None => codes::ERROR_INTERNAL,
        };
    }
    let fe = match names.entry(f) {
        Some(e) => e,
        None => return codes::ERROR_INTERNAL,
    };
    let le = match names.entry(l) {
        Some(e) => e,
        None => return codes::ERROR_INTERNAL,
    };
    write_out(first, entry_ptr(fe), Tracked(fo));
    if !last.is_null() {
        write_out(last, entry_ptr(le), Tracked(lo));
    }
    int(names.entry)
}

/// The body of `pcre2_substring_nametable_scan`.
///
/// # Safety
///
/// As the exports below.
unsafe fn nametable_scan<U: Unit>(
    code: *const Code<U>,
    name: *const U,
    first: *mut *const U,
    last: *mut *const U,
) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        // SAFETY: the caller contract is c_code's.
        let c = unsafe { crate::code::c_code(code) };
        // SAFETY: the caller contract is c_name's.
        let tok = unsafe { object::c_name(name) };
        // SAFETY: the caller contract is c_out's.
        let fo = unsafe { object::c_out(first) };
        // SAFETY: the caller contract is c_out's.
        let lo = unsafe { object::c_out(last) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { nametable_scan_in(code, name, first, last, c, tok, fo, lo) }
    })
}

/// The body of `pcre2_substring_number_from_name`.
///
/// # Safety
///
/// As the exports below.
unsafe fn number_from_name<U: Unit>(code: *const Code<U>, name: *const U) -> c_int {
    // SAFETY: caller contract; NULL `first` and `last`.
    unsafe { nametable_scan(code, name, ptr::null_mut(), ptr::null_mut()) }
}

/// Bytes substring `s` and its zero unit take in the list block.
fn list_string_size<U: Unit>(s: &[U]) -> (r: Option<usize>)
    ensures
        r matches Some(n) ==> n == string_size(s),
        r is Some <==> string_size(s) <= isize::MAX,
{
    proof {
        U::lemma_size();
        vstd::slice::axiom_spec_len(s);
        assert((usize::MAX + 1) * size_of::<U>() > isize::MAX) by (nonlinear_arith)
            requires
                size_of::<U>() >= 1,
        ;
    }
    width::byte_len::<U>(s.len().checked_add(1)?)
}

/// The size of the list block's payload, as [`list_payload`] lays it out.
fn list_size<U: Unit>(subs: &[&[U]], lengths: bool) -> (r: Option<usize>)
    ensures
        r matches Some(n) ==> n == strings_at(subs@.len() as int, lengths) + strings_len(subs@) && strings_ok(subs@),
{
    let mut size = list_strings_at(subs.len(), lengths)?;
    let mut k = 0;
    while k < subs.len()
        invariant
            k <= subs@.len(),
            size == strings_at(subs@.len() as int, lengths) + strings_len(subs@.take(k as int)),
            forall|i: int| 0 <= i < k ==> string_size(#[trigger] subs@[i]) <= isize::MAX,
        decreases subs@.len() - k,
    {
        proof {
            lemma_strings_len_step(subs@, k as int);
        }
        size = size.checked_add(list_string_size(subs[k])?)?;
        k += 1;
    }
    proof {
        assert(subs@.take(subs@.len() as int) =~= subs@);
    }
    Some(size)
}

} // verus!

width::exports! {
    /// `int pcre2_substring_length_bynumber(pcre2_match_data *match_data,
    ///   uint32_t number, PCRE2_SIZE *sizeptr)`
    ///
    /// The length is in code units.
    ///
    /// # Safety
    ///
    /// `match_data` is NULL or a live match data block from this library
    /// whose subject is still valid (unless `PCRE2_COPY_MATCHED_SUBJECT` was
    /// used); `sizeptr` is NULL or writable.
    fn length_bynumber [
        pcre2_substring_length_bynumber_8,
        pcre2_substring_length_bynumber_16,
        pcre2_substring_length_bynumber_32
    ] (match_data: *mut MatchData<U>, number: u32, sizeptr: *mut Pcre2Size) -> c_int;

    /// `int pcre2_substring_length_byname(pcre2_match_data *match_data,
    ///   PCRE2_SPTR name, PCRE2_SIZE *sizeptr)`
    ///
    /// # Safety
    ///
    /// As `pcre2_substring_length_bynumber`; `name` is NULL or a string
    /// ending in a zero unit.
    fn length_byname [
        pcre2_substring_length_byname_8,
        pcre2_substring_length_byname_16,
        pcre2_substring_length_byname_32
    ] (match_data: *mut MatchData<U>, name: *const U, sizeptr: *mut Pcre2Size) -> c_int;

    /// `int pcre2_substring_copy_bynumber(pcre2_match_data *match_data,
    ///   uint32_t number, PCRE2_UCHAR *buffer, PCRE2_SIZE *bufflen)`
    ///
    /// Copies the substring and a zero unit into `buffer`, whose size is
    /// `*bufflen` code units, and sets `*bufflen` to the substring's
    /// length. If the substring and its zero unit do not fit, returns
    /// `PCRE2_ERROR_NOMEMORY` and writes nothing.
    ///
    /// # Safety
    ///
    /// As `pcre2_substring_length_bynumber`; `bufflen` is NULL or
    /// read-writable, and `buffer` points to `*bufflen` writable, aligned
    /// code units.
    fn copy_bynumber [
        pcre2_substring_copy_bynumber_8,
        pcre2_substring_copy_bynumber_16,
        pcre2_substring_copy_bynumber_32
    ] (
        match_data: *mut MatchData<U>,
        number: u32,
        buffer: *mut U,
        bufflen: *mut Pcre2Size,
    ) -> c_int;

    /// `int pcre2_substring_copy_byname(pcre2_match_data *match_data,
    ///   PCRE2_SPTR name, PCRE2_UCHAR *buffer, PCRE2_SIZE *bufflen)`
    ///
    /// As `pcre2_substring_copy_bynumber`, for the first set group with
    /// the name.
    ///
    /// # Safety
    ///
    /// As `pcre2_substring_copy_bynumber`; `name` is NULL or a string
    /// ending in a zero unit.
    fn copy_byname [
        pcre2_substring_copy_byname_8,
        pcre2_substring_copy_byname_16,
        pcre2_substring_copy_byname_32
    ] (
        match_data: *mut MatchData<U>,
        name: *const U,
        buffer: *mut U,
        bufflen: *mut Pcre2Size,
    ) -> c_int;

    /// `int pcre2_substring_get_bynumber(pcre2_match_data *match_data,
    ///   uint32_t number, PCRE2_UCHAR **bufferptr, PCRE2_SIZE *bufflen)`
    ///
    /// The substring and a zero unit in a new block from the match data's
    /// allocator, freed with `pcre2_substring_free` of the same width;
    /// `*bufflen` gets its length in code units.
    ///
    /// # Safety
    ///
    /// As `pcre2_substring_length_bynumber`; `bufferptr` is NULL or
    /// writable, `bufflen` NULL or writable.
    fn get_bynumber [
        pcre2_substring_get_bynumber_8,
        pcre2_substring_get_bynumber_16,
        pcre2_substring_get_bynumber_32
    ] (
        match_data: *mut MatchData<U>,
        number: u32,
        bufferptr: *mut *mut U,
        bufflen: *mut Pcre2Size,
    ) -> c_int;

    /// `int pcre2_substring_get_byname(pcre2_match_data *match_data,
    ///   PCRE2_SPTR name, PCRE2_UCHAR **bufferptr, PCRE2_SIZE *bufflen)`
    ///
    /// As `pcre2_substring_get_bynumber`, for the first set group with
    /// the name.
    ///
    /// # Safety
    ///
    /// As `pcre2_substring_get_bynumber`; `name` is NULL or a string
    /// ending in a zero unit.
    fn get_byname [
        pcre2_substring_get_byname_8,
        pcre2_substring_get_byname_16,
        pcre2_substring_get_byname_32
    ] (
        match_data: *mut MatchData<U>,
        name: *const U,
        bufferptr: *mut *mut U,
        bufflen: *mut Pcre2Size,
    ) -> c_int;

    /// `void pcre2_substring_free(PCRE2_UCHAR *buffer)`
    ///
    /// Frees a block from `pcre2_substring_get_*` of the same width with
    /// the allocator it came from. NULL, a list from
    /// `pcre2_substring_list_get` and another width's block are ignored.
    ///
    /// # Safety
    ///
    /// `buffer` is NULL or came from `pcre2_substring_get_*` and is not
    /// used again.
    fn substring_free [
        pcre2_substring_free_8,
        pcre2_substring_free_16,
        pcre2_substring_free_32
    ] (buffer: *mut U);

    /// `int pcre2_substring_list_get(pcre2_match_data *match_data,
    ///   PCRE2_UCHAR ***listptr, PCRE2_SIZE **lengthsptr)`
    ///
    /// One block from the match data's allocator holding a NULL-terminated
    /// list of pointers to every captured substring (unset ones empty),
    /// each ending in a zero unit, and, if `lengthsptr` is not NULL, their
    /// lengths in code units. One entry per pair the match set, or per
    /// ovector pair when the return code was 0. Freed with
    /// `pcre2_substring_list_free` of the same width.
    ///
    /// # Safety
    ///
    /// As `pcre2_substring_length_bynumber`; `listptr` is NULL or
    /// writable, `lengthsptr` NULL or writable.
    fn list_get [
        pcre2_substring_list_get_8,
        pcre2_substring_list_get_16,
        pcre2_substring_list_get_32
    ] (
        match_data: *mut MatchData<U>,
        listptr: *mut *mut *mut U,
        lengthsptr: *mut *mut Pcre2Size,
    ) -> c_int;

    /// `void pcre2_substring_list_free(PCRE2_UCHAR **list)`
    ///
    /// Frees a block from `pcre2_substring_list_get` of the same width
    /// with the allocator it came from. NULL, a string from
    /// `pcre2_substring_get_*` and another width's block are ignored.
    ///
    /// # Safety
    ///
    /// `list` is NULL or came from `pcre2_substring_list_get` and is not
    /// used again.
    fn list_free [
        pcre2_substring_list_free_8,
        pcre2_substring_list_free_16,
        pcre2_substring_list_free_32
    ] (list: *mut *mut U);

    /// `int pcre2_substring_nametable_scan(const pcre2_code *code, PCRE2_SPTR name,
    ///   PCRE2_SPTR *first, PCRE2_SPTR *last)`
    ///
    /// With `first` NULL, the number of the one group called `name`
    /// (`PCRE2_ERROR_NOUNIQUESUBSTRING` if several are); otherwise `*first`
    /// and `*last` get the first and last of its name table entries and
    /// the return value is the entry size in code units.
    /// `PCRE2_ERROR_NOSUBSTRING` if no group has the name.
    ///
    /// # Safety
    ///
    /// `code` is NULL or a live code object from this library; `name` is
    /// NULL or a string ending in a zero unit; `first` and `last` are NULL
    /// or writable.
    fn nametable_scan [
        pcre2_substring_nametable_scan_8,
        pcre2_substring_nametable_scan_16,
        pcre2_substring_nametable_scan_32
    ] (
        code: *const Code<U>,
        name: *const U,
        first: *mut *const U,
        last: *mut *const U,
    ) -> c_int;

    /// `int pcre2_substring_number_from_name(const pcre2_code *code, PCRE2_SPTR name)`
    ///
    /// The number of the group called `name`: `PCRE2_ERROR_NOSUBSTRING` if
    /// there is none, `PCRE2_ERROR_NOUNIQUESUBSTRING` if there are several.
    ///
    /// # Safety
    ///
    /// As `pcre2_substring_nametable_scan`.
    fn number_from_name [
        pcre2_substring_number_from_name_8,
        pcre2_substring_number_from_name_16,
        pcre2_substring_number_from_name_32
    ] (code: *const Code<U>, name: *const U) -> c_int;
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests;

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/substring.rs"]
mod kani_proofs;
