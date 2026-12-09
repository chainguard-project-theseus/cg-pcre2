//! The DFA matcher: upstream's `internal_dfa_match` over a [`Prog`]
//! (design 4.5).
//!
//! It runs all paths through the pattern in step, one subject character at
//! a time. A *state* is an op index, a repeat count and a skip count (a
//! state that waits for that many characters before it becomes active, for
//! items that matched more than one character). The states for the
//! current character and those for the next one live in two vectors of
//! the workspace, laid out as upstream lays them out, so a partial match
//! leaves what `PCRE2_DFA_RESTART` needs: word 0 says which vector is
//! current and word 1 how many states it holds; then two vectors of
//! (op + 1, count, skip) triples. A full vector is
//! `PCRE2_ERROR_DFA_WSSIZE`.
//!
//! Atomic groups, assertions, possessive group repeats, assertion
//! conditions and recursion need a nested match, which upstream runs by
//! calling itself. Here a [`Frame`] suspends with a [`Call`] and the driver
//! (`mod.rs`) pushes a new frame on an explicit stack; when that frame
//! returns, its result goes back to the suspended frame, which resumes the
//! op that asked for it. Each nested match gets upstream's 1000-word
//! workspace and its small ovector, and is charged as upstream charges it:
//! one match call against `match_limit`, one level against `depth_limit`,
//! and its workspace against `heap_limit` the way upstream's recursion
//! workspace grows (a 30 KiB block that costs nothing, then doubling
//! blocks charged in KiB). The blocks are a model of upstream's: they
//! decide `PCRE2_ERROR_HEAPLIMIT` as upstream does, and the nested
//! matches' own vectors stay within them (theorems/HL3.md).

#![cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
// Verus takes no let chains.
#![allow(clippy::collapsible_if)]

use cg_pcre2_syntax::ir::{Ir, NodeKind};

use super::chars::{self, CR, LF, RiKnown, Text};
use super::prog::{
    Assert, BraKind, CalloutPoint, CondKind, Item, Op, Prog, UNBOUNDED, VARIABLE_BACK,
};
use super::{DFA_SHORTEST, DfaCallout, DfaCalloutBlock};
use crate::budget;
use crate::codes;
use crate::options::{NOTBOL, NOTEMPTY, NOTEMPTY_ATSTART, NOTEOL, PARTIAL_HARD, PARTIAL_SOFT};
use crate::tables::Tables;
use crate::vm::CodeUnit;
use std::collections::TryReserveError;
use vstd::prelude::*;

verus! {

/// The caller's callout handler, if any: a trait object, which verified
/// code passes on and [`hook_call`] calls.
#[verifier::reject_recursive_types(U)]
pub(crate) struct Hook<'a, U>(pub(crate) Option<&'a mut dyn DfaCallout<U>>);

/// The caller's callout handler as a [`Hook`].
pub(crate) fn hook<'a, 'b: 'a, U>(callout: Option<&'a mut (dyn DfaCallout<U> + 'b)>) -> (r: Hook<'a, U>)
    ensures
        r.0 is Some <==> callout is Some,
{
    match callout {
        Some(c) => Hook(Some(c)),
        None => Hook(None),
    }
}

/// Whether the caller gave a callout handler.
fn hook_present<U>(hook: &Hook<'_, U>) -> (r: bool)
    ensures
        r == hook.0 is Some,
{
    hook.0.is_some()
}

/// Calls the caller's handler at callout `point`, with the match's
/// start, the current position and the ovector; 0 without a handler.
// Verus does not support `Option::map` with a closure.
#[allow(clippy::manual_map)]
fn hook_call<U>(
    hook: &mut Hook<'_, U>,
    point: &CalloutPoint<U>,
    start_match: usize,
    current_position: usize,
    offsets: &[usize],
) -> (r: i32)
    ensures
        old(hook).0 is None ==> r == 0,
{
    let string = match &point.string {
        Some(s) => Some(&**s),
        None => None,
    };
    match &mut hook.0 {
        Some(handler) => handler.callout(
            &DfaCalloutBlock {
                number: point.number,
                string,
                string_offset: point.string_offset,
                start_match,
                current_position,
                pattern_position: point.pattern_position,
                next_item_length: point.next_item_length,
                offsets,
            },
        ),
        None => 0,
    }
}

const INTERNAL: i32 = codes::ERROR_INTERNAL;

/// Words per state: offset, count, skip.
pub(crate) const INTS_PER_STATE: usize = 3;

/// Upstream's `RWS_RSIZE`: the workspace of a nested match, in words.
pub(crate) const NESTED_WS: usize = 1000;

/// Upstream's `DFA_START_RWS_SIZE` (bytes) in words: the first recursion
/// workspace block, which is on upstream's stack and not charged.
pub(crate) const RWS_BASE_WORDS: usize = 30720 / 4;

/// `PCRE2_SIZE`s per ovector entry, in words (upstream's `OVEC_UNIT`).
// (`usize::BITS / 8` is `size_of::<usize>()`, which a spec cannot read.)
pub(crate) const OVEC_UNIT: usize = (usize::BITS / 8) as usize / 4;

/// Upstream's `RWS_ANCHOR_SIZE`: a block header (a pointer and two
/// `uint32_t`s) in words.
pub(crate) const RWS_ANCHOR: usize = ((usize::BITS / 8) as usize + 8) / 4;

/// The word counts that depend on the pointer width.
proof fn lemma_units()
    ensures
        OVEC_UNIT == 1 || OVEC_UNIT == 2,
        RWS_ANCHOR == 3 || RWS_ANCHOR == 4,
{
    assert(usize::BITS == 32 || usize::BITS == 64);
}

/// Ovector entries of a nested match: one pair, or for a recursion 500.
pub(crate) const OVEC_OTHER: usize = 2;
pub(crate) const OVEC_RECURSE: usize = 1000;

/// The step back a lookbehind's zero-length branch adds to the frame's
/// start (#282). Upstream's branch has no `OP_REVERSE`, but the start of
/// `internal_dfa_match` reads the step back from where it would be: the
/// code units after the branch's first op, which for `(?<=)` (and
/// `(?<!)`) are its `OP_KET`'s link, 1 + `LINK_SIZE`. Other zero-length
/// branches read other bytes of upstream's code; cg-pcre2 takes this value
/// for all of them, so the leftmost inspected character can differ, and
/// so can the `start_match` a callout anywhere in the lookbehind reports,
/// the position the frame stepped back to (design 4.5, ABI-057, #2451).
const ZERO_LENGTH_BACK: u32 = 3;

/// One block of upstream's recursion workspace (`RWS_anchor`), in words:
/// what upstream would allocate. The memory cg-pcre2 uses is each nested
/// match's own [`Bufs`], which HL3 keeps within the blocks' room.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Block {
    size: usize,
    free: usize,
}

/// An active recursion (upstream's `dfa_recursion_info`).
#[derive(Clone, Copy, Debug)]
struct Recursion {
    group: u32,
    ptr: usize,
    last_used: usize,
}

/// Upstream's largest block, `UINT32_MAX/sizeof(int)` words.
pub(crate) const CAP_WORDS: usize = (u32::MAX / 4) as usize;

/// Words per KiB, the unit of `heap_limit`.
pub(crate) const WORDS_PER_K: usize = 1024 / 4;

/// The KiB upstream charges for blocks `1..n`: each block's size rounded
/// down to whole KiB. Block 0 is upstream's stack vector, never charged.
spec fn charged_to(blocks: Seq<Block>, n: int) -> int
    decreases n,
{
    if n <= 1 {
        0
    } else {
        charged_to(blocks, n - 1) + blocks[n - 1].size as int / WORDS_PER_K as int
    }
}

/// The words blocks `0..n` give nested matches: each block less its
/// header.
spec fn room_to(blocks: Seq<Block>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        room_to(blocks, n - 1) + blocks[n - 1].size - RWS_ANCHOR
    }
}

/// The words of blocks `0..n` not given out.
spec fn free_to(blocks: Seq<Block>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        free_to(blocks, n - 1) + blocks[n - 1].free
    }
}

/// A charge never falls as blocks are added.
proof fn lemma_charged_mono(blocks: Seq<Block>, k: int, n: int)
    requires
        k <= n,
    ensures
        charged_to(blocks, k) <= charged_to(blocks, n),
    decreases n - k,
{
    if k < n {
        lemma_charged_mono(blocks, k, n - 1);
    }
}

/// Each block's free words are among the free words.
proof fn lemma_free_le(blocks: Seq<Block>, j: int, n: int)
    requires
        0 <= j < n,
    ensures
        blocks[j].free <= free_to(blocks, n),
    decreases n,
{
    if j < n - 1 {
        lemma_free_le(blocks, j, n - 1);
    }
    lemma_free_nonneg(blocks, n - 1);
}

proof fn lemma_free_nonneg(blocks: Seq<Block>, n: int)
    ensures
        free_to(blocks, n) >= 0,
    decreases n,
{
    if n > 0 {
        lemma_free_nonneg(blocks, n - 1);
    }
}

/// Blocks that agree on `0..n` have the same sums there.
proof fn lemma_to_same(a: Seq<Block>, b: Seq<Block>, n: int)
    requires
        n <= a.len(),
        n <= b.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] a[j] == b[j],
    ensures
        room_to(a, n) == room_to(b, n),
        free_to(a, n) == free_to(b, n),
        charged_to(a, n) == charged_to(b, n),
    decreases n,
{
    if n > 0 {
        lemma_to_same(a, b, n - 1);
    }
}

/// Blocks that differ only in their free words charge the same and give
/// the same room.
proof fn lemma_sizes_to(a: Seq<Block>, b: Seq<Block>, n: int)
    requires
        n <= a.len() == b.len(),
        forall|j: int| 0 <= j < a.len() ==> #[trigger] b[j].size == a[j].size,
    ensures
        charged_to(b, n) == charged_to(a, n),
        room_to(b, n) == room_to(a, n),
    decreases n,
{
    if n > 0 {
        lemma_sizes_to(a, b, n - 1);
        assert(b[n - 1].size == a[n - 1].size);
    }
}

/// Every recursion workspace block holds its header; the first is
/// upstream's stack vector, and every later one a whole number of KiB or
/// upstream's largest block.
spec fn blocks_ok(blocks: Seq<Block>) -> bool {
    &&& forall|k: int| 0 <= k < blocks.len() ==> RWS_ANCHOR <= (#[trigger] blocks[k]).size
    &&& blocks.len() > 0 ==> blocks[0].size == RWS_BASE_WORDS
    &&& forall|k: int|
        1 <= k < blocks.len() ==> (#[trigger] blocks[k]).size % WORDS_PER_K == 0 || blocks[k].size
            == CAP_WORDS
}

/// Blocks `1..n` that are not a whole number of KiB: upstream's largest.
spec fn big_to(blocks: Seq<Block>, n: int) -> int
    decreases n,
{
    if n <= 1 {
        0
    } else {
        big_to(blocks, n - 1) + if blocks[n - 1].size % WORDS_PER_K == 0 {
            0int
        } else {
            1int
        }
    }
}

/// The room of blocks `0..n` is the stack vector's and the charged KiB,
/// plus under 1 KiB for each of upstream's largest blocks.
proof fn lemma_room_charged(s: Seq<Block>, n: int)
    requires
        blocks_ok(s),
        0 <= n <= s.len(),
    ensures
        room_to(s, n) <= RWS_BASE_WORDS + WORDS_PER_K * charged_to(s, n) + 255 * big_to(s, n),
    decreases n,
{
    if n > 1 {
        lemma_room_charged(s, n - 1);
        let sz = s[n - 1].size as int;
        let c = charged_to(s, n - 1);
        assert(charged_to(s, n) == c + sz / 256);
        assert(room_to(s, n) == room_to(s, n - 1) + sz - RWS_ANCHOR);
        let g = big_to(s, n - 1);
        assert(big_to(s, n) == g + if s[n - 1].size % WORDS_PER_K == 0 {
            0int
        } else {
            1int
        });
        assert(sz == 256 * (sz / 256) + sz % 256) by (nonlinear_arith);
        assert(256 * (c + sz / 256) == 256 * c + 256 * (sz / 256)) by (nonlinear_arith);
        assert(0 <= sz % 256 < 256);
        if s[n - 1].size % WORDS_PER_K == 0 {
            assert(sz % 256 == 0);
        }
    } else if n == 1 {
        assert(room_to(s, 0) == 0);
        assert(room_to(s, 1) == s[0].size - RWS_ANCHOR);
        assert(s[0].size == RWS_BASE_WORDS);
        assert(charged_to(s, 1) == 0);
        assert(big_to(s, 1) == 0);
    } else {
        assert(room_to(s, 0) == 0);
        assert(charged_to(s, 0) == 0);
        assert(big_to(s, 0) == 0);
    }
}

/// Below upstream's largest block's charge, no block is one.
proof fn lemma_big_none(s: Seq<Block>, n: int, limit: int)
    requires
        blocks_ok(s),
        0 <= n <= s.len(),
        charged_to(s, n) <= limit,
        limit < CAP_WORDS / WORDS_PER_K,
    ensures
        big_to(s, n) == 0,
    decreases n,
{
    if n > 1 {
        lemma_charged_mono(s, n - 1, n);
        lemma_charged_mono(s, 1, n - 1);
        lemma_big_none(s, n - 1, limit);
        assert(charged_to(s, 1) == 0);
        assert(charged_to(s, n) == charged_to(s, n - 1) + s[n - 1].size as int / 256);
        if s[n - 1].size == CAP_WORDS {
            assert(CAP_WORDS as int / 256 >= CAP_WORDS / WORDS_PER_K);
        }
        assert(s[n - 1].size % WORDS_PER_K == 0);
    }
}

/// With no words given out, all the room of blocks `0..n` is free.
proof fn lemma_quiet_to(s: Seq<Block>, n: int)
    requires
        n <= s.len(),
        forall|j: int| 0 <= j < n ==> (#[trigger] s[j]).free == s[j].size - RWS_ANCHOR,
    ensures
        free_to(s, n) == room_to(s, n),
    decreases n,
{
    if n > 0 {
        lemma_quiet_to(s, n - 1);
    }
}

/// Everything shared by the frames of one `pcre2_dfa_match` call
/// (upstream's `dfa_match_block`).
#[verifier::reject_recursive_types(U)]
pub(crate) struct Ctx<'a, U: CodeUnit> {
    pub(crate) prog: &'a Prog<U>,
    pub(crate) ir: &'a Ir,
    pub(crate) text: Text<'a, U>,
    pub(crate) tables: &'a Tables,
    /// The match options, with `(*NOTEMPTY)` and friends folded in.
    pub(crate) moptions: u32,
    /// `PCRE2_ENDANCHORED` from the match or the pattern options.
    pub(crate) endanchored: bool,
    /// `PCRE2_DOLLAR_ENDONLY` in the pattern options.
    pub(crate) dollar_endonly: bool,
    /// `PCRE2_BSR_ANYCRLF`.
    pub(crate) bsr_anycrlf: bool,
    /// A partial match may be empty (lookbehind, or an empty-matching
    /// pattern).
    pub(crate) allow_empty_partial: bool,
    /// The call's start offset.
    pub(crate) start_offset: usize,
    pub(crate) match_limit: u32,
    pub(crate) depth_limit: u32,
    /// In KiB.
    pub(crate) heap_limit: usize,
    pub(crate) match_calls: u32,
    pub(crate) start_used: usize,
    pub(crate) last_used: usize,
    /// The Regional_Indicator run `\X`'s last count read
    /// (`Text::extuni`, #599). It depends only on the subject, so it holds
    /// for every frame and attempt of the call.
    pub(crate) ri: Option<RiKnown>,
    recursions: Vec<Recursion>,
    blocks: Vec<Block>,
    pub(crate) callout: Hook<'a, U>,
}

impl<'a, U: CodeUnit> Ctx<'a, U> {
    /// The subject fits a slice, the match calls are within the limit, the
    /// recursion workspace blocks are sound, and their charge is within
    /// `heap_limit`.
    pub(crate) closed spec fn inv(&self) -> bool {
        &&& self.text.s@.len() <= isize::MAX
        &&& self.match_calls <= self.match_limit
        &&& blocks_ok(self.blocks@)
        &&& self.charged() <= self.heap_limit
        &&& self.text.ri_fits(self.ri)
    }

    /// The KiB the blocks charge (upstream's `heap_used`).
    pub(crate) closed spec fn charged(&self) -> int {
        charged_to(self.blocks@, self.blocks@.len() as int)
    }

    /// The words the blocks give nested matches.
    pub(crate) closed spec fn room(&self) -> int {
        room_to(self.blocks@, self.blocks@.len() as int)
    }

    /// The words of the blocks not given out.
    pub(crate) closed spec fn avail(&self) -> int {
        free_to(self.blocks@, self.blocks@.len() as int)
    }

    /// No block has words given out.
    pub(crate) closed spec fn quiet(&self) -> bool {
        forall|j: int|
            0 <= j < self.blocks@.len() ==> (#[trigger] self.blocks@[j]).free == self.blocks@[j].size
                - RWS_ANCHOR
    }

    /// The blocks' room is the room of upstream's: the 30 KiB stack
    /// vector and the blocks it charges to `heap_limit`, each less its
    /// header. Every block but upstream's largest (a 4 GiB one, reachable
    /// only with a `heap_limit` of 4 GiB or more) is a whole number of
    /// KiB, so below that the room is within 30 KiB plus `heap_limit`.
    pub(crate) proof fn lemma_room(&self)
        requires
            self.inv(),
        ensures
            self.room() <= RWS_BASE_WORDS + WORDS_PER_K * self.limit_k() + 255 * self.big_blocks(),
            self.limit_k() < CAP_WORDS / WORDS_PER_K ==> self.big_blocks() == 0,
    {
        let s = self.blocks@;
        lemma_room_charged(s, s.len() as int);
        assert(WORDS_PER_K * charged_to(s, s.len() as int) <= WORDS_PER_K * self.heap_limit) by (
        nonlinear_arith)
            requires
                charged_to(s, s.len() as int) <= self.heap_limit,
        ;
        if self.heap_limit < CAP_WORDS / WORDS_PER_K {
            lemma_big_none(s, s.len() as int, self.heap_limit as int);
        }
    }

    /// `heap_limit`, in KiB.
    pub(crate) closed spec fn limit_k(&self) -> int {
        self.heap_limit as int
    }

    /// Upstream's largest blocks: those not a whole number of KiB.
    pub(crate) closed spec fn big_blocks(&self) -> int {
        big_to(self.blocks@, self.blocks@.len() as int)
    }

    /// Block `b` exists.
    pub(crate) closed spec fn has_block(&self, b: int) -> bool {
        0 <= b < self.blocks@.len()
    }

    /// The free words of block `b`.
    pub(crate) closed spec fn free_of(&self, b: int) -> int {
        self.blocks@[b].free as int
    }

    /// Each block's free words are among the free words.
    pub(crate) proof fn lemma_free_le(&self, j: int)
        requires
            self.has_block(j),
        ensures
            0 <= self.free_of(j) <= self.avail(),
    {
        lemma_free_le(self.blocks@, j, self.blocks@.len() as int);
    }

    /// With no words given out, all the room is free.
    pub(crate) proof fn lemma_quiet(&self)
        requires
            self.quiet(),
        ensures
            self.avail() == self.room(),
    {
        lemma_quiet_to(self.blocks@, self.blocks@.len() as int);
    }

    /// What a run keeps of the context is kept by any number of runs, and
    /// keeps the subject.
    pub(crate) proof fn lemma_same(a: &Self, b: &Self, c: &Self)
        ensures
            a.same(a),
            b.same(a) && c.same(b) ==> c.same(a),
            b.same(a) ==> b.subject_len() == a.subject_len(),
    {
    }

    /// The subject's length.
    pub(crate) closed spec fn subject_len(&self) -> nat {
        self.text.s@.len()
    }

    /// The calls left of `match_limit`.
    pub(crate) closed spec fn calls_left(&self) -> nat {
        (self.match_limit - self.match_calls) as nat
    }

    /// What a frame's run keeps of the context: the program, the subject,
    /// the options and the limit.
    pub(crate) closed spec fn same(&self, old: &Self) -> bool {
        &&& self.prog == old.prog
        &&& self.ir == old.ir
        &&& self.text == old.text
        &&& self.moptions == old.moptions
        &&& self.match_limit == old.match_limit
        &&& self.start_offset == old.start_offset
        &&& self.endanchored == old.endanchored
        &&& self.heap_limit == old.heap_limit
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        prog: &'a Prog<U>,
        ir: &'a Ir,
        text: Text<'a, U>,
        tables: &'a Tables,
        moptions: u32,
        start_offset: usize,
        limits: (u32, u32, u32),
        callout: Hook<'a, U>,
    ) -> (r: Ctx<'a, U>)
        ensures
            r.inv(),
            r.calls_left() == limits.0,
            r.subject_len() == text.s@.len(),
            r.quiet(),
            r.room() == 0,
            r.avail() == 0,
    {
        cg_pcre2_syntax::units::units_len(text.s);
        Ctx {
            prog,
            ir,
            text,
            tables,
            moptions,
            endanchored: false,
            dollar_endonly: false,
            bsr_anycrlf: false,
            allow_empty_partial: false,
            start_offset,
            match_limit: limits.0,
            depth_limit: limits.1,
            heap_limit: usize::try_from(limits.2).unwrap_or(usize::MAX),
            match_calls: 0,
            start_used: 0,
            last_used: 0,
            ri: None,
            recursions: Vec::new(),
            blocks: Vec::new(),
            callout,
        }
    }

    /// Resets the per-attempt state and the recursion workspace.
    pub(crate) fn begin_attempt(&mut self, at: usize) -> (r: Result<(), i32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same(old(self)),
            final(self).calls_left() == old(self).calls_left(),
            old(self).quiet() ==> final(self).quiet(),
            final(self).avail() - old(self).avail() == final(self).room() - old(self).room(),
            final(self).room() >= old(self).room(),
            r is Ok ==> final(self).has_block(0),
    {
        self.start_used = at;
        self.last_used = at;
        self.recursions.clear();
        if self.blocks.is_empty() {
            budget::try_reserve(&mut self.blocks, 4).map_err(|_e: TryReserveError| -> (r: i32)
                ensures
                    r == codes::ERROR_NOMEMORY,
                { codes::ERROR_NOMEMORY })?;
            proof {
                lemma_units();
            }
            budget::push_within(
                &mut self.blocks,
                Block { size: RWS_BASE_WORDS, free: RWS_BASE_WORDS - RWS_ANCHOR },
            );
            proof {
                let s = self.blocks@;
                assert(s.len() == 1);
                assert(charged_to(s, 1) == 0);
                assert(room_to(s, 0) == 0 && free_to(s, 0) == 0);
                assert(room_to(s, 1) == RWS_BASE_WORDS - RWS_ANCHOR);
                assert(free_to(s, 1) == RWS_BASE_WORDS - RWS_ANCHOR);
                assert(room_to(old(self).blocks@, 0) == 0 && free_to(old(self).blocks@, 0) == 0);
            }
        }
        Ok(())
    }

    /// The settings that come from the pattern and the match options.
    pub(crate) fn configure(
        &mut self,
        endanchored: bool,
        dollar_endonly: bool,
        bsr_anycrlf: bool,
        allow_empty_partial: bool,
    )
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).subject_len() == old(self).subject_len(),
            old(self).quiet() ==> final(self).quiet(),
            final(self).avail() == old(self).avail(),
    {
        self.endanchored = endanchored;
        self.dollar_endonly = dollar_endonly;
        self.bsr_anycrlf = bsr_anycrlf;
        self.allow_empty_partial = allow_empty_partial;
    }

    /// The leftmost code unit the match inspected.
    pub(crate) fn start_used(&self) -> usize {
        self.start_used
    }

    /// One past the rightmost code unit the match inspected.
    pub(crate) fn last_used(&self) -> usize {
        self.last_used
    }

    /// The program the frames run.
    pub(crate) fn prog(&self) -> &'a Prog<U> {
        self.prog
    }

    /// The match's start offset.
    pub(crate) fn start_offset(&self) -> usize {
        self.start_offset
    }

    fn hard(&self) -> bool {
        self.moptions & PARTIAL_HARD != 0
    }

    fn partial(&self) -> bool {
        self.moptions & (PARTIAL_HARD | PARTIAL_SOFT) != 0
    }

    /// The KiB the blocks charge (upstream's `heap_used`), read from the
    /// blocks themselves.
    fn heap_used(&self) -> (r: usize)
        requires
            self.inv(),
        ensures
            r == self.charged(),
    {
        let ghost s = self.blocks@;
        let mut used: usize = 0;
        let mut k: usize = 1;
        while k < self.blocks.len()
            invariant
                s == self.blocks@,
                1 <= k,
                k <= s.len() || k == 1,
                used == charged_to(s, k as int),
                charged_to(s, s.len() as int) <= self.heap_limit,
            decreases s.len() - k,
        {
            proof {
                lemma_charged_mono(s, k + 1, s.len() as int);
            }
            used += self.blocks[k].size / WORDS_PER_K;
            k += 1;
        }
        used
    }

    /// The free words of block `b`.
    pub(crate) fn free_at(&self, b: usize) -> (r: usize)
        requires
            self.has_block(b as int),
        ensures
            r == self.free_of(b as int),
    {
        self.blocks[b].free
    }

    /// Upstream's `more_workspace`: the block after `b`, reused or
    /// allocated (charged to the heap limit), with its free space reset.
    /// The blocks after `b` have no words given out, so the reset changes
    /// nothing, and the blocks there were are kept.
    fn more_workspace(&mut self, b: usize, need: usize) -> (r: Result<usize, i32>)
        requires
            old(self).inv(),
            b < old(self).blocks@.len(),
            forall|j: int|
                b < j < old(self).blocks@.len() ==> (#[trigger] old(self).blocks@[j]).free
                    == old(self).blocks@[j].size - RWS_ANCHOR,
        ensures
            final(self).inv(),
            final(self).same(old(self)),
            final(self).calls_left() == old(self).calls_left(),
            final(self).text == old(self).text,
            final(self).blocks@.len() >= old(self).blocks@.len(),
            forall|j: int|
                0 <= j < old(self).blocks@.len() ==> #[trigger] final(self).blocks@[j]
                    == old(self).blocks@[j],
            forall|j: int|
                old(self).blocks@.len() <= j < final(self).blocks@.len() ==> (
                #[trigger] final(self).blocks@[j]).free == final(self).blocks@[j].size - RWS_ANCHOR,
            r matches Ok(n) ==> n == b + 1 && n < final(self).blocks@.len()
                && final(self).blocks@[n as int].free >= need,
    {
        let ghost s = self.blocks@;
        let requested = need.checked_add(RWS_ANCHOR).ok_or(INTERNAL)?;
        let next = b.checked_add(1).ok_or(INTERNAL)?;
        if let Some(blk) = self.blocks.get(next) {
            if blk.size < requested {
                return Err(codes::ERROR_HEAPLIMIT);
            }
        } else {
            let size = self.blocks.get(b).ok_or(INTERNAL)?.size;
            let cap = CAP_WORDS;
            let mut newsize = if size >= cap / 2 {
                cap
            } else {
                size.checked_mul(2).ok_or(INTERNAL)?
            };
            let newsize_k = newsize / WORDS_PER_K;
            let ghost mut clamped = false;
            let used = self.heap_used();
            if used >= self.heap_limit {
                newsize = 0;
            } else {
                let available = self.heap_limit - used;
                if newsize_k > available {
                    newsize = available.saturating_mul(WORDS_PER_K);
                    proof {
                        clamped = true;
                        assert(available * WORDS_PER_K < CAP_WORDS) by (nonlinear_arith)
                            requires
                                available < CAP_WORDS / WORDS_PER_K,
                                WORDS_PER_K == 256,
                        ;
                        assert((available * WORDS_PER_K) / WORDS_PER_K as int == available) by (nonlinear_arith)
                            requires
                                WORDS_PER_K == 256,
                        ;
                        assert((available * WORDS_PER_K) % WORDS_PER_K as int == 0) by (nonlinear_arith)
                            requires
                                WORDS_PER_K == 256,
                        ;
                    }
                }
            }
            if newsize < requested {
                return Err(codes::ERROR_HEAPLIMIT);
            }
            proof {
                lemma_units();
                assert(next == s.len());
                if !clamped && newsize != CAP_WORDS {
                    // A doubled block: upstream's stack vector, or a whole
                    // number of KiB.
                    assert(newsize == 2 * size);
                    assert(size % WORDS_PER_K == 0);
                    assert((2 * size) % WORDS_PER_K as int == 0) by (nonlinear_arith)
                        requires
                            size as int % WORDS_PER_K as int == 0,
                            WORDS_PER_K == 256,
                    ;
                }
            }
            budget::reserve_one(&mut self.blocks)?;
            budget::push_within(&mut self.blocks, Block { size: newsize, free: 0 });
            proof {
                lemma_to_same(s, self.blocks@, s.len() as int);
                assert(charged_to(self.blocks@, (s.len() + 1) as int) == charged_to(s, s.len() as int)
                    + newsize as int / WORDS_PER_K as int);
            }
        }
        let blk = self.blocks.get_mut(next).ok_or(INTERNAL)?;
        blk.free = blk.size - RWS_ANCHOR;
        proof {
            if next < s.len() {
                assert(self.blocks@ =~= s);
            } else {
                lemma_to_same(s, self.blocks@, s.len() as int);
            }
        }
        Ok(next)
    }

    fn block_mut(&mut self, b: usize) -> (r: Result<&mut Block, i32>)
        ensures
            r is Ok ==> {
                &&& b < old(self).blocks@.len()
                &&& *r.unwrap() == old(self).blocks@[b as int]
                &&& final(self).blocks@ == old(self).blocks@.update(b as int, *final(r.unwrap()))
            },
            r is Err ==> final(self).blocks@ == old(self).blocks@,
            final(self).same(old(self)),
            final(self).text == old(self).text,
            final(self).match_calls == old(self).match_calls,
            final(self).ri == old(self).ri,
    {
        self.blocks.get_mut(b).ok_or(INTERNAL)
    }
}


/// A nested match that a frame asks for.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Call {
    /// The `Bra` whose alternatives the nested match runs.
    pub(crate) start_pc: u32,
    /// Where it starts.
    pub(crate) ptr: usize,
    /// The start offset it sees (for `\G`).
    pub(crate) start_offset: usize,
    /// Its ovector size, in entries.
    pub(crate) ovec: usize,
    /// The recursion workspace block it is charged to.
    pub(crate) rws: usize,
    /// The calling frame's level.
    pub(crate) rlevel: u32,
}

/// What running a frame produced.
#[derive(Debug)]
pub(crate) enum Yield {
    /// The frame waits for this nested match.
    Call(Call),
    /// The frame is done: a match count, `PCRE2_ERROR_NOMATCH`,
    /// `PCRE2_ERROR_PARTIAL` or an error.
    Return(i32),
}

/// An op waiting for its nested match.
#[derive(Clone, Copy, Debug)]
enum Pending {
    /// A lookaround assertion: on the right outcome, go to `next`.
    Assert { next: u32, success: bool },
    /// An assertion condition.
    Cond { yes: u32, no: u32, success: bool },
    /// A recursion; `next` follows the call.
    Recurse { next: u32 },
    /// An atomic group starting at `bra`.
    Once { bra: u32 },
    /// A possessive group repeat: `matched` iterations so far, the last
    /// ending at `local`.
    Pos {
        bra: u32,
        zero: bool,
        matched: u32,
        local: usize,
    },
}

/// Where a frame is in its loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Start,
    StepBegin,
    Scan,
}

/// One (nested) match: upstream's `internal_dfa_match` activation.
#[derive(Debug)]
pub(crate) struct Frame {
    start_pc: u32,
    /// The `Ket` that ends this (sub)pattern: reaching it is a match.
    end_pc: u32,
    current_subject: usize,
    start_offset: usize,
    rlevel: u32,
    /// The recursion workspace block for nested calls.
    rws: usize,
    /// States per vector.
    cap: usize,
    /// Even ovector size, in entries.
    offsetcount: usize,
    phase: Phase,
    ptr: usize,
    /// Which vector is active (0 or 1).
    cur: usize,
    active_count: usize,
    new_count: usize,
    i: usize,
    clen: usize,
    c: Option<u32>,
    match_count: i32,
    could_continue: bool,
    reset_could_continue: bool,
    partial_newline: bool,
    /// The op waiting for a nested match, the recursion workspace block
    /// its words are taken from, and how many.
    pending: Option<(Pending, usize, usize)>,
    result: Option<(i32, Vec<usize>)>,
}

/// The workspace and ovector of a nested match. The top frame uses the
/// caller's.
#[derive(Debug)]
pub(crate) struct Bufs {
    pub(crate) ws: Vec<i32>,
    pub(crate) ovec: Vec<usize>,
}

/// What processing one state did.
enum Flow {
    Next,
    Stay,
    Call(Call),
    Return(i32),
}

impl Frame {
    /// The top frame of an attempt at `at`.
    pub(crate) fn top<U: CodeUnit>(at: usize, start_offset: usize, prog: &Prog<U>) -> (r: Frame)
        ensures
            forall|wlen: nat, len: nat| at <= len ==> #[trigger] r.ready(wlen, len),
            !r.started(),
            r.block() == 0,
            r.idle(),
            !r.has_result(),
    {
        Frame::new(0, prog.end, at, start_offset, 0, 0)
    }

    /// A frame for a nested match, with its workspace (reusing `ws`'s
    /// buffer) and ovector. Each is reserved exactly before it is filled.
    pub(crate) fn nested<U: CodeUnit>(call: &Call, prog: &Prog<U>, ws: Vec<i32>) -> (r: Result<
        (Frame, Bufs),
        i32,
    >)
        ensures
            r matches Ok((f, _)) ==> forall|wlen: nat, len: nat|
                call.ptr <= len ==> #[trigger] f.ready(wlen, len),
            r matches Ok((f, _)) ==> !f.started() && f.block() == call.rws && f.idle()
                && !f.has_result(),
            r matches Ok((_, b)) ==> b.ws@.len() == NESTED_WS && b.ovec@.len() == call.ovec,
    {
        let (_, _, ket) = prog.bra(call.start_pc)?;
        let mut ws = ws;
        ws.clear();
        budget::try_reserve_exact(&mut ws, NESTED_WS).map_err(|_e: TryReserveError| -> (r: i32)
            ensures
                r == codes::ERROR_NOMEMORY,
            { codes::ERROR_NOMEMORY })?;
        budget::resize_within(&mut ws, NESTED_WS, 0);
        let mut ovec = Vec::new();
        budget::try_reserve_exact(&mut ovec, call.ovec).map_err(|_e: TryReserveError| -> (r: i32)
            ensures
                r == codes::ERROR_NOMEMORY,
            { codes::ERROR_NOMEMORY })?;
        budget::resize_within(&mut ovec, call.ovec, 0);
        Ok((
            Frame::new(call.start_pc, ket, call.ptr, call.start_offset, call.rlevel, call.rws),
            Bufs { ws, ovec },
        ))
    }

    fn new(start_pc: u32, end_pc: u32, at: usize, start_offset: usize, rlevel: u32, rws: usize) -> (r:
        Frame)
        ensures
            r.phase == Phase::Start,
            r.ptr == at && r.current_subject == at && r.clen == 0,
            r.active_count == 0 && r.new_count == 0 && r.i == 0 && r.cap == 0 && r.cur == 0,
            r.pending is None && r.result is None,
            r.rws == rws,
    {
        Frame {
            start_pc,
            end_pc,
            current_subject: at,
            start_offset,
            rlevel,
            rws,
            cap: 0,
            offsetcount: 0,
            phase: Phase::Start,
            ptr: at,
            cur: 0,
            active_count: 0,
            new_count: 0,
            i: 0,
            clen: 0,
            c: None,
            match_count: codes::ERROR_NOMATCH,
            could_continue: false,
            reset_could_continue: false,
            partial_newline: false,
            pending: None,
            result: None,
        }
    }

    /// Hands a nested match's result back to this frame.
    #[inline]
    pub(crate) fn deliver(&mut self, rc: i32, ovec: Vec<usize>)
        requires
            old(self).waiting(),
        ensures
            final(self).same_matches(old(self)),
            final(self).started() == old(self).started(),
            forall|wlen: nat, len: nat|
                old(self).ok(wlen, len) ==> #[trigger] final(self).ready(wlen, len),
            final(self).block() == old(self).block(),
            final(self).held() == old(self).held(),
            forall|j: int| #[trigger] final(self).held_at(j) == old(self).held_at(j),
            final(self).has_result(),
            final(self).result_words() == OVEC_UNIT * ovec@.len(),
            final(self).same_hold(old(self)),
    {
        self.result = Some((rc, ovec));
    }

    /// A frame waiting for a nested match has run.
    pub(crate) proof fn lemma_waiting_started(&self, wlen: nat, len: nat)
        requires
            self.ok(wlen, len),
            self.waiting(),
        ensures
            self.started(),
    {
    }

    /// What the frame holds of the recursion workspace.
    pub(crate) closed spec fn hold(&self) -> Hold {
        Hold {
            at: match self.pending {
                Some((_, b, need)) => Some((b, need)),
                None => None,
            },
            rws: self.rws,
        }
    }

    /// The words of the recursion workspace the frame holds: its nested
    /// match's, from the call until the frame takes the result.
    pub(crate) open spec fn held(&self) -> int {
        self.hold().words()
    }

    /// The words of block `j` the frame holds.
    pub(crate) open spec fn held_at(&self, j: int) -> int {
        self.hold().words_at(j)
    }

    /// The words of the nested match's ovector the frame has back.
    pub(crate) closed spec fn result_words(&self) -> int {
        match self.result {
            Some((_, ov)) => OVEC_UNIT * ov@.len(),
            None => 0,
        }
    }

    /// The frame has a nested match's result to take.
    pub(crate) closed spec fn has_result(&self) -> bool {
        self.result is Some
    }

    /// The recursion workspace block the frame takes words from.
    pub(crate) open spec fn block(&self) -> nat {
        self.hold().rws as nat
    }

    /// The frame waits for no nested match.
    pub(crate) open spec fn idle(&self) -> bool {
        self.hold().at is None
    }

    /// The frame holds what `old` holds, of the same block.
    pub(crate) open spec fn same_hold(&self, old: &Frame) -> bool {
        self.hold() == old.hold()
    }

    /// A frame's holding is never negative, and with no nested match it
    /// holds nothing.
    pub(crate) proof fn lemma_held(&self, wlen: nat, len: nat)
        ensures
            self.held() >= 0,
            self.ready(wlen, len) && !self.has_result() ==> self.idle(),
            self.waiting() ==> !self.has_result() && !self.idle(),
            !self.has_result() ==> self.result_words() == 0,
            self.result_words() >= 0,
    {
    }
}

/// What a frame holds of the recursion workspace: the block and the words
/// of its nested match while it waits for one, and the block it takes
/// words from.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) ghost struct Hold {
    pub(crate) at: Option<(usize, usize)>,
    pub(crate) rws: usize,
}

impl Hold {
    /// The words held.
    pub(crate) open spec fn words(self) -> int {
        match self.at {
            Some((_, need)) => need as int,
            None => 0,
        }
    }

    /// The words of block `j` held.
    pub(crate) open spec fn words_at(self, j: int) -> int {
        match self.at {
            Some((b, need)) => if b == j {
                need as int
            } else {
                0
            },
            None => 0,
        }
    }

    /// The words held are of the frame's own block.
    pub(crate) open spec fn own(self) -> bool {
        self.at matches Some((b, _)) ==> b == self.rws
    }
}

/// The words of blocks `0..n` a holding has.
spec fn held_to(h: Hold, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        held_to(h, n - 1) + h.words_at(n - 1)
    }
}

/// A holding is of one block.
proof fn lemma_held_to(h: Hold, n: int)
    requires
        h.own(),
    ensures
        held_to(h, n) == if 0 <= h.rws < n {
            h.words()
        } else {
            0
        },
    decreases n,
{
    if n > 0 {
        lemma_held_to(h, n - 1);
    }
}

/// `h` can take words of blocks `bs`: its block exists, it holds words
/// only of that block, and no later block has words given out.
#[verifier::opaque]
spec fn hold_ok(bs: Seq<Block>, h: Hold) -> bool {
    &&& h.rws < bs.len()
    &&& h.own()
    &&& forall|j: int| h.rws < j < bs.len() ==> (#[trigger] bs[j]).free == bs[j].size - RWS_ANCHOR
}

/// From blocks `b0` with holding `h0` to `bs` with `h`, the frame's use of
/// the workspace balances: each block keeps its size, and its free words
/// plus what the frame holds of it are as they were; a block added since
/// has nothing given out but to the frame. The frame's block never goes
/// back.
#[verifier::opaque]
spec fn hold_kept(bs: Seq<Block>, h: Hold, b0: Seq<Block>, h0: Hold) -> bool {
    &&& hold_ok(bs, h)
    &&& h.rws >= h0.rws
    &&& bs.len() >= b0.len()
    &&& forall|j: int|
        #![trigger bs[j]]
        0 <= j < b0.len() ==> {
            &&& bs[j].size == b0[j].size
            &&& bs[j].free + h.words_at(j) == b0[j].free + h0.words_at(j)
        }
    &&& forall|j: int|
        #![trigger bs[j]]
        b0.len() <= j < bs.len() ==> bs[j].free + h.words_at(j) == bs[j].size - RWS_ANCHOR
}

/// Keeping the workspace's use from where it is.
proof fn lemma_kept_refl(bs: Seq<Block>, h: Hold)
    requires
        hold_ok(bs, h),
    ensures
        hold_kept(bs, h, bs, h),
{
    reveal(hold_kept);
}

/// Keeping composes.
proof fn lemma_kept_trans(c: Seq<Block>, hc: Hold, b: Seq<Block>, hb: Hold, a: Seq<Block>, ha: Hold)
    requires
        hold_kept(b, hb, a, ha),
        hold_kept(c, hc, b, hb),
    ensures
        hold_kept(c, hc, a, ha),
{
    reveal(hold_kept);
    assert forall|j: int| 0 <= j < a.len() implies {
        &&& (#[trigger] c[j]).size == a[j].size
        &&& c[j].free + hc.words_at(j) == a[j].free + ha.words_at(j)
    } by {
        assert(b[j] == b[j]);
    }
    assert forall|j: int| a.len() <= j < c.len() implies (#[trigger] c[j]).free + hc.words_at(j)
        == c[j].size - RWS_ANCHOR by {
        if j < b.len() {
            assert(b[j] == b[j]);
        }
    }
}

/// Keeping ends in a holding that can take words.
proof fn lemma_kept_ok(bs: Seq<Block>, h: Hold, b0: Seq<Block>, h0: Hold)
    requires
        hold_kept(bs, h, b0, h0),
    ensures
        hold_ok(bs, h),
        h.rws >= h0.rws,
{
    reveal(hold_kept);
}

/// A step that changed nothing, or kept the workspace's use.
spec fn hold_step(bs: Seq<Block>, h: Hold, b0: Seq<Block>, h0: Hold) -> bool {
    (bs == b0 && h == h0) || hold_kept(bs, h, b0, h0)
}

proof fn lemma_step_kept(bs: Seq<Block>, h: Hold, b0: Seq<Block>, h0: Hold)
    requires
        hold_step(bs, h, b0, h0),
        hold_ok(b0, h0),
    ensures
        hold_kept(bs, h, b0, h0),
{
    if bs == b0 && h == h0 {
        lemma_kept_refl(bs, h);
    }
}

impl<'a, U: CodeUnit> Ctx<'a, U> {
    /// The recursion workspace blocks.
    pub(crate) closed spec fn blocks_view(&self) -> Seq<Block> {
        self.blocks@
    }

    /// A frame holding `h` can take words of the recursion workspace.
    pub(crate) closed spec fn rws_ok(&self, h: Hold) -> bool {
        hold_ok(self.blocks@, h)
    }

    /// From blocks `old` with holding `h0` to these with `h`, the frame's
    /// use of the workspace balances (`hold_kept`).
    pub(crate) closed spec fn rws_kept(&self, h: Hold, old: Seq<Block>, h0: Hold) -> bool {
        hold_kept(self.blocks@, h, old, h0)
    }

    /// From blocks `old` with holding `h0`, nothing changed, or the use
    /// balances.
    pub(crate) closed spec fn rws_step(&self, h: Hold, old: Seq<Block>, h0: Hold) -> bool {
        hold_step(self.blocks@, h, old, h0)
    }

    /// Keeping composes.
    pub(crate) proof fn lemma_rws_trans(&self, h: Hold, b: &Self, hb: Hold, a: Seq<Block>, ha: Hold)
        requires
            b.rws_kept(hb, a, ha),
            self.rws_kept(h, b.blocks_view(), hb),
        ensures
            self.rws_kept(h, a, ha),
            self.rws_ok(h),
    {
        lemma_kept_trans(self.blocks@, h, b.blocks@, hb, a, ha);
        lemma_kept_ok(self.blocks@, h, a, ha);
    }

    /// A step from a holding that could take words keeps the use.
    pub(crate) proof fn lemma_rws_step(&self, h: Hold, b: &Self, hb: Hold, a: Seq<Block>, ha: Hold)
        requires
            b.rws_kept(hb, a, ha),
            b.rws_ok(hb),
            self.rws_step(h, b.blocks_view(), hb),
        ensures
            self.rws_kept(h, a, ha),
            self.rws_ok(h),
    {
        lemma_step_kept(self.blocks@, h, b.blocks@, hb);
        lemma_kept_trans(self.blocks@, h, b.blocks@, hb, a, ha);
        lemma_kept_ok(self.blocks@, h, a, ha);
    }

    /// A holding that could take words keeps the use where it is.
    pub(crate) proof fn lemma_rws_refl(&self, h: Hold)
        requires
            self.rws_ok(h),
        ensures
            self.rws_kept(h, self.blocks_view(), h),
    {
        lemma_kept_refl(self.blocks@, h);
    }

    /// Keeping ends in a holding that can take words.
    pub(crate) proof fn lemma_rws_kept_ok(&self, h: Hold, old: Seq<Block>, h0: Hold)
        requires
            self.rws_kept(h, old, h0),
        ensures
            self.rws_ok(h),
    {
        lemma_kept_ok(self.blocks@, h, old, h0);
    }

    /// A frame's block exists.
    pub(crate) proof fn lemma_rws_block(&self, h: Hold)
        requires
            self.rws_ok(h),
        ensures
            self.has_block(h.rws as int),
    {
        reveal(hold_ok);
    }

    /// Keeping the frame's use of the workspace keeps the words given out
    /// but the frame's, and never shrinks the room.
    pub(crate) proof fn lemma_rws_sums(&self, h: Hold, old: &Self, h0: Hold)
        requires
            self.rws_kept(h, old.blocks_view(), h0),
            old.rws_ok(h0),
        ensures
            self.room() - self.avail() - h.words() == old.room() - old.avail() - h0.words(),
            self.room() >= old.room(),
    {
        reveal(hold_kept);
        reveal(hold_ok);
        let s = self.blocks@;
        let o = old.blocks@;
        lemma_sums_old(s, h, o, h0, o.len() as int);
        lemma_sums_new(s, h, o, h0, s.len() as int);
        lemma_held_to(h, s.len() as int);
        lemma_held_to(h0, o.len() as int);
    }
}

/// [`Ctx::lemma_rws_sums`] over the blocks there were.
proof fn lemma_sums_old(s: Seq<Block>, h: Hold, o: Seq<Block>, h0: Hold, n: int)
    requires
        0 <= n <= o.len() <= s.len(),
        forall|j: int|
            #![trigger s[j]]
            0 <= j < o.len() ==> {
                &&& s[j].size == o[j].size
                &&& s[j].free + h.words_at(j) == o[j].free + h0.words_at(j)
            },
    ensures
        free_to(s, n) + held_to(h, n) == free_to(o, n) + held_to(h0, n),
        room_to(s, n) == room_to(o, n),
    decreases n,
{
    if n > 0 {
        lemma_sums_old(s, h, o, h0, n - 1);
        assert(s[n - 1] == s[n - 1]);
    }
}

/// [`Ctx::lemma_rws_sums`] over the blocks added.
proof fn lemma_sums_new(s: Seq<Block>, h: Hold, o: Seq<Block>, h0: Hold, n: int)
    requires
        o.len() <= n <= s.len(),
        forall|j: int|
            #![trigger s[j]]
            0 <= j < o.len() ==> {
                &&& s[j].size == o[j].size
                &&& s[j].free + h.words_at(j) == o[j].free + h0.words_at(j)
            },
        forall|j: int|
            #![trigger s[j]]
            o.len() <= j < s.len() ==> s[j].free + h.words_at(j) == s[j].size - RWS_ANCHOR,
    ensures
        free_to(s, n) + held_to(h, n) - room_to(s, n) == free_to(o, o.len() as int) + held_to(
            h0,
            o.len() as int,
        ) - room_to(o, o.len() as int),
        room_to(s, n) >= room_to(o, o.len() as int),
    decreases n,
{
    if n > o.len() {
        lemma_sums_new(s, h, o, h0, n - 1);
        assert(s[n - 1] == s[n - 1]);
        assert(h.words_at(n - 1) >= 0);
    } else {
        lemma_sums_old(s, h, o, h0, n);
    }
}

/// The words of block `j` the frames hold.
spec fn held_at_all(fs: Seq<Frame>, j: int) -> int
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        held_at_all(fs.drop_last(), j) + fs.last().held_at(j)
    }
}

/// Frames whose blocks are no later than `r` hold nothing after it.
proof fn lemma_held_above(fs: Seq<Frame>, r: nat, j: int)
    requires
        r < j,
        forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).block() <= r,
        forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).hold().own(),
    ensures
        held_at_all(fs, j) == 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        let d = fs.drop_last();
        assert forall|k: int| 0 <= k < d.len() implies (#[trigger] d[k]).block() <= r && d[k].hold().own() by {
            assert(d[k] == fs[k]);
        }
        lemma_held_above(d, r, j);
        assert(fs[fs.len() - 1] == fs.last());
    }
}

/// The frames' blocks never go back along the stack.
proof fn lemma_rws_chain(fs: Seq<Frame>, k: int, m: int)
    requires
        0 <= k <= m < fs.len(),
        forall|i: int| 0 <= i < fs.len() - 1 ==> (#[trigger] fs[i]).block() <= fs[i + 1].block(),
    ensures
        fs[k].block() <= fs[m].block(),
    decreases m - k,
{
    if k < m {
        lemma_rws_chain(fs, k + 1, m);
        assert(fs[k].block() <= fs[k + 1].block());
    }
}

/// The frames of an attempt share the recursion workspace `bs` as
/// upstream's nested calls do: each holds words only of its own block,
/// which exists and is no earlier than the block of the frame below it,
/// and every block's free words plus what the frames hold of it are its
/// room.
#[verifier::opaque]
spec fn stack_ok_b(bs: Seq<Block>, fs: Seq<Frame>) -> bool {
    &&& fs.len() > 0
    &&& forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).block() < bs.len()
    &&& forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).hold().own()
    &&& forall|k: int| 0 <= k < fs.len() - 1 ==> (#[trigger] fs[k]).block() <= fs[k + 1].block()
    &&& forall|j: int|
        0 <= j < bs.len() ==> (#[trigger] bs[j]).free + held_at_all(fs, j) == bs[j].size - RWS_ANCHOR
}

impl<'a, U: CodeUnit> Ctx<'a, U> {
    /// The frames of an attempt share the recursion workspace
    /// (`stack_ok_b`).
    pub(crate) closed spec fn stack_rws(&self, fs: Seq<Frame>) -> bool {
        stack_ok_b(self.blocks@, fs)
    }

    /// The top frame can take words of the workspace.
    pub(crate) proof fn lemma_stack_top(&self, fs: Seq<Frame>)
        requires
            self.stack_rws(fs),
        ensures
            self.rws_ok(fs.last().hold()),
    {
        reveal(stack_ok_b);
        reveal(hold_ok);
        let t = fs.last();
        assert(fs[fs.len() - 1] == t);
        assert forall|k: int| 0 <= k < fs.len() implies (#[trigger] fs[k]).block() <= t.block() by {
            lemma_rws_chain(fs, k, fs.len() - 1);
        }
        assert forall|j: int| t.hold().rws < j < self.blocks@.len() implies (#[trigger] self.blocks@[
            j
        ]).free == self.blocks@[j].size - RWS_ANCHOR by {
            lemma_held_above(fs, t.block(), j);
        }
    }

    /// The stack's first frame, on blocks with nothing given out.
    pub(crate) proof fn lemma_stack_start(&self, t: Frame)
        requires
            self.quiet(),
            self.has_block(0),
            t.idle(),
            t.block() == 0,
        ensures
            self.stack_rws(seq![t]),
    {
        reveal(stack_ok_b);
        let fs = seq![t];
        assert(fs.drop_last() =~= Seq::<Frame>::empty());
        assert(fs.last() == t);
        assert(fs[0] == t);
        assert forall|j: int| 0 <= j < self.blocks@.len() implies (#[trigger] self.blocks@[j]).free
            + held_at_all(fs, j) == self.blocks@[j].size - RWS_ANCHOR by {
            assert(held_at_all(Seq::<Frame>::empty(), j) == 0);
            assert(held_at_all(fs, j) == held_at_all(fs.drop_last(), j) + t.held_at(j));
        }
    }

    /// The top frame ran from `old`, keeping its use of the workspace.
    pub(crate) proof fn lemma_stack_ran(&self, fs: Seq<Frame>, f: Frame, old: &Self)
        requires
            old.stack_rws(fs),
            self.rws_kept(f.hold(), old.blocks_view(), fs.last().hold()),
        ensures
            self.stack_rws(fs.update(fs.len() - 1, f)),
    {
        reveal(stack_ok_b);
        reveal(hold_kept);
        reveal(hold_ok);
        let n = fs.len();
        let g = fs.update(n - 1, f);
        let d = fs.drop_last();
        assert(g.drop_last() =~= d);
        assert(g.last() == f);
        assert(fs[n - 1] == fs.last());
        assert forall|k: int| 0 <= k < d.len() implies (#[trigger] d[k]).block() <= fs.last().block()
            && d[k].hold().own() by {
            assert(d[k] == fs[k]);
            lemma_rws_chain(fs, k, n - 1);
        }
        assert forall|k: int| 0 <= k < g.len() implies (#[trigger] g[k]).block() < self.blocks@.len()
            && g[k].hold().own() by {
            if k < n - 1 {
                assert(g[k] == fs[k]);
            }
        }
        assert forall|k: int| 0 <= k < g.len() - 1 implies (#[trigger] g[k]).block() <= g[k
            + 1].block() by {
            assert(g[k] == fs[k]);
            if k + 1 < n - 1 {
                assert(g[k + 1] == fs[k + 1]);
            }
        }
        assert forall|j: int| 0 <= j < self.blocks@.len() implies (#[trigger] self.blocks@[j]).free
            + held_at_all(g, j) == self.blocks@[j].size - RWS_ANCHOR by {
            assert(held_at_all(fs, j) == held_at_all(d, j) + fs.last().held_at(j));
            assert(held_at_all(g, j) == held_at_all(d, j) + f.held_at(j));
            if j >= old.blocks@.len() {
                lemma_held_above(d, fs.last().block(), j);
            } else {
                assert(old.blocks@[j] == old.blocks@[j]);
            }
        }
    }

    /// A nested frame starts on the block its caller took words of.
    pub(crate) proof fn lemma_stack_push(&self, fs: Seq<Frame>, c: Frame)
        requires
            self.stack_rws(fs),
            c.idle(),
            c.block() == fs.last().block(),
        ensures
            self.stack_rws(fs.push(c)),
    {
        reveal(stack_ok_b);
        let g = fs.push(c);
        assert(g.drop_last() =~= fs);
        assert(g.last() == c);
        assert(fs[fs.len() - 1] == fs.last());
        assert forall|k: int| 0 <= k < g.len() - 1 implies (#[trigger] g[k]).block() <= g[k
            + 1].block() by {
            assert(g[k] == fs[k]);
            if k + 1 < fs.len() {
                assert(g[k + 1] == fs[k + 1]);
            }
        }
        assert forall|k: int| 0 <= k < g.len() implies (#[trigger] g[k]).block() < self.blocks@.len()
            && g[k].hold().own() by {
            if k < fs.len() {
                assert(g[k] == fs[k]);
            }
        }
        assert forall|j: int| 0 <= j < self.blocks@.len() implies (#[trigger] self.blocks@[j]).free
            + held_at_all(g, j) == self.blocks@[j].size - RWS_ANCHOR by {
            assert(held_at_all(g, j) == held_at_all(fs, j) + c.held_at(j));
        }
    }

    /// A nested frame that is done holds nothing, so it leaves the stack
    /// as it found it; the last frame done leaves nothing given out.
    pub(crate) proof fn lemma_stack_pop(&self, fs: Seq<Frame>)
        requires
            self.stack_rws(fs),
            fs.last().idle(),
        ensures
            fs.len() > 1 ==> self.stack_rws(fs.drop_last()),
            fs.len() == 1 ==> self.quiet(),
    {
        reveal(stack_ok_b);
        let d = fs.drop_last();
        assert forall|j: int| 0 <= j < self.blocks@.len() implies held_at_all(fs, j) == held_at_all(
            d,
            j,
        ) by {}
        if fs.len() == 1 {
            assert(d =~= Seq::<Frame>::empty());
            assert forall|j: int| 0 <= j < self.blocks@.len() implies (#[trigger] self.blocks@[j]).free
                == self.blocks@[j].size - RWS_ANCHOR by {
                assert(held_at_all(d, j) == 0);
            }
        } else {
            assert forall|k: int| 0 <= k < d.len() - 1 implies (#[trigger] d[k]).block() <= d[k
                + 1].block() by {
                assert(d[k] == fs[k]);
                assert(d[k + 1] == fs[k + 1]);
            }
            assert forall|k: int| 0 <= k < d.len() implies (#[trigger] d[k]).block() < self.blocks@.len()
                && d[k].hold().own() by {
                assert(d[k] == fs[k]);
            }
        }
    }
}


impl Frame {
    /// Runs the frame until it needs a nested match or is done. `ws` and
    /// `ovec` are its workspace and ovector.
    pub(crate) fn run<U: CodeUnit>(&mut self, ws: &mut [i32], ovec: &mut [usize], cx: &mut Ctx<'_, U>) -> (r: Result<
        Yield,
        i32,
    >)
        requires
            old(self).ready(old(ws)@.len(), old(cx).subject_len()),
            old(cx).inv(),
            old(cx).rws_ok(old(self).hold()),
        ensures
            final(ovec)@.len() == old(ovec)@.len(),
            r is Ok && old(self).ov_ok(old(ovec)@, old(cx).subject_len()) ==> final(self).ov_ok(
                final(ovec)@,
                old(cx).subject_len(),
            ),
            r matches Ok(Yield::Return(rc)) ==> (rc >= 0 ==> rc == final(self).spec_match_count()),
            final(ws)@.len() == old(ws)@.len(),
            final(ovec)@.len() == old(ovec)@.len(),
            final(cx).inv(),
            final(cx).same(old(cx)),
            r is Ok ==> final(self).ok(final(ws)@.len(), final(cx).subject_len()),
            r is Ok ==> final(self).started(),
            r is Ok && !old(self).started() ==> final(cx).calls_left() < old(cx).calls_left(),
            r is Ok && old(self).started() ==> final(cx).calls_left() == old(cx).calls_left(),
            r matches Ok(Yield::Call(c)) ==> final(self).waiting() && c.ptr <= final(cx).subject_len(),
            r is Ok ==> final(cx).rws_kept(final(self).hold(), old(cx).blocks_view(), old(self).hold()),
            r is Ok ==> !final(self).has_result(),
            r matches Ok(Yield::Call(c)) ==> final(self).held() == NESTED_WS + OVEC_UNIT * c.ovec
                && c.rws == final(self).block(),
            r matches Ok(Yield::Return(_)) ==> final(self).idle(),
    {
        self.run_loop(ws, ovec, cx)
    }
}


/// The workspace offset of a state's op: the op index plus one, so that 0
/// never occurs and a negative value marks a waiting state.
fn enc(pc: u32) -> (r: Result<i32, i32>)
    ensures
        r is Ok <==> pc < i32::MAX,
        r matches Ok(v) ==> v == pc + 1,
        r matches Err(e) ==> e == INTERNAL,
{
    i32::try_from(pc)
        .ok()
        .and_then(
            |p: i32| -> (q: Option<i32>)
                ensures
                    q is Some <==> p < i32::MAX,
                    q matches Some(v) ==> v == p + 1,
                { p.checked_add(1) },
        )
        .ok_or(INTERNAL)
}

/// Match `k` of a nested match's result: its start and end, which lie
/// between where the nested match started (`origin`) and the end of the
/// subject (`len`). Anything else is an internal error: the frame stack
/// only hands back what a nested frame recorded, so the check never fails
/// (verus/theorems/AW6.md).
#[inline]
fn pair(offs: &[usize], k: usize, origin: usize, len: usize) -> (r: Result<(usize, usize), i32>)
    ensures
        r matches Ok((s, e)) ==> origin <= s <= e <= len,
{
    let i = k.checked_mul(2).ok_or(INTERNAL)?;
    let j = i.checked_add(2).ok_or(INTERNAL)?;
    match offs.get(i..j) {
        Some(p) if p.len() == 2 && origin <= p[0] && p[0] <= p[1] && p[1] <= len => Ok((p[0], p[1])),
        _ => Err(INTERNAL),
    }
}

fn next_pc(pc: u32) -> (r: Result<u32, i32>)
    ensures
        r is Ok <==> pc < u32::MAX,
        r matches Ok(v) ==> v == pc + 1,
        r matches Err(e) ==> e == INTERNAL,
{
    pc.checked_add(1).ok_or(INTERNAL)
}

/// Where state `idx` of vector `which` starts in a workspace whose
/// vectors hold `cap` states: after the two header words, three words a
/// state.
spec fn slot_at(cap: nat, which: nat, idx: nat) -> nat {
    2 + 3 * cap * which + 3 * idx
}

/// The state at word `at` of a workspace.
spec fn word3(ws: Seq<i32>, at: nat) -> (i32, i32, i32) {
    (ws[at as int], ws[(at + 1) as int], ws[(at + 2) as int])
}

/// State `idx` of vector `which`.
spec fn st_at(ws: Seq<i32>, cap: nat, which: nat, idx: nat) -> (i32, i32, i32) {
    word3(ws, slot_at(cap, which, idx))
}

/// [`st_at`] with an `int` index, for quantifiers.
spec fn st_i(ws: Seq<i32>, cap: nat, which: nat, idx: int) -> (i32, i32, i32) {
    st_at(ws, cap, which, idx as nat)
}

/// `ws` with state `st` written at word `at`.
spec fn put(ws: Seq<i32>, at: nat, st: (i32, i32, i32)) -> Seq<i32> {
    ws.update(at as int, st.0).update((at + 1) as int, st.1).update((at + 2) as int, st.2)
}

/// What a state still waits for after this character: a waiting state's
/// skip count, while it is positive.
spec fn wt(st: (i32, i32, i32)) -> nat {
    if st.0 < 0 && st.2 > 0 {
        st.2 as nat
    } else {
        0
    }
}

/// [`wt`] summed over states `from..to` of vector `which`.
spec fn wait_sum(ws: Seq<i32>, cap: nat, which: nat, from: int, to: int) -> nat
    decreases to - from,
{
    if from >= to {
        0
    } else {
        wt(st_i(ws, cap, which, from)) + wait_sum(ws, cap, which, from + 1, to)
    }
}

/// A sum over states that did not change did not change.
proof fn lemma_wait_same(ws0: Seq<i32>, ws1: Seq<i32>, cap: nat, which: nat, from: int, to: int)
    requires
        0 <= from,
        forall|k: int|
            from <= k < to ==> #[trigger] st_i(ws1, cap, which, k) == st_i(ws0, cap, which, k),
    ensures
        wait_sum(ws1, cap, which, from, to) == wait_sum(ws0, cap, which, from, to),
    decreases to - from,
{
    if from < to {
        lemma_wait_same(ws0, ws1, cap, which, from + 1, to);
    }
}

/// One more state at the end adds its [`wt`].
proof fn lemma_wait_push(ws: Seq<i32>, cap: nat, which: nat, from: int, to: int)
    requires
        0 <= from <= to,
    ensures
        wait_sum(ws, cap, which, from, to + 1) == wait_sum(ws, cap, which, from, to) + wt(
            st_i(ws, cap, which, to),
        ),
    decreases to - from,
{
    if from < to {
        lemma_wait_push(ws, cap, which, from + 1, to);
    } else {
        assert(wait_sum(ws, cap, which, from + 1, to + 1) == 0);
    }
}

/// Writing a state leaves every other state of either vector as it was.
proof fn lemma_put_other(ws: Seq<i32>, cap: nat, w: nat, j: nat, st: (i32, i32, i32), v: nat, k: nat)
    requires
        w <= 1,
        v <= 1,
        j < cap,
        k < cap,
        w != v || j != k,
        slot_at(cap, w, j) + 3 <= ws.len(),
    ensures
        st_at(put(ws, slot_at(cap, w, j), st), cap, v, k) == st_at(ws, cap, v, k),
{
    let a = slot_at(cap, w, j);
    let b = slot_at(cap, v, k);
    assert(b + 3 <= a || a + 3 <= b) by (nonlinear_arith)
        requires
            a == 2 + 3 * cap * w + 3 * j,
            b == 2 + 3 * cap * v + 3 * k,
            w <= 1,
            v <= 1,
            j < cap,
            k < cap,
            w != v || j != k,
    ;
}

/// Writing state `j` of vector `w` (at or past `to`, or in the other
/// vector) leaves the sum over `from..to` of vector `v` as it was.
proof fn lemma_wait_put(
    ws: Seq<i32>,
    cap: nat,
    w: nat,
    j: nat,
    st: (i32, i32, i32),
    v: nat,
    from: int,
    to: int,
)
    requires
        w <= 1,
        v <= 1,
        j < cap,
        0 <= from,
        to <= cap,
        w != v || j >= to || j < from,
        slot_at(cap, w, j) + 3 <= ws.len(),
    ensures
        wait_sum(put(ws, slot_at(cap, w, j), st), cap, v, from, to) == wait_sum(ws, cap, v, from, to),
{
    assert forall|k: int| from <= k < to implies st_i(put(ws, slot_at(cap, w, j), st), cap, v, k)
        == st_i(ws, cap, v, k) by {
        lemma_put_other(ws, cap, w, j, st, v, k as nat);
    }
    lemma_wait_same(ws, put(ws, slot_at(cap, w, j), st), cap, v, from, to);
}

/// A state just written reads back.
proof fn lemma_put_read(ws: Seq<i32>, cap: nat, w: nat, j: nat, st: (i32, i32, i32))
    requires
        slot_at(cap, w, j) + 3 <= ws.len(),
    ensures
        st_at(put(ws, slot_at(cap, w, j), st), cap, w, j) == st,
{
}

impl Frame {
    /// The frame's vectors fit a workspace of `wlen` words: the current one
    /// (`cur`) and the next, each at most `cap` states.
    spec fn fits(&self, wlen: nat) -> bool {
        &&& self.cur <= 1
        &&& self.active_count <= self.cap
        &&& self.new_count <= self.cap
        &&& self.i <= self.active_count
        &&& (self.cap == 0 || 6 * self.cap + 2 <= wlen)
    }

    /// The frame stands inside a subject of `len` code units: its position
    /// and the character there, where it started, and where a possessive
    /// repeat's last iteration ended.
    spec fn at_text(&self, len: nat) -> bool {
        &&& self.ptr <= len
        &&& (self.phase != Phase::StepBegin ==> self.ptr + self.clen <= len)
        &&& self.current_subject <= len
        &&& (self.pending matches Some((Pending::Pos { local, .. }, _, _)) ==> self.ptr <= local
            <= len)
    }

    /// A frame not yet started has no states and waits for nothing.
    spec fn fresh_ok(&self) -> bool {
        self.phase == Phase::Start ==> {
            &&& self.active_count == 0
            &&& self.new_count == 0
            &&& self.i == 0
            &&& self.cap == 0
            &&& self.clen == 0
            &&& self.ptr == self.current_subject
            &&& self.pending is None
        }
    }

    /// The frame's invariant, for a workspace of `wlen` words and a
    /// subject of `len` code units.
    pub(crate) closed spec fn ok(&self, wlen: nat, len: nat) -> bool {
        &&& self.fits(wlen)
        &&& self.at_text(len)
        &&& self.fresh_ok()
        &&& (self.pending is Some ==> self.phase == Phase::Scan && self.i < self.active_count)
        &&& (self.result is Some ==> self.pending is Some)
    }

    /// Where the frame is in the subject and its vectors: what processing
    /// one state keeps.
    spec fn pos_same(&self, old: &Self) -> bool {
        &&& self.cap == old.cap
        &&& self.cur == old.cur
        &&& self.ptr == old.ptr
        &&& self.clen == old.clen
        &&& self.i == old.i
        &&& self.phase == old.phase
        &&& self.current_subject == old.current_subject
        &&& self.start_pc == old.start_pc
        &&& self.end_pc == old.end_pc
        &&& self.start_offset == old.start_offset
    }

    /// What a step keeps of the frame, its workspace and the context: the
    /// invariants, the workspace's length, and the context's program,
    /// subject, options and calls.
    spec fn kept<U: CodeUnit>(&self, ws: Seq<i32>, ws0: Seq<i32>, cx: &Ctx<'_, U>, cx0: &Ctx<'_, U>) -> bool {
        &&& ws.len() == ws0.len()
        &&& self.ok(ws.len(), cx.text.s@.len())
        &&& cx.inv()
        &&& cx.same(cx0)
        &&& cx.calls_left() == cx0.calls_left()
    }

    /// What the current vector's states from `from` on still wait for.
    spec fn wa(&self, ws: Seq<i32>, from: int) -> nat {
        wait_sum(ws, self.cap as nat, self.cur as nat, from, self.active_count as int)
    }

    /// What the next vector's states still wait for.
    spec fn wn(&self, ws: Seq<i32>) -> nat {
        wait_sum(ws, self.cap as nat, (1 - self.cur) as nat, 0, self.new_count as int)
    }

    /// At the end of the subject (no character to read), a step that adds
    /// no next state: the next vector and what the current vector's later
    /// states wait for are as in `old`.
    spec fn still(&self, ws: Seq<i32>, old: &Self, ws0: Seq<i32>) -> bool {
        &&& self.new_count == old.new_count
        &&& self.wn(ws) == old.wn(ws0)
        &&& self.wa(ws, old.i + 1) == old.wa(ws0, old.i + 1)
    }

    /// The loop's measure at the end of the subject: before a step, the
    /// next states and what they wait for; during one, also what the
    /// current states still to be processed wait for.
    spec fn measure(&self, ws: Seq<i32>) -> nat {
        if self.phase == Phase::StepBegin {
            (self.new_count + self.wn(ws)) as nat
        } else {
            (self.new_count + self.wn(ws) + self.wa(ws, self.i as int) + 1) as nat
        }
    }

    /// The frame can run on a workspace of `wlen` words: its invariant,
    /// and a frame waiting for a nested match has the result.
    pub(crate) closed spec fn ready(&self, wlen: nat, len: nat) -> bool {
        &&& self.ok(wlen, len)
        &&& (self.pending is Some ==> self.result is Some)
    }

    /// The frame has run before.
    pub(crate) closed spec fn started(&self) -> bool {
        self.phase != Phase::Start
    }

    /// The frame waits for a nested match it has not had back.
    pub(crate) closed spec fn waiting(&self) -> bool {
        &&& self.pending is Some
        &&& self.result is None
    }

    /// The entries of the frame's ovector its matches so far report
    /// ([`Frame::record_match`], longest first): with `match_count`
    /// matches the first `2 * match_count`, with 0 (the ovector filled up)
    /// every whole pair, and none before the first.
    spec fn reported(&self) -> int {
        if self.match_count > 0 {
            2 * self.match_count
        } else if self.match_count == 0 {
            self.offsetcount as int
        } else {
            0
        }
    }

    /// The top frame's ovector `ov` holds the entries it reports, each
    /// inside a subject of `len` units (OV1, DR1). A frame not started
    /// reports none.
    pub(crate) closed spec fn ov_ok(&self, ov: Seq<usize>, len: nat) -> bool {
        self.phase != Phase::Start ==> {
            &&& self.offsetcount == 2 * (ov.len() / 2)
            &&& (self.match_count > 0 ==> 2 * self.match_count <= self.offsetcount)
            &&& forall|i: int| 0 <= i < self.reported() ==> #[trigger] ov[i] <= len
        }
    }

    /// The match count and the ovector size are as in `old`.
    pub(crate) closed spec fn same_matches(&self, old: &Self) -> bool {
        &&& self.match_count == old.match_count
        &&& self.offsetcount == old.offsetcount
    }

    /// The match count, which the frame returns when it is done.
    pub(crate) closed spec fn spec_match_count(&self) -> i32 {
        self.match_count
    }

    /// A frame not started reports nothing ([`Frame::ov_ok`]).
    pub(crate) proof fn lemma_fresh_ov_ok(&self, ov: Seq<usize>, len: nat)
        requires
            !self.started(),
        ensures
            self.ov_ok(ov, len),
    {
    }

    /// [`Frame::ov_ok`] holds for `ov` after the frame took a nested
    /// match's result, which changes neither the match count nor the
    /// ovector size.
    pub(crate) proof fn lemma_ov_ok_kept(&self, old: &Self, ov: Seq<usize>, len: nat)
        requires
            old.ov_ok(ov, len),
            self.same_matches(old),
            self.started() == old.started(),
        ensures
            self.ov_ok(ov, len),
    {
    }

    /// The entries a started frame's non-negative match count reports
    /// (`pcre2_dfa_match`'s return code: `2 * rc`, or every whole pair for
    /// 0) are inside the subject.
    pub(crate) proof fn lemma_reported(&self, ov: Seq<usize>, len: nat)
        requires
            self.ov_ok(ov, len),
            self.started(),
            self.spec_match_count() >= 0,
        ensures
            self.spec_match_count() > 0 ==> 2 * self.spec_match_count() <= 2 * (ov.len() / 2),
            forall|i: int|
                0 <= i < (if self.spec_match_count() == 0 {
                    2 * (ov.len() as int / 2)
                } else {
                    2 * self.spec_match_count() as int
                }) ==> #[trigger] ov[i] <= len,
    {
    }

    /// Only the two counts differ from `old`.
    spec fn keeps(&self, old: &Self) -> bool {
        *self == (Frame { active_count: self.active_count, new_count: self.new_count, ..*old })
    }

    /// A state of either vector lies inside the workspace.
    proof fn lemma_slot_in(&self, wlen: usize, which: nat, idx: nat)
        ensures
            self.fits(wlen as nat) && which <= 1 && idx < self.cap ==> {
                &&& slot_at(self.cap as nat, which, idx) + 3 <= wlen
                &&& 6 * self.cap + 2 <= usize::MAX
            },
    {
        if self.fits(wlen as nat) && which <= 1 && idx < self.cap {
            assert(3 * self.cap * which + 3 * idx + 3 <= 6 * self.cap) by (nonlinear_arith)
                requires
                    which <= 1,
                    idx < self.cap,
            ;
        }
    }
}


impl Frame {
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn run_loop<U: CodeUnit>(&mut self, ws: &mut [i32], ovec: &mut [usize], cx: &mut Ctx<'_, U>) -> (r: Result<
        Yield,
        i32,
    >)
        requires
            old(self).ok(old(ws)@.len(), old(cx).text.s@.len()),
            old(self).pending is Some ==> old(self).result is Some,
            old(cx).inv(),
            old(cx).rws_ok(old(self).hold()),
        ensures
            final(ovec)@.len() == old(ovec)@.len(),
            r is Ok && old(self).ov_ok(old(ovec)@, old(cx).text.s@.len()) ==> final(self).ov_ok(
                final(ovec)@,
                old(cx).text.s@.len(),
            ),
            r matches Ok(Yield::Return(rc)) ==> (rc >= 0 ==> rc == final(self).spec_match_count()),
            final(ws)@.len() == old(ws)@.len(),
            final(ovec)@.len() == old(ovec)@.len(),
            final(cx).inv(),
            final(cx).same(old(cx)),
            r is Ok ==> final(self).ok(final(ws)@.len(), final(cx).text.s@.len()),
            r is Ok ==> final(self).result is None,
            r is Ok ==> final(self).phase != Phase::Start,
            r is Ok && old(self).phase == Phase::Start ==> final(cx).calls_left() < old(
                cx,
            ).calls_left(),
            r is Ok && old(self).phase != Phase::Start ==> final(cx).calls_left() == old(
                cx,
            ).calls_left(),
            r matches Ok(Yield::Call(_)) ==> final(self).pending is Some,
            r matches Ok(Yield::Call(c)) ==> c.ptr <= final(cx).text.s@.len(),
            r is Ok ==> final(cx).rws_kept(final(self).hold(), old(cx).blocks_view(), old(self).hold()),
            r matches Ok(Yield::Call(c)) ==> final(self).held() == NESTED_WS + OVEC_UNIT * c.ovec
                && c.rws == final(self).block(),
            r matches Ok(Yield::Return(_)) ==> final(self).idle(),
    {
        let ghost len = cx.text.s@.len();
        let ghost cs = *cx;
        let ghost fs = *self;
        let ghost ov_in = old(self).ov_ok(old(ovec)@, len);
        if matches!(self.phase, Phase::Start) {
            self.init(ws, ovec, cx)?;
            self.phase = Phase::StepBegin;
        }
        proof {
            cs.lemma_rws_refl(fs.hold());
        }
        if let Some((rc, offs)) = self.result.take() {
            let ghost c1 = *cx;
            let ghost f1 = *self;
            let flow = self.resume(ws, cx, rc, &offs)?;
            proof {
                cx.lemma_rws_step(self.hold(), &c1, f1.hold(), cs.blocks_view(), fs.hold());
            }
            match flow {
                Flow::Next => self.i += 1,
                Flow::Stay => {},
                Flow::Call(c) => return Ok(Yield::Call(c)),
                Flow::Return(rc) => return Ok(Yield::Return(rc)),
            }
        }
        let ghost cx0 = *cx;
        // Each round is one character: the position moves on, or, at the
        // end of the subject, what the states still wait for shrinks.
        loop
            invariant
                ovec@.len() == old(ovec)@.len(),
                ov_in ==> self.ov_ok(ovec@, len),
                self.ok(ws@.len(), len),
                cx.inv(),
                cx.same(&cx0),
                cx.calls_left() == cx0.calls_left(),
                cx.text.s@.len() == len,
                ws@.len() == old(ws)@.len(),
                self.phase == Phase::StepBegin || self.phase == Phase::Scan,
                self.pending is None,
                self.result is None,
                ovec@.len() == old(ovec)@.len(),
                cx.rws_kept(self.hold(), cs.blocks_view(), fs.hold()),
                cx.rws_ok(self.hold()),
            decreases len - self.ptr, self.measure(ws@),
        {
            let ghost p0 = self.ptr;
            let ghost m0 = self.measure(ws@);
            if matches!(self.phase, Phase::StepBegin) {
                let ghost f0 = *self;
                let ghost c0 = *cx;
                let ghost ws0 = ws@;
                self.begin_step(ws, cx);
                self.phase = Phase::Scan;
                proof {
                    // The current vector is the last step's next one.
                    assert forall|k: int| 0 <= k < self.active_count implies #[trigger] st_i(
                        ws@,
                        self.cap as nat,
                        self.cur as nat,
                        k,
                    ) == st_i(ws0, self.cap as nat, self.cur as nat, k) by {
                        self.lemma_slot_in(ws.len(), self.cur as nat, k as nat);
                    }
                    lemma_wait_same(
                        ws0,
                        ws@,
                        self.cap as nat,
                        self.cur as nat,
                        0,
                        self.active_count as int,
                    );
                    assert(self.wa(ws@, 0) == f0.wn(ws0));
                }
            }
            while self.i < self.active_count
                invariant
                    ovec@.len() == old(ovec)@.len(),
                    ov_in ==> self.ov_ok(ovec@, len),
                    self.ok(ws@.len(), len),
                    cx.inv(),
                    cx.same(&cx0),
                    cx.calls_left() == cx0.calls_left(),
                    cx.text.s@.len() == len,
                    ws@.len() == old(ws)@.len(),
                    self.phase == Phase::Scan,
                    self.pending is None,
                    self.result is None,
                    self.ptr == p0,
                    self.clen == 0 ==> (self.new_count + self.wn(ws@) + self.wa(ws@, self.i as int)
                        + 1 <= m0 || (self.active_count == 0 && self.new_count == 0)),
                    ovec@.len() == old(ovec)@.len(),
                    cx.rws_kept(self.hold(), cs.blocks_view(), fs.hold()),
                    cx.rws_ok(self.hold()),
                decreases self.cap - self.i,
            {
                let ghost c2 = *cx;
                let ghost f2 = *self;
                let flow = self.process(ws, ovec, cx)?;
                proof {
                    cx.lemma_rws_step(self.hold(), &c2, f2.hold(), cs.blocks_view(), fs.hold());
                }
                match flow {
                    Flow::Next => self.i += 1,
                    Flow::Stay => {},
                    Flow::Call(c) => return Ok(Yield::Call(c)),
                    Flow::Return(rc) => return Ok(Yield::Return(rc)),
                }
            }
            if self.new_count == 0 {
                self.end_partial(cx);
                break;
            }
            self.ptr = self.ptr.checked_add(self.clen).ok_or(INTERNAL)?;
            self.phase = Phase::StepBegin;
        }
        if self.match_count >= 0 && cx.endanchored && self.ptr < cx.text.len() {
            self.match_count = codes::ERROR_NOMATCH;
        }
        Ok(Yield::Return(self.match_count))
    }

    // ---- state vectors ----

    /// Where state `idx` of vector `which` starts in the workspace.
    #[inline(always)]
    fn slot(&self, which: usize, idx: usize) -> (r: Result<usize, i32>)
        ensures
            r matches Ok(at) ==> at == slot_at(self.cap as nat, which as nat, idx as nat),
            which <= 1 && idx < self.cap && 6 * self.cap + 2 <= usize::MAX ==> r is Ok,
    {
        proof {
            if which <= 1 && idx < self.cap && 6 * self.cap + 2 <= usize::MAX {
                assert(3 * self.cap * which <= 3 * self.cap) by (nonlinear_arith)
                    requires
                        which <= 1,
                ;
            }
        }
        let base = match INTS_PER_STATE.checked_mul(self.cap) {
            Some(v) => match v.checked_mul(which) {
                Some(v) => v.checked_add(2),
                None => None,
            },
            None => None,
        };
        match (base, idx.checked_mul(INTS_PER_STATE)) {
            (Some(b), Some(o)) => b.checked_add(o).ok_or(INTERNAL),
            _ => Err(INTERNAL),
        }
    }

    #[inline(always)]
    fn get(&self, ws: &[i32], which: usize, idx: usize) -> (r: Result<(i32, i32, i32), i32>)
        ensures
            r matches Ok(st) ==> slot_at(self.cap as nat, which as nat, idx as nat) + 3 <= ws@.len()
                && st == st_at(ws@, self.cap as nat, which as nat, idx as nat),
            self.fits(ws@.len()) && which <= 1 && idx < self.cap ==> r is Ok,
    {
        proof {
            self.lemma_slot_in(ws.len(), which as nat, idx as nat);
        }
        let at = self.slot(which, idx)?;
        match ws.get(at..at.saturating_add(INTS_PER_STATE)) {
            Some(s) if s.len() == INTS_PER_STATE => Ok((s[0], s[1], s[2])),
            _ => Err(INTERNAL),
        }
    }

    #[inline(always)]
    fn set(&self, ws: &mut [i32], which: usize, idx: usize, st: (i32, i32, i32)) -> (r: Result<
        (),
        i32,
    >)
        ensures
            final(ws)@.len() == old(ws)@.len(),
            r is Ok ==> slot_at(self.cap as nat, which as nat, idx as nat) + 3 <= old(ws)@.len()
                && final(ws)@ == put(old(ws)@, slot_at(self.cap as nat, which as nat, idx as nat), st),
            r is Err ==> final(ws)@ == old(ws)@,
            self.fits(old(ws)@.len()) && which <= 1 && idx < self.cap ==> r is Ok,
    {
        proof {
            self.lemma_slot_in(ws.len(), which as nat, idx as nat);
        }
        let at = self.slot(which, idx)?;
        match ws.get_mut(at..at.saturating_add(INTS_PER_STATE)) {
            Some(slot) if slot.len() == INTS_PER_STATE => {
                slot[0] = st.0;
                slot[1] = st.1;
                slot[2] = st.2;
                proof {
                    assert(ws@ =~= put(old(ws)@, at as nat, st));
                }
                Ok(())
            },
            _ => Err(INTERNAL),
        }
    }

    /// Upstream's `ADD_ACTIVE`/`ADD_ACTIVE_DATA` with a raw offset.
    #[inline(always)]
    fn add_active_raw(&mut self, ws: &mut [i32], off: i32, count: i32, data: i32) -> (r: Result<
        (),
        i32,
    >)
        requires
            old(self).fits(old(ws)@.len()),
        ensures
            final(self).fits(final(ws)@.len()),
            final(ws)@.len() == old(ws)@.len(),
            final(self).keeps(old(self)),
            final(self).new_count == old(self).new_count,
            r is Ok ==> final(self).active_count == old(self).active_count + 1 && final(ws)@ == put(
                old(ws)@,
                slot_at(old(self).cap as nat, old(self).cur as nat, old(self).active_count as nat),
                (off, count, data),
            ),
            r is Err ==> final(self).active_count == old(self).active_count && final(ws)@ == old(
                ws,
            )@,
            r is Ok ==> forall|from: int|
                0 <= from <= old(self).active_count ==> #[trigger] final(self).wa(final(ws)@, from)
                    == old(self).wa(old(ws)@, from) + wt((off, count, data)),
            final(self).wn(final(ws)@) == old(self).wn(old(ws)@),
            r is Err ==> forall|from: int|
                #[trigger] final(self).wa(final(ws)@, from) == old(self).wa(old(ws)@, from),
    {
        if self.active_count >= self.cap {
            return Err(codes::ERROR_DFA_WSSIZE);
        }
        let ghost ws0 = ws@;
        self.set(ws, self.cur, self.active_count, (off, count, data))?;
        self.active_count += 1;
        proof {
            let cap = self.cap as nat;
            let cur = self.cur as nat;
            let ac = old(self).active_count as nat;
            let st = (off, count, data);
            old(self).lemma_slot_in(ws0.len() as usize, cur, ac);
            assert forall|from: int| 0 <= from <= ac implies #[trigger] self.wa(ws@, from)
                == old(self).wa(ws0, from) + wt(st) by {
                lemma_wait_push(ws@, cap, cur, from, ac as int);
                lemma_wait_put(ws0, cap, cur, ac, st, cur, from, ac as int);
                lemma_put_read(ws0, cap, cur, ac, st);
            }
            lemma_wait_put(ws0, cap, cur, ac, st, (1 - cur) as nat, 0, self.new_count as int);
        }
        Ok(())
    }

    #[inline(always)]
    fn add_active(&mut self, ws: &mut [i32], pc: u32, count: i32) -> (r: Result<(), i32>)
        requires
            old(self).fits(old(ws)@.len()),
        ensures
            final(self).fits(final(ws)@.len()),
            final(ws)@.len() == old(ws)@.len(),
            final(self).keeps(old(self)),
            final(self).new_count == old(self).new_count,
            r is Ok ==> final(self).active_count == old(self).active_count + 1 && final(ws)@ == put(
                old(ws)@,
                slot_at(old(self).cap as nat, old(self).cur as nat, old(self).active_count as nat),
                ((pc + 1) as i32, count, 0),
            ),
            r is Err ==> final(self).active_count == old(self).active_count && final(ws)@ == old(
                ws,
            )@,
            forall|from: int|
                0 <= from <= old(self).active_count ==> #[trigger] final(self).wa(final(ws)@, from)
                    == old(self).wa(old(ws)@, from),
            final(self).wn(final(ws)@) == old(self).wn(old(ws)@),
    {
        self.add_active_raw(ws, enc(pc)?, count, 0)
    }

    /// Upstream's `ADD_NEW`/`ADD_NEW_DATA` with a raw offset.
    #[inline(always)]
    fn add_new_raw(&mut self, ws: &mut [i32], off: i32, count: i32, data: i32) -> (r: Result<
        (),
        i32,
    >)
        requires
            old(self).fits(old(ws)@.len()),
        ensures
            final(self).fits(final(ws)@.len()),
            final(ws)@.len() == old(ws)@.len(),
            final(self).keeps(old(self)),
            final(self).active_count == old(self).active_count,
            r is Ok ==> final(self).new_count == old(self).new_count + 1 && final(ws)@ == put(
                old(ws)@,
                slot_at(old(self).cap as nat, (1 - old(self).cur) as nat, old(self).new_count as nat),
                (off, count, data),
            ),
            r is Err ==> final(self).new_count == old(self).new_count && final(ws)@ == old(ws)@,
            r is Ok ==> final(self).wn(final(ws)@) == old(self).wn(old(ws)@) + wt((off, count, data)),
            r is Err ==> final(self).wn(final(ws)@) == old(self).wn(old(ws)@),
            forall|from: int|
                0 <= from ==> #[trigger] final(self).wa(final(ws)@, from) == old(self).wa(
                    old(ws)@,
                    from,
                ),
    {
        if self.new_count >= self.cap {
            return Err(codes::ERROR_DFA_WSSIZE);
        }
        let ghost ws0 = ws@;
        self.set(ws, 1 - self.cur, self.new_count, (off, count, data))?;
        self.new_count += 1;
        proof {
            let cap = self.cap as nat;
            let cur = self.cur as nat;
            let w = (1 - cur) as nat;
            let nc = old(self).new_count as nat;
            let st = (off, count, data);
            old(self).lemma_slot_in(ws0.len() as usize, w, nc);
            lemma_wait_push(ws@, cap, w, 0, nc as int);
            lemma_wait_put(ws0, cap, w, nc, st, w, 0, nc as int);
            lemma_put_read(ws0, cap, w, nc, st);
            assert forall|from: int| 0 <= from implies #[trigger] self.wa(ws@, from) == old(self).wa(
                ws0,
                from,
            ) by {
                if from < self.active_count {
                    lemma_wait_put(ws0, cap, w, nc, st, cur, from, self.active_count as int);
                }
            }
        }
        Ok(())
    }

    #[inline(always)]
    fn add_new(&mut self, ws: &mut [i32], pc: u32, count: i32) -> (r: Result<(), i32>)
        requires
            old(self).fits(old(ws)@.len()),
        ensures
            final(self).fits(final(ws)@.len()),
            final(ws)@.len() == old(ws)@.len(),
            final(self).keeps(old(self)),
            final(self).active_count == old(self).active_count,
            r is Ok ==> final(self).new_count == old(self).new_count + 1 && final(ws)@ == put(
                old(ws)@,
                slot_at(old(self).cap as nat, (1 - old(self).cur) as nat, old(self).new_count as nat),
                ((pc + 1) as i32, count, 0),
            ),
            r is Err ==> final(self).new_count == old(self).new_count && final(ws)@ == old(ws)@,
    {
        self.add_new_raw(ws, enc(pc)?, count, 0)
    }

    /// A state for `pc` that waits `skip` more characters (a negative
    /// `skip` is upstream's quirk for an empty possessive repeat: it waits
    /// one character).
    #[inline(always)]
    fn add_new_skip(&mut self, ws: &mut [i32], pc: u32, count: i32, skip: i64) -> (r: Result<
        (),
        i32,
    >)
        requires
            old(self).fits(old(ws)@.len()),
        ensures
            final(self).fits(final(ws)@.len()),
            final(ws)@.len() == old(ws)@.len(),
            final(self).keeps(old(self)),
            final(self).active_count == old(self).active_count,
            r is Ok ==> final(self).new_count == old(self).new_count + 1 && final(ws)@ == put(
                old(ws)@,
                slot_at(old(self).cap as nat, (1 - old(self).cur) as nat, old(self).new_count as nat),
                (-((pc + 1) as int) as i32, count, skip as i32),
            ),
            r is Err ==> final(self).new_count == old(self).new_count && final(ws)@ == old(ws)@,
    {
        let skip = i32::try_from(skip).map_err(|_| INTERNAL)?;
        self.add_new_raw(ws, -enc(pc)?, count, skip)
    }

    /// Drops the state added last to the active list (upstream's "remove
    /// non-match possibility" for possessive repeats).
    #[inline]
    fn drop_last_active(&mut self) -> (r: Result<(), i32>)
        ensures
            final(self).keeps(old(self)),
            final(self).new_count == old(self).new_count,
            r is Ok ==> final(self).active_count + 1 == old(self).active_count,
            r is Err ==> final(self).active_count == old(self).active_count,
    {
        self.active_count = self.active_count.checked_sub(1).ok_or(INTERNAL)?;
        Ok(())
    }

    // ---- frame start and steps ----

    /// The start of `internal_dfa_match`: the limits, the workspace
    /// layout, and the first states (each alternative, stepped back for a
    /// lookbehind, or the saved states for `PCRE2_DFA_RESTART`).
    fn init<U: CodeUnit>(&mut self, ws: &mut [i32], ovec: &mut [usize], cx: &mut Ctx<'_, U>) -> (r: Result<(), i32>)
        requires
            old(self).ok(old(ws)@.len(), old(cx).text.s@.len()),
            old(self).phase == Phase::Start,
            old(cx).inv(),
        ensures
            final(ovec)@ == old(ovec)@,
            r is Ok ==> final(self).offsetcount == 2 * (old(ovec)@.len() / 2) && final(self).match_count
                < 0,
            final(ws)@.len() == old(ws)@.len(),
            final(cx).inv(),
            final(cx).same(old(cx)),
            final(cx).calls_left() < old(cx).calls_left() || r is Err,
            r is Ok ==> final(self).fits(final(ws)@.len()) && final(self).at_text(
                final(cx).text.s@.len(),
            ),
            r is Ok ==> final(self).phase == Phase::Start && final(self).i == 0 && final(self).active_count == 0,
            r is Ok ==> final(self).pending is None && final(self).result == old(self).result,
            final(ovec)@.len() == old(ovec)@.len(),
            final(cx).blocks@ == old(cx).blocks@,
            final(self).rws == old(self).rws,
    {
        if cx.match_calls >= cx.match_limit {
            return Err(codes::ERROR_MATCHLIMIT);
        }
        cx.match_calls += 1;
        if self.rlevel > cx.depth_limit {
            return Err(codes::ERROR_DEPTHLIMIT);
        }
        self.rlevel = self.rlevel.checked_add(1).ok_or(INTERNAL)?;
        let words = ws.len().min(i32::MAX as usize).saturating_sub(2);
        let pair = 2 * INTS_PER_STATE;
        proof {
            assert(words % pair <= words) by (nonlinear_arith)
                requires
                    pair == 6,
            ;
            assert(6 * ((words - words % pair) as int / pair as int) <= words) by (nonlinear_arith)
                requires
                    pair == 6,
                    words % pair <= words,
            ;
        }
        self.cap = (words - words % pair) / pair;
        self.offsetcount = ovec.len() & !1;
        proof {
            let l = ovec.len();
            assert(l & !1usize == 2 * (l / 2)) by (bit_vector);
        }
        self.cur = 0;
        self.new_count = 0;
        self.match_count = codes::ERROR_NOMATCH;
        let prog = cx.prog;
        let (kind, list, _) = prog.bra(self.start_pc)?;
        // A nested match that starts at an unsupported construct fails at
        // its first step.
        if let BraKind::Unsupported(code) = kind {
            return Err(code);
        }
        if let BraKind::Assert { behind: true, .. } = kind {
            let mut max_back = 0u32;
            let mut k: usize = 0;
            while k < list.len()
                invariant
                    self.fits(ws@.len()),
                decreases list.len() - k,
            {
                // An OP_VREVERSE branch adds the body's shortest length
                // in upstream's code, which is no more than a fixed
                // branch's (each is that length) and so changes nothing
                // the caller sees before its error: it adds none here.
                let back = if list[k].back == 0 {
                    ZERO_LENGTH_BACK
                } else if list[k].back == VARIABLE_BACK {
                    0
                } else {
                    list[k].back
                };
                if back > max_back {
                    max_back = back;
                }
                k += 1;
            }
            let max_back = usize::try_from(max_back).map_err(|_| INTERNAL)?;
            let text = cx.text;
            let mut cs = self.current_subject;
            let mut gone = 0usize;
            if text.utf {
                while gone < max_back && cs > 0
                    invariant
                        cs <= self.current_subject,
                        gone <= max_back,
                    decreases cs,
                {
                    cs = text.back_across(cs - 1, 0);
                    gone += 1;
                }
            } else {
                gone = cs.min(max_back);
                cs -= gone;
            }
            if cs < cx.start_used {
                cx.start_used = cs;
            }
            self.current_subject = cs;
            let ghost ws0 = ws@;
            let ghost f0 = *self;
            let mut k: usize = 0;
            while k < list.len()
                invariant
                    self.fits(ws@.len()),
                    ws@.len() == ws0.len(),
                    self.keeps(&f0),
                    self.active_count == f0.active_count,
                decreases list.len() - k,
            {
                let a = list[k];
                // An OP_VREVERSE branch starts where the lookbehind is, and
                // fails there (its first op is `Unsupported`).
                let back = if a.back == VARIABLE_BACK {
                    0
                } else {
                    a.back
                };
                let back = usize::try_from(back).map_err(|_| INTERNAL)?;
                if back <= gone {
                    let skip = i32::try_from(gone - back).map_err(|_| INTERNAL)?;
                    self.add_new_raw(ws, -enc(a.pc)?, 0, skip)?;
                }
                k += 1;
            }
        } else if self.rlevel == 1 && cx.moptions & super::DFA_RESTART != 0 {
            // The saved states, already checked by the driver.
            let count = usize::try_from(ws.get(1).copied().unwrap_or(0)).unwrap_or(0);
            if count > self.cap {
                return Err(codes::ERROR_DFA_BADRESTART);
            }
            if ws.first().copied().unwrap_or(0) == 0 {
                let ghost ws0 = ws@;
                let mut k: usize = 0;
                while k < count
                    invariant
                        ws@.len() == ws0.len(),
                    decreases count - k,
                {
                    let st = self.get(ws, 0, k)?;
                    self.set(ws, 1, k, st)?;
                    k += 1;
                }
            }
            self.new_count = count;
        } else {
            let ghost ws0 = ws@;
            let ghost f0 = *self;
            let mut k: usize = 0;
            while k < list.len()
                invariant
                    self.fits(ws@.len()),
                    ws@.len() == ws0.len(),
                    self.keeps(&f0),
                    self.active_count == f0.active_count,
                decreases list.len() - k,
            {
                self.add_new(ws, list[k].pc, 0)?;
                k += 1;
            }
        }
        *ws.first_mut().ok_or(INTERNAL)? = 0;
        self.ptr = self.current_subject;
        Ok(())
    }

    fn begin_step<U: CodeUnit>(&mut self, ws: &mut [i32], cx: &mut Ctx<'_, U>)
        requires
            old(self).ok(old(ws)@.len(), old(cx).text.s@.len()),
            old(self).phase == Phase::StepBegin,
            old(cx).inv(),
        ensures
            final(self).same_matches(old(self)),
            final(self).kept(final(ws)@, old(ws)@, final(cx), old(cx)),
            final(self).ptr == old(self).ptr,
            final(self).cap == old(self).cap,
            final(self).cur == 1 - old(self).cur,
            final(self).i == 0,
            final(self).active_count == old(self).new_count,
            final(self).new_count == 0,
            final(self).phase == old(self).phase,
            final(self).pending == old(self).pending,
            final(self).result == old(self).result,
            final(self).clen == 0 ==> final(self).ptr >= final(cx).text.s@.len(),
            final(self).ptr + final(self).clen <= final(cx).text.s@.len(),
            forall|k: int| 2 <= k < old(ws)@.len() ==> final(ws)@[k] == old(ws)@[k],
            final(cx).blocks@ == old(cx).blocks@,
            final(self).rws == old(self).rws,
    {
        if self.ptr > cx.last_used {
            cx.last_used = self.ptr;
        }
        proof {
            let c = self.cur;
            assert(c ^ 1 == 1 - c) by (bit_vector)
                requires
                    c <= 1,
            ;
        }
        self.cur ^= 1;
        self.active_count = self.new_count;
        self.new_count = 0;
        if let Some(w) = ws.first_mut() {
            *w ^= 1;
        }
        let count = i32::try_from(self.active_count).unwrap_or(i32::MAX);
        if let Some(w) = ws.get_mut(1) {
            *w = count;
        }
        let (c, clen) = cx.text.char_at(self.ptr);
        self.c = c;
        self.clen = clen;
        self.could_continue = self.reset_could_continue;
        self.reset_could_continue = false;
        self.partial_newline = false;
        self.i = 0;
    }

    /// No state survives this character: decide on a partial match.
    fn end_partial<U: CodeUnit>(&mut self, cx: &Ctx<'_, U>)
        ensures
            final(self).match_count == old(self).match_count || final(self).match_count == codes::ERROR_PARTIAL,
            *final(self) == (Frame { match_count: final(self).match_count, ..*old(self) }),
    {
        let f = self;
        if f.could_continue
            && (cx.hard() || (cx.moptions & PARTIAL_SOFT != 0 && f.match_count < 0))
            && (f.partial_newline
                || (f.ptr >= cx.text.len() && (f.ptr > cx.start_used || cx.allow_empty_partial)))
        {
            f.match_count = codes::ERROR_PARTIAL;
        }
    }

    // ---- one state ----

    fn process<U: CodeUnit>(&mut self, ws: &mut [i32], ovec: &mut [usize], cx: &mut Ctx<'_, U>) -> (r: Result<
        Flow,
        i32,
    >)
        requires
            old(self).ok(old(ws)@.len(), old(cx).text.s@.len()),
            old(self).phase == Phase::Scan,
            old(self).i < old(self).active_count,
            old(self).pending is None,
            old(cx).inv(),
            old(cx).rws_ok(old(self).hold()),
        ensures
            final(ovec)@.len() == old(ovec)@.len(),
            r is Ok && old(self).ov_ok(old(ovec)@, old(cx).text.s@.len()) ==> final(self).ov_ok(
                final(ovec)@,
                old(cx).text.s@.len(),
            ),
            r matches Ok(Flow::Return(rc)) ==> (rc >= 0 ==> rc == final(self).match_count),
            final(self).kept(final(ws)@, old(ws)@, final(cx), old(cx)),
            final(self).pos_same(old(self)),
            final(ovec)@.len() == old(ovec)@.len(),
            r is Ok ==> final(cx).rws_step(final(self).hold(), old(cx).blocks_view(), old(self).hold()),
            r matches Ok(Flow::Call(c)) ==> final(self).held() == NESTED_WS + OVEC_UNIT * c.ovec
                && c.rws == final(self).block(),
            final(self).i < final(self).active_count || !(r matches Ok(Flow::Next)),
            (r matches Ok(f) && !(f is Call)) ==> final(self).pending is None,
            r matches Ok(Flow::Stay) ==> false,
            r matches Ok(Flow::Call(_)) ==> final(self).pending is Some,
            r matches Ok(Flow::Call(c)) ==> c.ptr <= final(cx).text.s@.len(),
            final(self).result == old(self).result,
            (old(self).clen == 0 && r matches Ok(Flow::Next)) ==> final(self).new_count + final(self).wn(final(ws)@)
                + final(self).wa(final(ws)@, old(self).i + 1) <= old(self).new_count + old(self).wn(
                old(ws)@,
            ) + old(self).wa(old(ws)@, old(self).i as int),
    {
        let i = self.i;
        let cur = self.cur;
        let ghost ws0 = ws@;
        let (mut off, count, data) = self.get(ws, cur, i)?;
        proof {
            // The sum from `i` is this state's wait and the rest.
            assert(old(self).wa(ws0, i as int) == wt((off, count, data)) + old(self).wa(
                ws0,
                i + 1,
            ));
        }
        if off < 0 {
            if data > 0 {
                self.add_new_raw(ws, off, count, data - 1)?;
                proof {
                    assert(self.wa(ws@, i + 1) == old(self).wa(ws0, i + 1));
                    assert(self.wn(ws@) == old(self).wn(ws0) + wt((off, count, (data - 1) as i32)));
                }
                if self.could_continue {
                    self.reset_could_continue = true;
                }
                return Ok(Flow::Next);
            }
            off = off.checked_neg().ok_or(INTERNAL)?;
            self.set(ws, cur, i, (off, count, data))?;
            proof {
                let cap = self.cap as nat;
                self.lemma_slot_in(ws0.len() as usize, cur as nat, i as nat);
                lemma_wait_put(
                    ws0,
                    cap,
                    cur as nat,
                    i as nat,
                    (off, count, data),
                    cur as nat,
                    i + 1,
                    self.active_count as int,
                );
                lemma_wait_put(
                    ws0,
                    cap,
                    cur as nat,
                    i as nat,
                    (off, count, data),
                    (1 - cur) as nat,
                    0,
                    self.new_count as int,
                );
            }
        }
        let ghost ws1 = ws@;
        let mut j: usize = 0;
        while j < i
            invariant
                ws@ == ws1,
            decreases i - j,
        {
            let (o, c, _) = self.get(ws, cur, j)?;
            if o == off && c == count {
                return Ok(Flow::Next);
            }
            j += 1;
        }
        let pc = u32::try_from(off.checked_sub(1).ok_or(INTERNAL)?).map_err(|_| INTERNAL)?;
        let op = cx.prog.op(pc)?;
        if self.clen == 0 && inspects(op) {
            self.could_continue = true;
        }
        self.op(ws, ovec, cx, pc, op, count)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn op<U: CodeUnit>(
        &mut self,
        ws: &mut [i32],
        ovec: &mut [usize],
        cx: &mut Ctx<'_, U>,
        pc: u32,
        op: Op,
        count: i32,
    ) -> (r: Result<Flow, i32>)
        requires
            old(self).ok(old(ws)@.len(), old(cx).text.s@.len()),
            old(self).phase == Phase::Scan,
            old(self).i < old(self).active_count,
            old(self).pending is None,
            old(cx).inv(),
            old(cx).rws_ok(old(self).hold()),
        ensures
            final(ovec)@.len() == old(ovec)@.len(),
            r is Ok && old(self).ov_ok(old(ovec)@, old(cx).text.s@.len()) ==> final(self).ov_ok(
                final(ovec)@,
                old(cx).text.s@.len(),
            ),
            r matches Ok(Flow::Return(rc)) ==> (rc >= 0 ==> rc == final(self).match_count),
            final(self).kept(final(ws)@, old(ws)@, final(cx), old(cx)),
            final(self).pos_same(old(self)),
            final(ovec)@.len() == old(ovec)@.len(),
            r is Ok ==> final(cx).rws_step(final(self).hold(), old(cx).blocks_view(), old(self).hold()),
            r matches Ok(Flow::Call(c)) ==> final(self).held() == NESTED_WS + OVEC_UNIT * c.ovec
                && c.rws == final(self).block(),
            final(self).i < final(self).active_count || !(r matches Ok(Flow::Next)),
            (r matches Ok(f) && !(f is Call)) ==> final(self).pending is None,
            r matches Ok(Flow::Stay) ==> false,
            r matches Ok(Flow::Call(_)) ==> final(self).pending is Some,
            r matches Ok(Flow::Call(c)) ==> c.ptr <= final(cx).text.s@.len(),
            final(self).result == old(self).result,
            (old(self).clen == 0 && r matches Ok(Flow::Next)) ==> final(self).still(
                final(ws)@,
                old(self),
                old(ws)@,
            ),
    {
        let ptr = self.ptr;
        let len = cx.text.len();
        let notbol = cx.moptions & NOTBOL != 0;
        match op {
            Op::Ket { repeat, bra } => {
                if pc != self.end_pc {
                    self.add_active(ws, next_pc(pc)?, 0)?;
                    if repeat {
                        self.add_active(ws, bra, 0)?;
                    }
                } else if let Some(rc) = self.record_match(ovec, cx.moptions, cx.start_offset, Ghost(cx.text.s@.len()))? {
                    return Ok(Flow::Return(rc));
                }
            }
            Op::Alt { ket } => self.add_active(ws, ket, 0)?,
            Op::Bra { kind, .. } => match kind {
                BraKind::Plain => {
                    let prog = cx.prog;
                    let (_, alts, _) = prog.bra(pc)?;
                    let ghost ws0 = ws@;
                    let ghost f0 = *self;
                    let mut k: usize = 0;
                    while k < alts.len()
                        invariant
                            self.fits(ws@.len()),
                            ws@.len() == ws0.len(),
                            self.keeps(&f0),
                            self.new_count == f0.new_count,
                            self.active_count >= f0.active_count,
                            old(self).clen == 0 ==> self.still(ws@, old(self), old(ws)@),
                        decreases alts.len() - k,
                    {
                        self.add_active(ws, alts[k].pc, 0)?;
                        k += 1;
                    }
                }
                BraKind::Unsupported(code) => return Err(code),
                BraKind::Once => {
                    return self.call(cx, pc, ptr, ptr, OVEC_OTHER, Pending::Once { bra: pc });
                }
                BraKind::Assert { negated, .. } => {
                    let (_, _, ket) = cx.prog.bra(pc)?;
                    let pending = Pending::Assert {
                        next: next_pc(ket)?,
                        success: !negated,
                    };
                    return self.call(cx, pc, ptr, ptr, OVEC_OTHER, pending);
                }
                BraKind::Pos { zero } => {
                    let pending = Pending::Pos {
                        bra: pc,
                        zero,
                        matched: 0,
                        local: ptr,
                    };
                    return self.call(cx, pc, ptr, ptr, OVEC_OTHER, pending);
                }
            },
            Op::BraZero { skip } => {
                self.add_active(ws, next_pc(pc)?, 0)?;
                self.add_active(ws, skip, 0)?;
            }
            Op::SkipZero { skip } => self.add_active(ws, skip, 0)?,
            Op::Item {
                item,
                min,
                max,
                possessive,
            } => self.item(ws, cx, pc, item, min, max, possessive, count)?,
            Op::Assert(a) => {
                let next = next_pc(pc)?;
                let text = cx.text;
                let hard = cx.hard();
                let noteol = cx.moptions & NOTEOL != 0;
                let clen = self.clen;
                let c = self.c;
                let final_newline = || -> (r: bool)
                    {
                        match text.newline_at(ptr) {
                            Some(n) => ptr + n == len,
                            None => false,
                        }
                    };
                match a {
                    Assert::Circ => {
                        if ptr == 0 && !notbol {
                            self.add_active(ws, next, 0)?;
                        }
                    }
                    Assert::CircM { alt_circumflex } => {
                        if (ptr == 0 && !notbol)
                            || ((ptr != len || alt_circumflex) && text.was_newline(ptr))
                        {
                            self.add_active(ws, next, 0)?;
                        }
                    }
                    Assert::Eod => {
                        if ptr >= len {
                            if hard {
                                return Ok(Flow::Return(codes::ERROR_PARTIAL));
                            }
                            self.add_active(ws, next, 0)?;
                        }
                    }
                    Assert::Sod => {
                        if ptr == 0 {
                            self.add_active(ws, next, 0)?;
                        }
                    }
                    Assert::Som => {
                        if ptr == self.start_offset {
                            self.add_active(ws, next, 0)?;
                        }
                    }
                    Assert::Eodn => {
                        if clen == 0 || final_newline() {
                            if hard {
                                return Ok(Flow::Return(codes::ERROR_PARTIAL));
                            }
                            self.add_active(ws, next, 0)?;
                        }
                    }
                    Assert::Doll | Assert::DollM => {
                        let multi = a == Assert::DollM;
                        if !noteol {
                            let at_newline = if multi {
                                text.newline_at(ptr).is_some()
                            } else {
                                final_newline()
                            };
                            if clen == 0 && hard {
                                self.could_continue = true;
                            } else if clen == 0 || (!cx.dollar_endonly && at_newline) {
                                self.add_active(ws, next, 0)?;
                            } else if ptr + 1 >= len && cx.partial() && text.is_crlf_first(c) {
                                if hard {
                                    self.reset_could_continue = true;
                                    self.add_new_skip(ws, next, 0, 1)?;
                                } else {
                                    self.could_continue = true;
                                    self.partial_newline = true;
                                }
                            }
                        } else if multi && text.newline_at(ptr).is_some() {
                            self.add_active(ws, next, 0)?;
                        }
                    }
                    Assert::WordBoundary { negated, ucp } => {
                        let tables = cx.tables;
                        let left = if ptr > 0 {
                            let temp = ptr - 1;
                            if temp < cx.start_used {
                                cx.start_used = temp;
                            }
                            text.char_before(ptr)
                                .is_some_and(|d| chars::is_word(d, ucp, tables))
                        } else {
                            false
                        };
                        let right = if clen > 0 {
                            if ptr >= cx.last_used {
                                cx.last_used = text.across(ptr + 1);
                            }
                            c.is_some_and(|c| chars::is_word(c, ucp, tables))
                        } else {
                            false
                        };
                        if (left == right) == negated {
                            self.add_active(ws, next, 0)?;
                        }
                    }
                }
            }
            Op::Cond {
                cond,
                callout,
                yes,
                no,
            } => {
                if let Some(co) = callout {
                    let rrc = self.callout(ovec, cx, co)?;
                    if rrc < 0 {
                        return Ok(Flow::Return(rrc));
                    }
                    if rrc > 0 {
                        return Ok(Flow::Next);
                    }
                }
                match cond {
                    CondKind::Unsupported(code) => return Err(code),
                    CondKind::False => self.add_active(ws, no, 0)?,
                    CondKind::True => self.add_active(ws, yes, 0)?,
                    CondKind::RecursionAny => {
                        let target = if cx.recursions.is_empty() { no } else { yes };
                        self.add_active(ws, target, 0)?;
                    }
                    CondKind::Assert { success } => {
                        let pending = Pending::Cond { yes, no, success };
                        return self.call(cx, next_pc(pc)?, ptr, ptr, OVEC_OTHER, pending);
                    }
                }
            }
            Op::Recurse { group } => {
                let g = usize::try_from(group).map_err(|_| INTERNAL)?;
                let bra = *cx.prog.groups.get(g).ok_or(INTERNAL)?;
                // Upstream finds the workspace before it checks for a loop.
                let flow = self.call(
                    cx,
                    bra,
                    ptr,
                    ptr,
                    OVEC_RECURSE,
                    Pending::Recurse { next: next_pc(pc)? },
                )?;
                let last_used = cx.last_used;
                if cx
                    .recursions
                    .iter()
                    .any(|r| r.group == group && r.ptr == ptr && r.last_used == last_used)
                {
                    return Err(codes::ERROR_RECURSELOOP);
                }
                budget::reserve_one(&mut cx.recursions)?;
                budget::push_within(&mut cx.recursions, Recursion { group, ptr, last_used });
                return Ok(flow);
            }
            Op::Callout(co) => {
                let rrc = self.callout(ovec, cx, co)?;
                if rrc < 0 {
                    return Ok(Flow::Return(rrc));
                }
                if rrc == 0 {
                    self.add_active(ws, next_pc(pc)?, 0)?;
                }
            }
            Op::Fail => {}
            Op::Unsupported(code) => return Err(code),
        }
        Ok(Flow::Next)
    }

    /// Reaching the end of the (sub)pattern: record the match, longest
    /// first. Returns the frame's result under `PCRE2_DFA_SHORTEST`.
    /// `moptions` and `start_offset` are the match's ([`Ctx`]), and `len`
    /// is the subject's length.
    // Its own prover, and the match's fields rather than its `Ctx`: its
    // query cost moved with unrelated changes elsewhere in the crate
    // (27-69% of its rlimit) while it shared the module's and the `Ctx`.
    // Inlined into `Frame::run`, as it was when it took the `Ctx`.
    #[verifier::spinoff_prover]
    #[inline(always)]
    fn record_match(&mut self, ovec: &mut [usize], moptions: u32, start_offset: usize, Ghost(len): Ghost<nat>) -> (r:
        Result<Option<i32>, i32>)
        ensures
            final(ovec)@.len() == old(ovec)@.len(),
            r is Ok && old(self).at_text(len) && old(self).phase != Phase::Start && old(self).ov_ok(old(ovec)@, len)
                ==> final(self).ov_ok(final(ovec)@, len),
            r matches Ok(Some(rc)) ==> rc == final(self).match_count,
            *final(self) == (Frame { match_count: final(self).match_count, ..*old(self) }),
    {
        let f = self;
        let allowed = f.ptr > f.current_subject
            || (moptions & NOTEMPTY == 0
                && (moptions & NOTEMPTY_ATSTART == 0 || f.current_subject > start_offset));
        if !allowed {
            return Ok(None);
        }
        let oc = f.offsetcount;
        if f.match_count < 0 {
            f.match_count = if oc >= 2 { 1 } else { 0 };
        } else if f.match_count > 0 {
            f.match_count = f.match_count.checked_add(1).ok_or(INTERNAL)?;
            let need = usize::try_from(f.match_count).map_err(|_| INTERNAL)?;
            if need.saturating_mul(2) > oc {
                f.match_count = 0;
            }
        }
        let used = if f.match_count == 0 {
            oc
        } else {
            usize::try_from(f.match_count)
                .map_err(|_| INTERNAL)?
                .saturating_mul(2)
        };
        if let Some(count) = used.checked_sub(2) {
            if count > 0 {
                if count + 2 > ovec.len() {
                    return Err(INTERNAL);
                }
                ovec.copy_within(0..count, 2);
            }
        }
        if oc >= 2 {
            let o = ovec.get_mut(0..2).ok_or(INTERNAL)?;
            o[0] = f.current_subject;
            o[1] = f.ptr;
        }
        if moptions & DFA_SHORTEST != 0 {
            return Ok(Some(f.match_count));
        }
        Ok(None)
    }

    /// One character item, repeated `min..=max` times; `count` have
    /// matched so far.
    #[allow(clippy::too_many_arguments)]
    fn item<U: CodeUnit>(
        &mut self,
        ws: &mut [i32],
        cx: &mut Ctx<'_, U>,
        pc: u32,
        item: Item,
        min: u32,
        max: u32,
        possessive: bool,
        count: i32,
    ) -> (r: Result<(), i32>)
        requires
            old(self).ok(old(ws)@.len(), old(cx).text.s@.len()),
            old(self).phase == Phase::Scan,
            old(self).i < old(self).active_count,
            old(cx).inv(),
        ensures
            final(self).same_matches(old(self)),
            final(self).kept(final(ws)@, old(ws)@, final(cx), old(cx)),
            final(self).pos_same(old(self)),
            final(self).pending == old(self).pending,
            final(self).active_count >= old(self).active_count,
            old(self).clen == 0 && r is Ok ==> final(self).still(final(ws)@, old(self), old(ws)@),
            final(cx).blocks@ == old(cx).blocks@,
            final(self).rws == old(self).rws,
    {
        let next = next_pc(pc)?;
        let count_u = u32::try_from(count).map_err(|_| INTERNAL)?;
        // Upstream's partial-matching flags for `\R` and `\X` depend on
        // which of its opcodes holds this state: the single item (`x` or
        // the first of `x{1,m}`), or `{n}` and `{n,m}` counting
        // (`OP_TYPEEXACT`, `OP_TYPEUPTO`), but not `*`, `+` or `?`.
        // Upstream compiles `x{n,n+1}` for `n >= 2` as an EXACT of `n`
        // followed by a `?` (pcre2_compile.c), so its last copy is a `?`'s
        // (#2042).
        let single_op = max != UNBOUNDED && min == 1 && count_u == 0;
        let counted_op = if max == UNBOUNDED {
            min >= 2 && count_u < min
        } else if count_u >= min && max > min && max - min == 1 {
            min == 1
        } else {
            !(min == 0 && max == 1)
        };
        let exit_added = count_u >= min;
        if exit_added {
            self.add_active(ws, next, 0)?;
        }
        if self.clen == 0 {
            return Ok(());
        }
        let Some(extra) = self.test(cx, item, single_op, counted_op)? else {
            return Ok(());
        };
        if possessive && exit_added {
            self.drop_last_active()?;
        }
        let ncount = count_u.saturating_add(1);
        // Past its minimum an unbounded repeat's count no longer matters;
        // keeping it there lets the duplicate check merge the states.
        let (target, tcount) = if max == UNBOUNDED {
            (pc, ncount.min(min))
        } else if ncount >= max {
            (next, 0)
        } else {
            (pc, ncount)
        };
        let tcount = i32::try_from(tcount).map_err(|_| INTERNAL)?;
        if extra > 0 {
            self.add_new_skip(
                ws,
                target,
                tcount,
                i64::try_from(extra).map_err(|_| INTERNAL)?,
            )
        } else {
            self.add_new(ws, target, tcount)
        }
    }

    /// Tests the current character against `item`: `None` for no match,
    /// else how many more characters the item consumed (CRLF for `\R`, a
    /// grapheme cluster for `\X`). Also sets upstream's partial-matching
    /// flags for `.`, for `\R` as a single item (`single_op`) and for `\X`
    /// single or counted (`counted_op`) at the end.
    fn test<U: CodeUnit>(
        &mut self,
        cx: &mut Ctx<'_, U>,
        item: Item,
        single_op: bool,
        counted_op: bool,
    ) -> (r: Result<Option<usize>, i32>)
        requires
            old(self).at_text(old(cx).text.s@.len()),
            old(self).phase == Phase::Scan,
            old(self).clen > 0,
            old(cx).inv(),
        ensures
            *final(self) == (Frame {
                could_continue: final(self).could_continue,
                reset_could_continue: final(self).reset_could_continue,
                partial_newline: final(self).partial_newline,
                ..*old(self)
            }),
            // Only `\X`'s Regional_Indicator run changes.
            final(cx).inv(),
            final(cx).same(old(cx)),
            final(cx).calls_left() == old(cx).calls_left(),
            final(cx).blocks@ == old(cx).blocks@,
    {
        let ptr = self.ptr;
        let text = cx.text;
        let len = text.len();
        let c = self.c;
        let hard = cx.hard();
        let yes = |b: bool| if b { Some(0) } else { None };
        Ok(match item {
            Item::Any => {
                if hard && ptr + 1 >= len && text.is_crlf_first(c) {
                    self.could_continue = true;
                    self.partial_newline = true;
                    None
                } else if !single_op && c.is_some_and(|c| c >= 256) {
                    // Upstream's repeated `.` (`OP_TYPESTAR` and friends)
                    // takes any character above 255 without the newline
                    // test, so `.*` crosses U+2028 under NEWLINE_ANY where
                    // a single `.` does not.
                    Some(0)
                } else {
                    yes(text.newline_at(ptr).is_none())
                }
            }
            Item::AllAny => Some(0),
            Item::Char(d) => yes(c == Some(d)),
            Item::Caseless(id) => {
                let Some(c) = c else { return Ok(None) };
                match cx.ir.get(id).map(|n| &n.kind) {
                    Some(NodeKind::CaselessLiteral(cc)) => {
                        yes(cc.c == c || cc.others.binary_search(&c).is_ok())
                    }
                    _ => return Err(INTERNAL),
                }
            }
            Item::Class(id) => {
                let Some(c) = c else { return Ok(None) };
                match cx.ir.get(id).map(|n| &n.kind) {
                    Some(NodeKind::Class(set)) => yes(set.contains(c)),
                    _ => return Err(INTERNAL),
                }
            }
            Item::Prop(p) => {
                let Some(c) = c else { return Ok(None) };
                yes(p.contains(c))
            }
            Item::AnyNewline => {
                let Some(c) = c else { return Ok(None) };
                match c {
                    LF => Some(0),
                    CR => {
                        let next = ptr + self.clen;
                        if next >= len {
                            if single_op && hard {
                                self.reset_could_continue = true;
                            }
                            Some(0)
                        } else if text.unit(next) == Some(LF) {
                            Some(1)
                        } else {
                            Some(0)
                        }
                    }
                    _ if chars::is_bsr_unicode_only(c) => yes(!cx.bsr_anycrlf),
                    _ => None,
                }
            }
            Item::ExtUni => {
                let Some(c) = c else { return Ok(None) };
                let (end, extra) = text.extuni(c, ptr, self.clen, &mut cx.ri);
                if (single_op || counted_op) && end >= len && hard {
                    self.reset_could_continue = true;
                }
                Some(extra)
            }
        })
    }

    fn callout<U: CodeUnit>(&mut self, ovec: &[usize], cx: &mut Ctx<'_, U>, index: u32) -> (r: Result<i32, i32>)
        requires
            old(cx).inv(),
        ensures
            *final(self) == *old(self),
            final(cx).inv(),
            final(cx).same(old(cx)),
            final(cx).calls_left() == old(cx).calls_left(),
            final(cx).text == old(cx).text,
            final(cx).blocks@ == old(cx).blocks@,
    {
        if !hook_present(&cx.callout) {
            return Ok(0);
        }
        let i = usize::try_from(index).map_err(|_| INTERNAL)?;
        let point = cx.prog.callouts.get(i).ok_or(INTERNAL)?;
        Ok(hook_call(&mut cx.callout, point, self.current_subject, self.ptr, ovec))
    }

    // ---- nested matches ----

    /// Suspends this frame for a nested match of the group at `start_pc`,
    /// charging upstream's recursion workspace for it.
    fn call<U: CodeUnit>(
        &mut self,
        cx: &mut Ctx<'_, U>,
        start_pc: u32,
        ptr: usize,
        start_offset: usize,
        ovec: usize,
        pending: Pending,
    ) -> (r: Result<Flow, i32>)
        requires
            old(cx).inv(),
            ovec <= OVEC_RECURSE,
            old(self).pending is None,
            pending matches Pending::Pos { local, .. } ==> old(self).ptr <= local <= old(cx).text.s@.len(),
            old(cx).rws_ok(old(self).hold()),
        ensures
            final(cx).inv(),
            final(cx).same(old(cx)),
            final(cx).calls_left() == old(cx).calls_left(),
            final(cx).text == old(cx).text,
            *final(self) == (Frame { pending: final(self).pending, rws: final(self).rws, ..*old(self) }),
            r is Ok ==> (final(self).pending matches Some((p, _, _)) && p == pending),
            r is Err ==> final(self).pending == old(self).pending,
            r matches Ok(f) ==> f is Call,
            r matches Ok(Flow::Call(c)) ==> c.ptr == ptr && c.ovec == ovec,
            r is Ok ==> final(cx).rws_kept(final(self).hold(), old(cx).blocks_view(), old(self).hold()),
            r matches Ok(Flow::Call(c)) ==> final(self).held() == NESTED_WS + OVEC_UNIT * c.ovec
                && c.rws == final(self).block(),
    {
        proof {
            lemma_units();
            assert(ovec * OVEC_UNIT <= 2000) by (nonlinear_arith)
                requires
                    ovec <= 1000,
                    OVEC_UNIT <= 2,
            ;
        }
        proof {
            reveal(hold_ok);
        }
        let ghost s0 = cx.blocks@;
        let need = NESTED_WS + ovec * OVEC_UNIT;
        proof {
            assert(ovec * OVEC_UNIT == OVEC_UNIT * ovec) by (nonlinear_arith);
        }
        let mut b = self.rws;
        if cx.free_at(b) < need {
            b = cx.more_workspace(b, need)?;
            self.rws = b;
        }
        let ghost s1 = cx.blocks@;
        proof {
            // `\X`'s cache, which `block_mut` keeps.
            assert(cx.text.ri_fits(cx.ri));
        }
        let blk = cx.block_mut(b)?;
        blk.free -= need;
        self.pending = Some((pending, b, need));
        proof {
            assert(cx.blocks@ == s1.update(b as int, Block { free: (s1[b as int].free - need) as usize, ..s1[b as int] }));
            assert forall|j: int| 0 <= j < s0.len() implies {
                &&& (#[trigger] cx.blocks@[j]).size == s0[j].size
                &&& cx.blocks@[j].free + self.held_at(j) == s0[j].free + old(self).held_at(j)
            } by {
                assert(s1[j] == s0[j]);
            }
            assert forall|j: int| s0.len() <= j < cx.blocks@.len() implies (#[trigger] cx.blocks@[j]).free
                + self.held_at(j) == cx.blocks@[j].size - RWS_ANCHOR by {
                assert(s1[j] == s1[j]);
            }
            assert forall|j: int| self.rws < j < cx.blocks@.len() implies (#[trigger] cx.blocks@[j]).free
                == cx.blocks@[j].size - RWS_ANCHOR by {
                assert(s1[j] == s1[j]);
                if j < s0.len() {
                    assert(s1[j] == s0[j]);
                }
            }
            reveal(hold_kept);
            assert(cx.rws_kept(self.hold(), s0, old(self).hold()));
            lemma_sizes_to(s1, cx.blocks@, s1.len() as int);
            assert(blocks_ok(cx.blocks@));
        }
        Ok(Flow::Call(Call {
            start_pc,
            ptr,
            start_offset,
            ovec,
            rws: b,
            rlevel: self.rlevel,
        }))
    }

    /// Finishes the op that asked for a nested match, with its result.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn resume<U: CodeUnit>(
        &mut self,
        ws: &mut [i32],
        cx: &mut Ctx<'_, U>,
        rc: i32,
        offs: &[usize],
    ) -> (r: Result<Flow, i32>)
        requires
            old(self).ok(old(ws)@.len(), old(cx).text.s@.len()),
            old(self).phase == Phase::Scan,
            old(self).i < old(self).active_count,
            old(self).pending is Some,
            old(self).result is None,
            old(cx).inv(),
            old(cx).rws_ok(old(self).hold()),
        ensures
            final(self).same_matches(old(self)),
            r matches Ok(Flow::Return(rc)) ==> rc < 0,
            final(self).kept(final(ws)@, old(ws)@, final(cx), old(cx)),
            final(self).cap == old(self).cap,
            final(self).cur == old(self).cur,
            final(self).phase == old(self).phase,
            final(self).ptr >= old(self).ptr,
            final(self).result == old(self).result,
            r matches Ok(Flow::Next) ==> final(self).i < final(self).active_count,
            r matches Ok(Flow::Stay) ==> final(self).i < final(self).active_count,
            (r matches Ok(f) && !(f is Call)) ==> final(self).pending is None,
            r matches Ok(Flow::Call(_)) ==> final(self).pending is Some,
            r matches Ok(Flow::Call(c)) ==> c.ptr <= final(cx).text.s@.len(),
            final(cx).text == old(cx).text,
            r is Ok ==> final(cx).rws_step(final(self).hold(), old(cx).blocks_view(), old(self).hold()),
            r matches Ok(Flow::Call(c)) ==> final(self).held() == NESTED_WS + OVEC_UNIT * c.ovec
                && c.rws == final(self).block(),
    {
        proof {
            reveal(hold_kept);
            reveal(hold_ok);
        }
        let ghost s0 = cx.blocks@;
        let (pending, b, need) = self.pending.take().ok_or(INTERNAL)?;
        let freed = cx.free_at(b).checked_add(need).ok_or(INTERNAL)?;
        let blk = cx.block_mut(b)?;
        blk.free = freed;
        proof {
            assert forall|j: int| 0 <= j < s0.len() implies {
                &&& (#[trigger] cx.blocks@[j]).size == s0[j].size
                &&& cx.blocks@[j].free + self.held_at(j) == s0[j].free + old(self).held_at(j)
            } by {}
            assert(cx.rws_kept(self.hold(), old(cx).blocks_view(), old(self).hold()));
            assert(cx.rws_ok(self.hold()));
            lemma_sizes_to(s0, cx.blocks@, s0.len() as int);
            assert(blocks_ok(cx.blocks@));
            assert(cx.inv());
        }
        let ghost c1 = *cx;
        let ghost f1 = *self;
        // A nested match starts where the frame stood when it asked for
        // it, or for a possessive repeat where the last iteration ended.
        let origin = match pending {
            Pending::Pos { local, .. } => local,
            _ => self.ptr,
        };
        let len = cx.text.len();
        match pending {
            Pending::Assert { next, success } => {
                if rc < 0 && rc != codes::ERROR_NOMATCH {
                    return Ok(Flow::Return(rc));
                }
                if (rc >= 0) == success {
                    self.add_active(ws, next, 0)?;
                }
            }
            Pending::Cond { yes, no, success } => {
                if rc < 0 && rc != codes::ERROR_NOMATCH {
                    return Ok(Flow::Return(rc));
                }
                let target = if (rc >= 0) == success { yes } else { no };
                self.add_active(ws, target, 0)?;
            }
            Pending::Recurse { next } => {
                cx.recursions.pop();
                if rc == 0 {
                    return Err(codes::ERROR_DFA_RECURSE);
                }
                if rc > 0 {
                    let n = usize::try_from(rc).map_err(|_| INTERNAL)?;
                    let ghost ws0 = ws@;
                    let ghost f0 = *self;
                    let mut k = n;
                    while k > 0
                        invariant
                            self.fits(ws@.len()),
                            ws@.len() == ws0.len(),
                            self.keeps(&f0),
                            self.active_count >= f0.active_count,
                        decreases k,
                    {
                        k -= 1;
                        let (s, e) = pair(offs, k, origin, len)?;
                        let chars = cx.text.chars(s, e);
                        if chars > 0 {
                            let skip = i64::try_from(chars - 1).map_err(|_| INTERNAL)?;
                            self.add_new_skip(ws, next, 0, skip)?;
                        } else {
                            self.add_active(ws, next, 0)?;
                        }
                    }
                } else if rc != codes::ERROR_NOMATCH {
                    return Ok(Flow::Return(rc));
                }
            }
            Pending::Once { bra } => {
                if rc < 0 {
                    if rc != codes::ERROR_NOMATCH {
                        return Ok(Flow::Return(rc));
                    }
                    return Ok(Flow::Next);
                }
                let (s, e) = pair(offs, 0, origin, len)?;
                let (_, _, ket) = cx.prog.bra(bra)?;
                let next = next_pc(ket)?;
                let repeat = match cx.prog.op(ket)? {
                    Op::Ket { repeat: true, .. } => Some(bra),
                    _ => None,
                };
                let units = e - s;
                if units == 0 {
                    self.add_active(ws, next, 0)?;
                } else if self.i + 1 >= self.active_count && self.new_count == 0 {
                    self.ptr = self.ptr.checked_add(units).ok_or(INTERNAL)?;
                    self.clen = 0;
                    self.add_new(ws, next, 0)?;
                    if let Some(r) = repeat {
                        // The repeat state must be the only current one, or
                        // the duplicate check could drop it.
                        self.active_count = 0;
                        self.i = 0;
                        self.add_active(ws, r, 0)?;
                        return Ok(Flow::Stay);
                    }
                } else {
                    let chars = cx.text.chars(s, e);
                    let skip = i64::try_from(chars).map_err(|_| INTERNAL)? - 1;
                    self.add_new_skip(ws, next, 0, skip)?;
                    if let Some(r) = repeat {
                        self.add_new_skip(ws, r, 0, skip)?;
                    }
                }
            }
            Pending::Pos {
                bra,
                zero,
                mut matched,
                mut local,
            } => {
                if rc < 0 && rc != codes::ERROR_NOMATCH {
                    return Ok(Flow::Return(rc));
                }
                if rc >= 0 {
                    let (s, e) = pair(offs, 0, origin, len)?;
                    let units = e - s;
                    if units > 0 {
                        local = local.checked_add(units).ok_or(INTERNAL)?;
                        matched = matched.saturating_add(1);
                        let origin = self.ptr;
                        let pending = Pending::Pos {
                            bra,
                            zero,
                            matched,
                            local,
                        };
                        let ghost c2 = *cx;
                        let ghost f2 = *self;
                        let flow = self.call(cx, bra, local, origin, OVEC_OTHER, pending)?;
                        proof {
                            cx.lemma_rws_trans(self.hold(), &c2, f2.hold(), old(cx).blocks_view(), old(self).hold());
                        }
                        return Ok(flow);
                    }
                }
                if matched > 0 || zero {
                    let (_, _, ket) = cx.prog.bra(bra)?;
                    let next = next_pc(ket)?;
                    if self.i + 1 >= self.active_count && self.new_count == 0 {
                        self.ptr = local;
                        self.clen = 0;
                        self.add_new(ws, next, 0)?;
                    } else {
                        let chars = cx.text.chars(self.ptr, local);
                        let skip = i64::try_from(chars).map_err(|_| INTERNAL)? - 1;
                        self.add_new_skip(ws, next, 0, skip)?;
                    }
                }
            }
        }
        Ok(Flow::Next)
    }
}


/// Whether an op inspects the current character (upstream's `poptable`),
/// which makes reaching it at the end of the subject a reason for a
/// partial match.
fn inspects(op: Op) -> (r: bool)
    ensures
        r <==> (op is Item || op matches Op::Assert(Assert::WordBoundary { .. })),
{
    matches!(
        op,
        Op::Item { .. } | Op::Assert(Assert::WordBoundary { .. })
    )
}

} // verus!
