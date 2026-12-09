//! The linear-time engine (design 4.4, design 6 rule 9).
//!
//! Patterns made only of regular constructs are lowered to a `regex-syntax`
//! `Hir` (`lower.rs`, `class.rs`) and run on `regex-automata`'s meta
//! engine, whose leftmost-first search returns the same match and
//! captures as backtracking for them, in time linear in the subject. The
//! dispatcher (`engine.rs`) asks `Linear::accepts` per call: partial
//! matching, match-time `PCRE2_ENDANCHORED`, `PCRE2_NOTBOL` on a pattern
//! with `^`, `PCRE2_NOTEOL` on one with `$`, the `NOTEMPTY` options on
//! a pattern that can match an empty string, and `PCRE2_NO_UTF_CHECK` on a
//! UTF pattern with a `.` or `\N` the lowering could not make exact on an
//! invalid subject (#298, #330) go to the VM.
//!
//! Compiling the pattern only checks that it lowers, building nothing
//! (`lower::check`), and keeps its IR and tables. The `Hir` and the
//! automaton are built on first use (#343) and cached in the code object
//! (`OnceLock`, so the code stays immutable and `Sync`, and copies that
//! share the `Regex` share them); a build failure (size limits) sends the
//! pattern to the VM. The search caches live in the
//! code object too, in a pool with one cache per thread using the code at
//! once, so a match data used with one pattern after another (PHP's and
//! nginx's) finds each pattern's cache ready (#265). The pattern a match
//! data runs twice in a row gets a cache in the match data instead, which
//! skips the pool's cost on every call (#251, [`Cache`]), and so does a
//! pattern's first search on a match data that has made a call before
//! (PHP's), so such a pattern searched twice builds one cache, not two. Only the pattern's first thread to ask its pool uses it, as
//! its owner, so it takes its cache there without a lock. Every other thread uses a cache
//! of its own for the pattern, from its first call, with any match data
//! (a match data made per call, HAProxy's and Varnish's; `local`). Each
//! such thread keeps up to 4 MiB of caches, and a freed pattern's cache
//! stays in a thread until a pattern new to its set comes. A search that
//! needs only group 0 of a pattern with a dense DFA (`dense.rs`, DN1)
//! takes no cache at all.
//!
//! Limits (design 7): `match_limit` is charged one call per subject
//! position, libpcre2's least per start position, where it resets its
//! count. The search is linear whatever the limit, so a limit of 1 or more
//! never trips; a limit of 0 sends the call to the VM, which trips it, or
//! not, as libpcre2 does (#243). The search's worst case answers to the
//! limits before it runs (#371, [`cost_spec`]): the PikeVM the meta engine
//! falls back to visits up to every NFA state at each position, so a call
//! whose whole worst case passes what the build's default match limit
//! lets one start position cost, and whose worst case at one position
//! passes the match limit, runs on the VM; a large automaton within the
//! match limit first checks the subject for the required code unit, as
//! the VM's driver does. A call whose PikeVM search state (every capture
//! slot for every state) would pass `heap_limit` runs on the VM too,
//! whose heap accounting is upstream's frames, except that a limit of 0
//! trips (`PCRE2_ERROR_HEAPLIMIT`, as upstream's does whatever the subject).
//! A pattern whose PikeVM search state would pass [`PIKEVM_CAP`] whatever
//! the limit runs on the VM: that state grows with the NFA's states times
//! its capture slots, so a large counted repeat in a pattern with many
//! groups would otherwise hold that product for every search.
//! A call whose cache bound ([`memory_bound`], BD1) could pass
//! `heap_limit` runs on the VM before the search: the cache's size
//! depends on what earlier calls on the match data searched, so a check
//! of it would make the result depend on them (#676, #954).
//! `depth_limit` does not apply, but a limit of 0 or 1 sends the call to
//! the VM, whose first attempt trips it before its first item, as libpcre2's
//! does (#1775). A limit error libpcre2 returns for a
//! catastrophic pattern is a real result here (ABI-013).

// Verus does not support let chains, so the verified code here writes them
// as nested `if`s, inside a `match` arm as elsewhere.
#![allow(clippy::collapsible_if, clippy::collapsible_match)]

mod affine;
#[cfg(test)]
mod affine_tests;
#[cfg(test)]
mod bound_tests;
mod class;
mod dense;
#[cfg(test)]
mod depth_tests;
mod lower;
pub mod native;
#[cfg(test)]
mod newline_tests;
mod onepass;
mod onepass_walk;
mod possess;
mod prop_static;
pub(crate) mod provenance;
mod vm_nodes;

use std::panic::{RefUnwindSafe, UnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use cg_pcre2_syntax::ir::{Greed, Ir, Node, NodeId, NodeKind};
use cg_pcre2_syntax::utf;
use regex_automata::nfa::thompson;
use regex_automata::util::captures::Captures;
use regex_automata::util::pool::{Pool, PoolGuard};
use regex_automata::{Anchored, Input, MatchKind, meta};
use regex_syntax::hir::{self, Hir, HirKind};
use vstd::prelude::*;

use crate::budget::Budget;
use crate::codes;
use crate::defaults;
use crate::driver::{PatternFacts, Start, StartOpt, StartScan, suffix};
use crate::engine::LinearPrefilter;
use crate::options::{
    ANCHORED, ENDANCHORED, MatchOptions, NO_JIT, NO_UTF_CHECK, NOTBOL, NOTEMPTY, NOTEMPTY_ATSTART,
    NOTEOL, PARTIAL_HARD, PARTIAL_SOFT, UNSET,
};
use crate::prefilter;
use crate::regex::{FastOut, MatchError, MatchOutcome, MatchStatus, Regex};
use crate::tables::Tables;
use crate::vm::{CodeUnit, Newline};

pub(crate) use lower::Facts;
#[cfg(verus_keep_ghost)]
pub(crate) use lower::reach_facts;
#[cfg(verus_keep_ghost)]
pub(crate) use lower::{first_item, lead_at, lead_kind, lead_only, ucp_word_node};
#[cfg(verus_keep_ghost)]
pub(crate) use lower::{lemma_word_ascii_view, word_ascii, word_char};

/// regex-automata's limit on the automaton for one pattern, in bytes; a
/// pattern over it runs on the VM.
const NFA_SIZE_LIMIT: usize = 10 << 20;

/// The regex-automata release BD1's per-engine premises (S-bd1-1 to
/// S-bd1-6, [`engines_within`]) were reviewed against; `bound_tests`
/// fails when `Cargo.lock` resolves another.
#[cfg(test)]
const REVIEWED_REGEX_AUTOMATA: &str = "0.4.18";

verus! {

/// Each lazy DFA's cache capacity, in bytes: regex-automata's default, set
/// explicitly because [`memory_bound`] relies on it.
const HYBRID_CACHE_CAPACITY: usize = 2_097_152;

/// The most memory a PikeVM search state may hold ([`pikevm_term`]): a
/// pattern whose NFA states times capture slots would pass it runs on the
/// VM ([`Linear::build`]).
const PIKEVM_CAP: usize = 256 << 20;

/// The most lazy DFAs a search state holds caches for ([`memory_bound`]).
const LAZY_DFAS: usize = 3;

/// The bits the backtracker's visited set can hold: its capacity, 256 KiB
/// (the default of the `backtrack::Config` that the meta engine builds it
/// with), in bits, already a whole number of 64-bit blocks.
const VISITED_BITS: usize = 2_097_152;

/// Ids for [`Linear`] values, which tell compiled patterns apart in
/// `Debug` output and in a match data's [`Cache`].
exec static NEXT_ID: AtomicU64 = AtomicU64::new(1);

// The automaton and its search caches (outside `verus!`), opaque
// (verus/theorems/CS4.md, S-s4-20).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExBuilt(Built);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExSlot(Slot);

// The meta engine and its cell (outside `verus!`), opaque
// (verus/theorems/CS4.md, S-s4-20).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExMeta(Meta);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExMetaCell(MetaCell);

// `OnceLock` (std), the automaton's cell, is opaque through engine.rs's
// type specification (EN2's S-s3-12).

/// A pattern eligible for the linear engine. Its `Hir` is lowered with
/// the automaton, on first use (#343): compiling the pattern only checks
/// that it is eligible ([`lower::check`]), and keeps what the lowering
/// needs.
// `repr(C)`: the fields a match call reads lead, the ready word first
// (#1261).
#[repr(C)]
pub(crate) struct Linear {
    /// The one-pass entry's answer for every options word, folded into one
    /// word when the entry is decided ([`Linear::ready`]): the low half a
    /// mask, the high half the masked options a call it takes has.
    /// [`NOT_READY`] until then, and for an entry that takes no call.
    ready: vstd::atomic_ghost::AtomicU64<(), (), AskPred>,
    /// Set by the ask that decided the entry.
    entry_done: OnceLock<()>,
    /// The match options that send a call to the VM ([`refused_options`]).
    refuses: u32,
    /// No call runs here ([`never_runs`]).
    never: bool,
    /// The bytes the lowering's `Hir` takes, as the check counted them
    /// ([`lower::Dry`]), in KiB rounded up (saturating): a call whose
    /// heap limit is below it goes to the VM before the automaton is
    /// built ([`Linear::lower_fits`], #2070).
    lower_kib: u32,
    /// The lowering's facts, but for `peeks_back` and `peeks_ahead`,
    /// which the `Hir` gives ([`Shape`]).
    facts: Facts,
    /// Whether the one-pass entry may take a call ([`Linear::entry_may`]):
    /// unset until native code was made for the table (an `Encoded`,
    /// whose code is proved) by a search or by the call that decides the entry
    /// ([`Linear::ask_entry`]), then 1 for a pattern whose matches all
    /// start at the start offset, 2 for one whose do with
    /// `PCRE2_ANCHORED`, 3 for one that also has native code for its
    /// unanchored search (JF1, any call), and 0 for a pattern the entry
    /// never takes. 4 is an entry opened with no code, for an anchored
    /// pattern whose asks were mostly gate rejects: its gate answers the
    /// calls it rules out, and the first call past it makes the code
    /// (closing the entry, [`ENTRY_CLOSED`], when none is made). 5 and 6
    /// are 3 and 1 whose calls take the fast route first ([`fast_find`]).
    /// 7 is the dense route of a pattern with no groups
    /// ([`Linear::dense_routes`]): its calls take the fast route to the
    /// dense DFA ([`fast_dense`]), and the entry takes none.
    native_entry: OnceLock<u8>,
    /// The mapper `pcre2_jit_compile` gave ([`Linear::jit`]), which the
    /// automaton takes ([`Linear::regex`]).
    jit: OnceLock<native::Jit>,
    /// The table route's decision and counts ([`table_route`]):
    /// [`ROUTE_ON`], [`ROUTE_OFF`], or neither before the pattern's first
    /// capture search; and the answers and declines that decide it
    /// ([`Linear::route_note`]). The C API's path reads it once per capture
    /// search ([`Linear::route_open`]).
    route: FlagCell,
    /// The dense route's state: the searches that waited for the window
    /// ([`WAITED`]) and [`LONG_OFF`].
    dense_cell: FlagCell,
    /// The required code unit and its other case, the VM's
    /// (`driver::StartOpt::req`), kept only where [`Linear::prove_required`]
    /// confirmed it over the VM's program: a costly search starts only
    /// when the subject has it (#371).
    required: Option<(u8, u8)>,
    /// Built on first use; `None` if regex-automata refused it.
    regex: OnceLock<Option<Built>>,
    /// Unique per compiled pattern, never reused (`tests/compile_core.rs`
    /// masks it in its fingerprints).
    id: u64,
    /// The pattern's IR as the check lowered it, before
    /// auto-possessification (the repeats the pass changed are restored).
    ir: Ir,
    /// The IR the check lowered ([`Pending::checked`]), which `facts`
    /// speak of ([`lower::reach_facts`]). Ghost: only the proofs read it.
    #[allow(dead_code)]
    checked: Ghost<Ir>,
    /// The compile context's character tables.
    tables: Tables,
    /// The paths of the VM's program ([`vm_paths`]), where
    /// [`Linear::prove_required`] confirmed the required unit over them
    /// (`vm::starts::req_check`): every path of the program holds the unit,
    /// and a match the VM's attempt reports is a path (SO1's WT1).
    req_path: Ghost<Option<Paths>>,
    /// The VM's start-of-match facts in bytes (`driver::StartOpt`,
    /// [`Linear::set_starts`]).
    starts: StartOpt<u8>,
    /// The newline convention, for the start-of-line rule.
    newline: Newline,
    /// An unanchored search may try start positions ([`find`]): they are
    /// picked (a first code unit, a start of line, a start bitmap), the
    /// pattern is small enough ([`TRIES_MAX_SIZE`]), and neither the
    /// pattern (compiled `PCRE2_ANCHORED`, `\G`, or anchored by the
    /// study) nor `PCRE2_FIRSTLINE`, whose scans the VM stops at the first
    /// newline, rules them out. The `Hir` adds unit dots ([`Shape`]).
    tries: bool,
    /// A one-pass table of the pattern searches with [`onepass::WIDE`]
    /// slots: its groups (with a synthetic one) are more than
    /// [`onepass::SLOTS`] holds. A smaller pattern's search stays at
    /// [`onepass::SLOTS`] ([`exec`]).
    wide: bool,
    /// [`Linear::tries`] but for the pattern's size: its tries run on
    /// its profile ([`Linear::tries_profiled`]).
    tries_big: bool,
    /// The profile's rounds, its failed rounds (from [`TRY_FAIL`]) and its
    /// decision ([`TRY_ON`], [`TRY_OFF`]).
    try_profile: FlagCell,
    /// The parts of the VM's program [`Linear::read_vm`] reads, copied by
    /// [`Linear::set_program`] for a program [`vm_nodes::admits`]: the read
    /// waits for the one-pass table's first build, so a pattern whose table
    /// is never built never pays for it.
    vm_prog: Option<crate::vm::Program<u8>>,
    /// The asks for the one-pass entry after `pcre2_jit_compile`, until
    /// it is decided ([`Linear::ask_entry`]), the gate's rejects among
    /// them, and whether the table's code was made ([`AskCell`]).
    asks: AskCell,
    /// The calls that waited on the VM before the automaton was built
    /// ([`Linear::waits`]), and the asks that did not count while it
    /// waited ([`Linear::asks_waited`]): TIER's window ([`TierCell`]).
    tier: TierCell,
    /// Whether a search that wants groups may take them from the span
    /// ([`CapFlag`]): set when the automaton is built with CAP's state,
    /// cleared when CAP declines the pattern.
    cap: CapFlag,
    /// Set by the pattern's first search that takes a search state
    /// ([`Linear::first_search`], [`take_slot`]).
    first: FlagCell,
    /// [`BUILDING`] while a thread builds a part a search waits for
    /// ([`Linear::claim_builds`]).
    builds: FlagCell,
}

/// [`Linear::builds`]'s bit: a thread is building the automaton, its dense
/// DFA, its meta engine or the one-pass entry's code (#1258).
const BUILDING: u32 = 1;

/// [`Linear::asks`]'s fields: the asks counted ([`ASK_COUNT`] wide), the
/// gate's rejects among them (from [`ASK_REJECT`]), and the entry's flags.
const ASK_COUNT: u32 = 0xfff;
const ASK_REJECT: u32 = 1 << 12;
/// The table's native code was made (`native::native_of`).
const CODE_MADE: u32 = 1 << 30;
/// The window decided to build while the automaton waited on the VM
/// (TIER): [`Linear::ask_entry`] builds after [`ENTRY_WINDOW`] more asks, or
/// once the automaton is built.
const BUILD_DUE: u32 = 1 << 29;
/// An entry opened with no code (kind 4) made none: it takes no call.
const ENTRY_CLOSED: u32 = 1 << 31;
/// The fast route (kind 5, [`fast_find`]) ran the native search and the code
/// gave it back; the pattern's calls go to the entry from then on
/// ([`Linear::fast_off`]).
const FAST_OFF: u32 = 1 << 28;

/// [`Linear::ready`]'s word for an entry that takes no call: a mask of 0
/// with a wanted bit set, which no options word matches.
pub(crate) const NOT_READY: u64 = 1 << 62;

/// [`Linear::ready`]'s word before `pcre2_jit_compile` gave the pattern a
/// mapper (`Regex::native_may_jit`'s `None`): like [`NOT_READY`], no
/// options word matches it. Bit 61 is in no other word (a wanted half is
/// `ANCHORED`, bit 63, or 0, or [`NOT_READY`]'s bit 62, or [`FAST`]'s bit
/// 60), so one bit test tells it from every other.
pub(crate) const NO_MAPPER: u64 = 1 << 61;

/// The bit [`Linear::ready`]'s word adds to the wanted half of a kind 5 or
/// 6 entry's word while [`FAST_OFF`] is clear: its calls take the fast
/// route first (`NativeWord::fast`). It is bit 28 of the options, which
/// is in no options word (`PUBLIC_MATCH_OPTIONS`), so `NativeWord::takes`
/// turns every call away from such a word and the route costs a call to
/// any other entry no test. Bit 60 is in no other word.
pub(crate) const FAST: u64 = 1 << 60;

/// The bit a kind 7 word (the dense route) adds to its wanted half beside
/// [`FAST`]: the entry takes none of its calls, so a call the route gives
/// back goes to the matcher (`NativeWord::dense`). It is bit 27 of the
/// options, which is in no options word. Bit 59 is in no other word.
pub(crate) const DENSE: u64 = 1 << 59;

/// [`Linear::dense_cell`]: an unanchored search of the dense route never
/// walks a rest over [`DENSE_SHORT_REST`] units (its start is no run and
/// its prefilter cannot skip), so the route turns such calls away first.
const LONG_OFF: u32 = 1 << 31;

/// [`Linear::dense_cell`]'s low bits: the group-0 searches that waited for
/// the window ([`Linear::dense_waits`]).
const WAITED: u32 = 0xff;

/// The ask that decides the one-pass entry ([`Linear::ask_entry`]).
pub(crate) const ENTRY_WINDOW: u32 = 8;

/// The share of the window's asks, in percent, that the gate must have
/// ruled out for the entry to wait for a call past it ([`decide`]).
pub(crate) const REJECT_PERCENT: u64 = 90;

/// What the ask that decides the one-pass entry does ([`decide`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EntryPlan {
    /// Nothing is built and the entry stays closed; a search that runs
    /// the table may still make its code and open it.
    Nothing,
    /// The entry opens with no code (kind 4); the first call past the
    /// gate makes it.
    GateOnly,
    /// The automaton, the table and its code are made now.
    Build,
}

/// Whether `rejects` of `calls` asks are at least [`REJECT_PERCENT`].
pub(crate) open spec fn mostly_rejects(calls: u32, rejects: u32) -> bool {
    rejects as int * 100 >= calls as int * REJECT_PERCENT as int
}

/// The decision at the window's last ask (S3): nothing for a pattern the
/// entry never takes (`never_taken`: ASCII-only, or no groups to
/// capture), and for an unanchored pattern whose asks were mostly gate
/// rejects; an entry with no code for an anchored one whose were; the
/// code now otherwise. It only picks a path: every plan answers as the
/// matcher, and `exec_native` checks the anchoring again.
pub(crate) fn decide(never_taken: bool, anchored: bool, calls: u32, rejects: u32) -> (d: EntryPlan)
    ensures
        d is GateOnly <==> !never_taken && anchored && mostly_rejects(calls, rejects),
        d is Nothing <==> never_taken || !anchored && mostly_rejects(calls, rejects),
        d is Build <==> !never_taken && !mostly_rejects(calls, rejects),
{
    let mostly = rejects as u64 * 100 >= calls as u64 * REJECT_PERCENT;
    if never_taken {
        EntryPlan::Nothing
    } else if !mostly {
        EntryPlan::Build
    } else if anchored {
        EntryPlan::GateOnly
    } else {
        EntryPlan::Nothing
    }
}

/// [`FlagCell`]'s and [`AskCell`]'s atomics hold any value.
#[derive(Debug)]
pub(crate) struct AskPred;

impl vstd::atomic_ghost::AtomicInvariantPredicate<(), u32, ()> for AskPred {
    open spec fn atomic_inv(k: (), v: u32, g: ()) -> bool {
        true
    }
}

impl vstd::atomic_ghost::AtomicInvariantPredicate<(), u64, ()> for AskPred {
    open spec fn atomic_inv(k: (), v: u64, g: ()) -> bool {
        true
    }
}

impl vstd::atomic_ghost::AtomicInvariantPredicate<(), u8, ()> for AskPred {
    open spec fn atomic_inv(k: (), v: u8, g: ()) -> bool {
        true
    }
}

/// Counts in low bits and flags in high ones, in one `u32`: a relaxed
/// counter in effect, which no contract reads. [`Linear::try_profile`]
/// (whether a search tries start positions) and [`AskCell::counts`]
/// (which path the one-pass entry takes) only pick a path, which never
/// changes an answer.
pub(crate) struct FlagCell {
    atomic: vstd::atomic_ghost::AtomicU32<(), (), AskPred>,
}

impl FlagCell {
    pub(crate) closed spec fn wf(&self) -> bool {
        self.atomic.well_formed()
    }

    fn new() -> (c: FlagCell)
        ensures
            c.wf(),
    {
        FlagCell { atomic: vstd::atomic_ghost::AtomicU32::new(Ghost(()), 0, Tracked(())) }
    }

    #[inline(always)]
    fn load(&self) -> u32
        requires
            self.wf(),
    {
        vstd::atomic_with_ghost!(&self.atomic => load(); ghost g => {})
    }

    /// Adds `n`, wrapping; the value before.
    fn add(&self, n: u32) -> u32
        requires
            self.wf(),
    {
        vstd::atomic_with_ghost!(&self.atomic => fetch_add_wrapping(n); ghost g => {})
    }

    /// Sets the bits of `n`; the value before.
    fn set(&self, n: u32) -> u32
        requires
            self.wf(),
    {
        vstd::atomic_with_ghost!(&self.atomic => fetch_or(n); ghost g => {})
    }

    /// Clears the bits of `n`; the value before.
    fn clear(&self, n: u32) -> u32
        requires
            self.wf(),
    {
        vstd::atomic_with_ghost!(&self.atomic => fetch_and(!n); ghost g => {})
    }
}

/// What a round of tries adds to [`Linear::try_profile`]: one round, and
/// one failed round unless the tries found the match (`paid`).
spec fn try_step(paid: bool) -> u32 {
    if paid {
        1
    } else {
        1 | TRY_FAIL
    }
}

/// The tries found the match in most of the profile's rounds: more than
/// half of `rounds` (`fails` failed).
pub(crate) open spec fn mostly_paid(rounds: u32, fails: u32) -> bool {
    fails as int * 2 < rounds as int
}

/// The profile's decision once it counted `p` (rounds in the low byte,
/// failed rounds in the next): none before the window's round; then the
/// tries stay ([`TRY_ON`]) only when they found the match in most rounds
/// ([`mostly_paid`]: at least 5 of the window's 8), and stop
/// ([`TRY_OFF`]) otherwise. The decision is final: a pattern is
/// profiled once.
fn try_decision(p: u32) -> (r: u32)
    ensures
        p & 0xff != ENTRY_WINDOW ==> r == 0,
        p & 0xff == ENTRY_WINDOW ==> r == if mostly_paid(p & 0xff, (p >> 8) & 0xff) {
            TRY_ON
        } else {
            TRY_OFF
        },
{
    let rounds = p & 0xff;
    if rounds != ENTRY_WINDOW {
        return 0;
    }
    let fails = (p >> 8) & 0xff;
    if (fails as u64) * 2 < rounds as u64 {
        TRY_ON
    } else {
        TRY_OFF
    }
}

/// A pattern's asks for its one-pass entry ([`Linear::asks`]), and the
/// searches that ran its one-pass table before the table's native code
/// was made ([`table_code_due`]): relaxed counters in effect, which no
/// contract reads.
pub(crate) struct AskCell {
    /// The asks, the gate's rejects among them ([`ASK_REJECT`]) and the
    /// entry's flags ([`CODE_MADE`], [`ENTRY_CLOSED`], [`BUILD_DUE`], [`FAST_OFF`]).
    counts: FlagCell,
    runs: vstd::atomic_ghost::AtomicU8<(), (), AskPred>,
}

impl AskCell {
    pub(crate) closed spec fn wf(&self) -> bool {
        self.counts.wf() && self.runs.well_formed()
    }

    fn new() -> (c: AskCell)
        ensures
            c.wf(),
    {
        AskCell {
            counts: FlagCell::new(),
            runs: vstd::atomic_ghost::AtomicU8::new(Ghost(()), 0, Tracked(())),
        }
    }

    /// Counts a run of the one-pass table; the runs before this one,
    /// wrapping.
    #[inline(always)]
    fn run(&self) -> u8
        requires
            self.wf(),
    {
        vstd::atomic_with_ghost!(&self.runs => fetch_add_wrapping(1u8); ghost g => {})
    }
}

/// TIER's window ([`Linear::tier`]): the calls that waited on the VM while
/// the automaton was not built ([`Linear::waits`]), and the asks after a
/// Build the window deferred ([`BUILD_DUE`], [`Linear::asks_waited`]).
/// Relaxed counters in effect, which no contract reads: they pick only
/// when the automaton and its native code are built, and which engine
/// answers is not observable (JS3).
pub(crate) struct TierCell {
    calls: vstd::atomic_ghost::AtomicU32<(), (), AskPred>,
    asks: vstd::atomic_ghost::AtomicU32<(), (), AskPred>,
}

/// Whether TIER's wait is off: never in a shipped build; in a test build,
/// on a thread that called `tier_off_for_tests`.
#[cfg(not(any(test, feature = "test-util")))]
#[inline(always)]
fn no_wait() -> bool {
    false
}

/// [`no_wait`] in a test build: the thread's switch.
#[cfg(any(test, feature = "test-util"))]
#[verifier::external_body]
fn no_wait() -> bool {
    NO_WAIT.with(core::cell::Cell::get)
}

/// Counts a call a lean route answered (`dense`: [`lean_dense`], else
/// [`lean_find`]): nothing in a shipped build; in a test build, the
/// thread's counts (`lean_answers_for_tests`).
#[cfg(not(any(test, feature = "test-util")))]
#[inline(always)]
pub(crate) fn note_lean(_dense: bool) {
}

/// [`note_lean`] in a test build: counts on the thread.
#[cfg(any(test, feature = "test-util"))]
#[verifier::external_body]
pub(crate) fn note_lean(dense: bool) {
    LEAN.with(|c| {
        let mut n = c.get();
        n[usize::from(!dense)] += 1;
        c.set(n);
    });
}

/// What a pattern starting its window takes from the process's reuse
/// score ([`window_skipped`]), and what one outliving it adds
/// ([`window_outlived`]): the score rises only while more than
/// `REUSE_DOWN / REUSE_UP` of the windows are outlived. The automaton's
/// build is 15 to 25 times a window's excess over the linear engine's
/// calls (PHP's compile churn: 245K and 16K for `\*\*(.+?)\*\*`, 555K
/// and 22K for `(?:item|entry)-N-(\d+)(?:-[a-z]+)?`), so skipping pays
/// where the share outlived is above about 0.94 to 0.96.
const REUSE_DOWN: u32 = 15;
const REUSE_UP: u32 = 16;
/// The score at which a pattern's first call skips its window.
const REUSE_SKIP: u32 = 64;
/// The score's ceiling: a few windows not outlived bring the windows back.
const REUSE_CAP: u32 = REUSE_SKIP + 64;
/// While windows are skipped, one first call in this many keeps its
/// window, so the score follows the process's patterns. A power of two
/// ([`skips`] masks the count).
const REUSE_PROBE: u32 = 32;
/// [`REUSE_PROBE`]'s multiples are the counts with none of these bits.
const REUSE_PROBE_MASK: u32 = REUSE_PROBE - 1;

/// The process's reuse score ([`window_skipped`], [`window_outlived`]),
/// and the first calls counted while windows are skipped.
#[cfg(not(any(test, feature = "test-util")))]
exec static REUSE_SCORE: AtomicU32 = AtomicU32::new(0);
#[cfg(not(any(test, feature = "test-util")))]
exec static REUSE_STARTS: AtomicU32 = AtomicU32::new(0);

/// The score after a window starts: [`REUSE_DOWN`] less, at least 0.
fn score_after_start(score: u32) -> (r: u32)
    ensures
        r == if score >= REUSE_DOWN { score - REUSE_DOWN } else { 0 },
{
    score.saturating_sub(REUSE_DOWN)
}

/// The score after a pattern outlives its window: [`REUSE_UP`] more, at
/// most [`REUSE_CAP`].
fn score_after_outlived(score: u32) -> (r: u32)
    ensures
        r <= REUSE_CAP,
        score <= REUSE_CAP - REUSE_UP ==> r == score + REUSE_UP,
        score > REUSE_CAP - REUSE_UP ==> r == REUSE_CAP,
{
    if score > REUSE_CAP - REUSE_UP {
        REUSE_CAP
    } else {
        score + REUSE_UP
    }
}

/// Whether a first call that found `score` skips its window: the score
/// has reached [`REUSE_SKIP`], and `started` (the first calls counted
/// while it had) is not a multiple of [`REUSE_PROBE`] (a power of two),
/// whose windows are kept.
fn skips(score: u32, started: u32) -> (r: bool)
    ensures
        r <==> score >= REUSE_SKIP && started % REUSE_PROBE != 0,
{
    proof {
        assert(started & 31u32 == started % 32u32) by (bit_vector);
    }
    score >= REUSE_SKIP && started & REUSE_PROBE_MASK != 0
}

/// [`window_skipped`] on the given cells (the process's, or a test
/// thread's): only a first call that finds the score at [`REUSE_SKIP`]
/// counts itself in `starts`, and a window that starts takes
/// [`REUSE_DOWN`] from the score ([`score_after_start`]).
fn window_skipped_in(score: &AtomicU32, starts: &AtomicU32) -> bool {
    let s = score.load(Ordering::Relaxed);
    if s >= REUSE_SKIP && skips(s, starts.fetch_add(1, Ordering::Relaxed)) {
        return true;
    }
    score.store(score_after_start(s), Ordering::Relaxed);
    false
}

/// [`window_outlived`] on the given cell ([`score_after_outlived`]).
fn window_outlived_in(score: &AtomicU32) {
    score.store(score_after_outlived(score.load(Ordering::Relaxed)), Ordering::Relaxed);
}

/// Whether a pattern's first call skips TIER's window (its automaton is
/// built now, as with no window): the process's patterns have mostly
/// outlived their windows ([`REUSE_SKIP`]), and this is not one of the
/// windows kept to watch for a change ([`REUSE_PROBE`], [`skips`]). A
/// window that starts takes [`REUSE_DOWN`] from the score. A hint: the
/// cells are relaxed atomics whose values no contract reads (S-at1), they
/// only pick when the automaton is built (JS3), and an update a racing
/// one overwrites is lost.
#[cfg(not(any(test, feature = "test-util")))]
#[inline(always)]
fn window_skipped() -> bool {
    window_skipped_in(&REUSE_SCORE, &REUSE_STARTS)
}

/// A pattern's call after its window ([`TierCell::call`]): it outlived
/// the window, which adds [`REUSE_UP`] to the process's reuse score, up
/// to [`REUSE_CAP`].
#[cfg(not(any(test, feature = "test-util")))]
#[inline(always)]
fn window_outlived() {
    window_outlived_in(&REUSE_SCORE)
}

/// [`window_skipped`] in a test build: on the thread's cells, so a test's
/// windows do not follow other tests' patterns.
#[cfg(any(test, feature = "test-util"))]
#[verifier::external_body]
fn window_skipped() -> bool {
    REUSE.with(|c| window_skipped_in(&c[0], &c[1]))
}

/// [`window_outlived`] in a test build: on the thread's score.
#[cfg(any(test, feature = "test-util"))]
#[verifier::external_body]
fn window_outlived() {
    REUSE.with(|c| window_outlived_in(&c[0]))
}

/// Whether a count that found `prev` before it is in the window: the
/// first [`ENTRY_WINDOW`] are, and none after.
pub(crate) fn in_window(prev: u32) -> (r: bool)
    ensures
        r <==> prev < ENTRY_WINDOW,
{
    prev < ENTRY_WINDOW
}

impl TierCell {
    pub(crate) closed spec fn wf(&self) -> bool {
        self.calls.well_formed() && self.asks.well_formed()
    }

    fn new() -> (c: TierCell)
        ensures
            c.wf(),
    {
        TierCell {
            calls: vstd::atomic_ghost::AtomicU32::new(Ghost(()), 0, Tracked(())),
            asks: vstd::atomic_ghost::AtomicU32::new(Ghost(()), 0, Tracked(())),
        }
    }

    /// Counts a call that may wait on the VM: the count it found, which is
    /// in the window ([`in_window`]) for the window's calls and
    /// [`ENTRY_WINDOW`] for the first call after them (the pattern outlived
    /// its window, [`window_outlived`]). A count that finds the window
    /// passed is not taken, so the count never wraps back into it.
    #[inline(always)]
    fn call(&self) -> u32
        requires
            self.wf(),
    {
        let seen = vstd::atomic_with_ghost!(&self.calls => load(); ghost g => {});
        if seen > ENTRY_WINDOW {
            return seen;
        }
        vstd::atomic_with_ghost!(&self.calls => fetch_add_wrapping(1u32); ghost g => {})
    }

    /// Closes the calls' window: no later call waits, and none counts as
    /// outliving it.
    fn close(&self)
        requires
            self.wf(),
    {
        vstd::atomic_with_ghost!(&self.calls => store(ENTRY_WINDOW + 1); ghost g => {});
    }

    /// Counts an ask after a deferred Build: whether it is one of the
    /// [`ENTRY_WINDOW`] that wait ([`in_window`]), as [`TierCell::call`]
    /// counts.
    #[inline(always)]
    fn ask(&self) -> bool
        requires
            self.wf(),
    {
        let seen = vstd::atomic_with_ghost!(&self.asks => load(); ghost g => {});
        if !in_window(seen) {
            return false;
        }
        in_window(vstd::atomic_with_ghost!(&self.asks => fetch_add_wrapping(1u32); ghost g => {}))
    }
}

/// A pattern checked before auto-possessification, waiting for
/// [`Pending::finish`].
pub(crate) struct Pending {
    lowered: lower::Lowered<lower::Dry>,
    /// The IR the check lowered.
    checked: Ghost<Ir>,
}

impl Pending {
    /// The lowering's newline is one unit, as the possessive check needs,
    /// and its facts' bitmap holds what each node of the checked IR the
    /// walk reached consumes ([`lower::reach_facts`]).
    pub(crate) closed spec fn ready(&self) -> bool {
        &&& self.lowered.facts.newline < 0xff
        &&& lower::reach_facts(&self.checked@, self.lowered.facts)
    }

    /// The IR the check lowered.
    pub(crate) closed spec fn checked(&self) -> Ir {
        self.checked@
    }

    /// The check's facts, which the linear program keeps
    /// ([`Pending::finish`]).
    pub(crate) closed spec fn spec_facts(&self) -> Facts {
        self.lowered.facts
    }

    /// Whether the check lowered a UCP `\b` or `\B` as ASCII's
    /// ([`Facts::ascii_only`]).
    pub(crate) fn ascii_only(&self) -> (r: bool)
        ensures
            r == self.spec_facts().ascii_only,
    {
        self.lowered.facts.ascii_only
    }

    /// Checks that `ir`, which auto-possessification has not run on yet,
    /// lowers, without building its `Hir` (#343), or `None` if the pattern
    /// is not eligible. `tables` are the compile context's tables.
    pub(crate) fn new(ir: &Ir, tables: &Tables) -> (r: Option<Pending>)
        requires
            ir.wf(),
        ensures
            r matches Some(p) ==> p.ready() && p.checked() == *ir,
            r is Some ==> lower::fragment(ir, tables),
            r matches Some(p) ==> (p.spec_facts().ascii_only ==> lower::word_ascii(tables)),
    {
        let lowered = lower::check(ir, tables)?;
        // #2233: a lowering above the cap runs on the VM whatever the heap
        // limit, so the default limit never lets one build.
        if kib_up(lowered.hir.0) > LOWER_KIB_CAP {
            return None;
        }
        Some(Pending { lowered, checked: Ghost(*ir) })
    }

    /// The linear program, given `ir` after auto-possessification, which
    /// it keeps with the repeats the pass changed restored, and the tables
    /// the check had; `ir` back, as it was given, if a repeat the pass
    /// changed could match differently (`possess.rs`). The program's facts
    /// are the check's, so they speak of the checked IR
    /// ([`Linear::checked`]).
    pub(crate) fn finish(self, ir: Ir, tables: Tables) -> (r: Result<Linear, Box<Ir>>)
        requires
            ir.wf(),
            // No IR node has two parents (#1168): PW10's bound for the
            // check below is in the arena's length.
            cg_pcre2_syntax::ir::tree(ir.nodes@),
            self.ready(),
        ensures
            r matches Ok(l) ==> l.checked() == self.checked() && l.spec_facts() == self.spec_facts(),
            r matches Ok(l) ==> lower::reach_facts(&l.checked(), l.spec_facts()),
    {
        let facts = self.lowered.facts;
        let repeats = self.lowered.repeats;
        // (`repeats.iter().filter(|&&(id, _)| matches!(ir.get(id).map(|n|
        // &n.kind), Some(NodeKind::Repeat(r)) if r.greed ==
        // Greed::Possessive))`, the ids collected.)
        let mut changed: Vec<NodeId> = Vec::new();
        let mut written: Vec<Greed> = Vec::new();
        let mut k: usize = 0;
        while k < repeats.len()
            invariant
                changed@.len() == written@.len(),
            decreases repeats@.len() - k,
        {
            let (id, greed) = repeats[k];
            if let Some(n) = ir.get(id) {
                if let NodeKind::Repeat(r) = &n.kind {
                    if r.greed == Greed::Possessive {
                        changed.push(id);
                        written.push(greed);
                    }
                }
            }
            k += 1;
        }
        if possess::check(&ir, &changed, facts.utf, facts.newline).is_none() {
            return Err(Box::new(ir));
        }
        // The IR as the check saw it: only a repeat's greed changed.
        let mut ir = ir;
        let mut k: usize = 0;
        while k < changed.len()
            invariant
                changed@.len() == written@.len(),
                ir.wf(),
            decreases changed@.len() - k,
        {
            let id = changed[k];
            if let Some(Node { kind: NodeKind::Repeat(r), .. }) = ir.nodes.get_mut(id.index()) {
                r.greed = written[k];
            }
            k += 1;
        }
        let wide = facts.captures > 8 || (facts.captures == 8 && facts.synthetic.is_some());
        let refuses = refused_options(&facts);
        let never = never_runs(&facts);
        let lower_kib = kib_up(self.lowered.hir.0);
        // The table route is open only for a pattern with groups, without
        // UTF ([`table_route`]).
        let route = FlagCell::new();
        if facts.captures == 0 || facts.utf {
            route.set(ROUTE_OFF);
        }
        proof {
            reveal(ir_ok);
            reveal(reach_ok);
            assert(lower::reach_facts(&self.checked@, facts));
        }
        Ok(
            Linear {
                id: next_id(),
                ir,
                checked: self.checked,
                tables,
                regex: new_regex_cell(),
                jit: new_jit_cell(),
                facts,
                refuses,
                never,
                lower_kib,
                required: None,
                req_path: Ghost(None),
                starts: StartOpt::default(),
                newline: Newline::Lf,
                tries: false,
                tries_big: false,
                wide,
                try_profile: FlagCell::new(),
                dense_cell: FlagCell::new(),
                vm_prog: None,
                native_entry: OnceLock::new(),
                ready: vstd::atomic_ghost::AtomicU64::new(Ghost(()), NO_MAPPER, Tracked(())),
                asks: AskCell::new(),
                entry_done: OnceLock::new(),
                tier: TierCell::new(),
                cap: cap_flag_cleared(),
                route,
                first: FlagCell::new(),
                builds: FlagCell::new(),
            },
        )
    }
}

/// The match options that send a call with a pattern of facts `f` to the
/// VM ([`refused_options`]).
spec fn refused(f: Facts) -> u32 {
    PARTIAL_HARD | PARTIAL_SOFT | ENDANCHORED | (if f.circ { NOTBOL } else { 0 }) | (if f.dollar {
        NOTEOL
    } else {
        0
    }) | (if f.nullable { NOTEMPTY | NOTEMPTY_ATSTART } else { 0 }) | (if f.utf_dot && !f.invalid_utf { NO_UTF_CHECK } else { 0 })
        | (if f.invalid_utf { ANCHORED } else { 0 })
}

/// A pattern of facts `f` never runs here: under `PCRE2_MATCH_INVALID_UTF`
/// an empty match, an anchored pattern and `PCRE2_FIRSTLINE` (which the VM
/// applies again in each fragment) are the VM's ([`Facts::invalid_utf`]).
spec fn never_spec(f: Facts) -> bool {
    f.invalid_utf && (f.nullable || f.anchored || f.firstline)
}

/// The largest lowering estimate, in KiB, that takes the linear engine
/// (#2233): 32 MiB. Above it the pattern runs on the VM whatever the heap
/// limit. The largest estimate among upstream's testinput files and the
/// real-world corpora (`tests/corpora`, 10,718 patterns, each also under
/// UTF and UCP) is 3,662 KiB with a repeat's NFA copies counted (#2406:
/// testinput1's `X?(R||){3335}`), so every one of them keeps the linear
/// engine; `\w` x 20,000 or `\w{20000}` under UTF and UCP (296,876 KiB,
/// about 180 MiB built) does not.
pub(crate) const LOWER_KIB_CAP: u32 = 32 * 1024;

/// `bytes` in KiB, rounded up, saturating at `u32::MAX` (the most a heap
/// limit is): a limit in KiB is below `bytes` exactly when it is below
/// this.
// (The test against `u32::MAX` makes the cast exact.)
#[allow(clippy::cast_possible_truncation)]
fn kib_up(bytes: u64) -> (r: u32)
    ensures
        r as int == (if (bytes as int + 1023) / 1024 > u32::MAX { u32::MAX as int } else { (bytes as int + 1023) / 1024 }),
{
    let kib = bytes / 1024 + if bytes.is_multiple_of(1024) {
        0u64
    } else {
        1u64
    };
    if kib > u32::MAX as u64 {
        u32::MAX
    } else {
        kib as u32
    }
}

/// [`never_spec`], when the pattern is compiled.
fn never_runs(f: &Facts) -> (r: bool)
    ensures
        r == never_spec(*f),
{
    f.invalid_utf && (f.nullable || f.anchored || f.firstline)
}

/// The match options a pattern of facts `f` runs here with (LE1 (a)): no
/// partial matching and no match-time `PCRE2_ENDANCHORED`; `PCRE2_NOTBOL`
/// only without a `^` and `PCRE2_NOTEOL` only without a `$`; when it can
/// match empty, neither `NOTEMPTY` option nor a `(*NOTEMPTY)` item
/// (`notempty`); `PCRE2_NO_UTF_CHECK` only without a UTF dot, or under
/// `PCRE2_MATCH_INVALID_UTF`.
pub(crate) open spec fn runs_with(options: u32, f: Facts, notempty: bool) -> bool {
    &&& options & PARTIAL_HARD == 0
    &&& options & PARTIAL_SOFT == 0
    &&& options & ENDANCHORED == 0
    &&& f.circ ==> options & NOTBOL == 0
    &&& f.dollar ==> options & NOTEOL == 0
    &&& f.nullable ==> options & NOTEMPTY == 0 && options & NOTEMPTY_ATSTART == 0 && !notempty
    &&& f.utf_dot && !f.invalid_utf ==> options & NO_UTF_CHECK == 0
}

/// No bit of `a | b` is in `o`: none of `a`'s or of `b`'s is.
proof fn lemma_or_clear(o: u32, a: u32, b: u32)
    requires
        o & (a | b) == 0,
    ensures
        o & a == 0,
        o & b == 0,
{
    assert(o & (a | b) == 0 ==> o & a == 0 && o & b == 0) by (bit_vector);
}

/// The options with no bit of [`refused`] run here ([`runs_with`]).
proof fn lemma_runs_with(o: u32, f: Facts, notempty: bool)
    requires
        o & refused(f) == 0,
        f.nullable ==> !notempty,
    ensures
        runs_with(o, f, notempty),
{
    let a = PARTIAL_HARD | PARTIAL_SOFT | ENDANCHORED;
    let b = if f.circ { NOTBOL } else { 0 };
    let c = if f.dollar { NOTEOL } else { 0 };
    let d = if f.nullable { NOTEMPTY | NOTEMPTY_ATSTART } else { 0 };
    let e = if f.utf_dot && !f.invalid_utf { NO_UTF_CHECK } else { 0 };
    let g = if f.invalid_utf { ANCHORED } else { 0 };
    lemma_or_clear(o, a | b | c | d | e, g);
    lemma_or_clear(o, a | b | c | d, e);
    lemma_or_clear(o, a | b | c, d);
    lemma_or_clear(o, a | b, c);
    lemma_or_clear(o, a, b);
    lemma_or_clear(o, PARTIAL_HARD | PARTIAL_SOFT, ENDANCHORED);
    lemma_or_clear(o, PARTIAL_HARD, PARTIAL_SOFT);
    if f.nullable {
        lemma_or_clear(o, NOTEMPTY, NOTEMPTY_ATSTART);
    }
}

/// The match options with which a pattern with these facts runs on the VM:
/// partial matching and match-time `PCRE2_ENDANCHORED` always; `PCRE2_NOTBOL`
/// with a leading `^`, `PCRE2_NOTEOL` with a `$`, `PCRE2_NOTEMPTY` and
/// `PCRE2_NOTEMPTY_ATSTART` when the pattern matches empty, and
/// `PCRE2_NO_UTF_CHECK` with a UTF dot (without `PCRE2_MATCH_INVALID_UTF`);
/// under `PCRE2_MATCH_INVALID_UTF`, `PCRE2_ANCHORED` ([`Facts::invalid_utf`]).
fn refused_options(f: &Facts) -> (r: u32)
    ensures
        r == refused(*f),
{
    let mut m = PARTIAL_HARD | PARTIAL_SOFT | ENDANCHORED;
    if f.circ {
        m |= NOTBOL;
    }
    if f.dollar {
        m |= NOTEOL;
    }
    if f.nullable {
        m |= NOTEMPTY | NOTEMPTY_ATSTART;
    }
    // (Under MATCH_INVALID_UTF the VM checks the subject whatever the
    // option says, and its dot takes no invalid sequence either.)
    if f.utf_dot && !f.invalid_utf {
        m |= NO_UTF_CHECK;
    }
    if f.invalid_utf {
        m |= ANCHORED;
    }
    proof {
        assert(forall|x: u32| #[trigger] (x | 0u32) == x) by (bit_vector);
    }
    m
}

/// Whether the lowering's facts are the check's (#343): all but
/// `peeks_back` and `peeks_ahead`, which only the `Hir` gives.
fn facts_agree(lowered: &Facts, checked: &Facts) -> bool {
    let synthetic = match (lowered.synthetic, checked.synthetic) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    };
    synthetic && lowered.utf == checked.utf && lowered.newline == checked.newline && lowered.captures
        == checked.captures && lowered.circ == checked.circ && lowered.dollar == checked.dollar
        && lowered.nullable == checked.nullable && lowered.anchored == checked.anchored
        && lowered.firstline == checked.firstline && lowered.utf_dot == checked.utf_dot
}

/// Debug builds' check that the lowering's facts are the check's
/// ([`facts_agree`]).
///
/// Trusted (S-s4-20): `debug_assert!`, which panics where they differ.
#[verifier::external_body]
#[inline(always)]
fn check_facts(lowered: &Facts, checked: &Facts) {
    debug_assert!(facts_agree(lowered, checked), "the check's facts are the lowering's");
}

/// The well-formed IR a [`Linear`] keeps, as [`lower::lower`] requires it
/// (`Ir::wf`), opaque so that the type invariant does not unfold it.
#[verifier::opaque]
spec fn ir_ok(ir: &Ir) -> bool {
    ir.wf()
}

/// The facts a [`Linear`] keeps speak of the IR the check lowered
/// ([`lower::reach_facts`]), opaque so that the type invariant does not
/// unfold it.
#[verifier::opaque]
spec fn reach_ok(ir: &Ir, facts: Facts) -> bool {
    lower::reach_facts(ir, facts)
}

/// The empty meta engine cell of the pattern `id`, whose newline is
/// `newline`. `exec` filters empty matches itself, as the VM's start
/// positions are not regex-automata's on an unchecked subject (#298).
/// Searches bring their own cache (from `Meta::slots`), so the regex's
/// cache pool is never used: its capacity is set, because the default asks
/// `std::thread::available_parallelism`, which opens files, a thread
/// cancellation point (design 5.3 rule 9, #313).
///
/// Trusted (S-s4-20): `MetaCell` is opaque; regex-automata's
/// configuration builder.
#[verifier::external_body]
fn meta_cell(newline: u8, id: u64) -> MetaCell {
    let config = meta::Regex::config()
        .match_kind(MatchKind::LeftmostFirst)
        .utf8_empty(false)
        .line_terminator(newline)
        .nfa_size_limit(Some(NFA_SIZE_LIMIT))
        .hybrid_cache_capacity(HYBRID_CACHE_CAPACITY)
        .pool_capacity(1);
    MetaCell {
        cell: OnceLock::new(),
        config,
        id,
        #[cfg(test)]
        creates: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
    }
}

/// The automaton [`Linear::build`] makes of its parts: the pattern's `id`,
/// `shape`, `meta`, the mapper `jit` that `pcre2_jit_compile` recorded,
/// `brackets`, the `hir` and the `alive` allocation; every lazily built
/// part empty.
///
/// Trusted (S-s4-20): `Built` is opaque.
#[verifier::external_body]
fn new_built(id: u64, shape: Shape, meta: MetaCell, jit: Option<&native::Jit>, brackets: Option<(usize, usize)>, hir: Hir, alive: Arc<Option<Cap>>) -> Built {
    // Only the tests keep `hir` (`Built::hir`).
    #[cfg(not(test))]
    drop(hir);
    Built {
        id,
        shape,
        meta,
        onepass: OnceLock::new(),
        onepass_asks: AtomicU32::new(0),
        dense: OnceLock::new(),
        code: native::NativeCells {
            jit: jit.map_or_else(OnceLock::new, |j| OnceLock::from(*j)),
            native: OnceLock::new(),
            native_find: OnceLock::new(),
            dense_native: [OnceLock::new(), OnceLock::new()],
            dense_units: [AtomicU64::new(0), AtomicU64::new(0)],
            dense_need: [OnceLock::new(), OnceLock::new()],
            dense_busy: AtomicU32::new(0),
        },
        brackets,
        #[cfg(test)]
        hir,
        alive,
        owner: local::OwnerCell::new(),
        ready: AtomicBool::new(false),
    }
}

/// The top-level sequence's elements of `hir`, the `Hir` the automaton is
/// built from (S-s4-21), as [`brackets_of`] reads them; `None` when it is
/// no sequence.
// (`match`, not `matches!`: the forms Verus specifies.)
#[allow(clippy::match_like_matches_macro)]
fn top_elements(hir: &Hir) -> Option<Vec<Element>> {
    match hir.kind() {
        HirKind::Concat(subs) => {
            let mut elements: Vec<Element> = Vec::with_capacity(subs.len());
            let mut i: usize = 0;
            while i < subs.len()
                invariant
                    i <= subs@.len(),
                decreases subs@.len() - i,
            {
                let sub = &subs[i];
                let group = match sub.kind() {
                    HirKind::Capture(_) => true,
                    _ => false,
                };
                let props = sub.properties();
                elements.push(Element {
                    group,
                    groups: props.explicit_captures_len(),
                    min: props.minimum_len(),
                    max: props.maximum_len(),
                });
                i += 1;
            }
            Some(elements)
        },
        _ => None,
    }
}

/// Whether the unanchored lazy DFA's states over `hir`, the `Hir` the
/// automaton is built from, may hold more than [`OVERLAP_FROM`] NFA
/// states in all ([`overlap_total`] over the units [`push_seq`] lays
/// out; #1871, #1880, #1891). A pattern anchored at its start makes no
/// such states. Groups around the pattern or a piece are looked through
/// ([`uncaptured`]); a sequence led by a piece that may repeat zero
/// times ([`optional`]) is measured from that piece, as it may carry the
/// overlap itself (`a{0,10000}<`), and again past every such leading
/// piece ([`skippable`]), as the search may start after them; a piece
/// holding an unbounded repeat is the empty unit ([`holds_unbounded`]); and
/// the first piece left, if an alternation, is measured branch by
/// branch ([`overlap_from`]). The measure spends at most [`WORK_MAX`]
/// steps ([`overlap_measure`]).
fn overlap_past(hir: &Hir, utf: bool) -> bool {
    let mut work: usize = 0;
    overlap_measure(hir, utf, &mut work)
}

/// [`overlap_past`], counting each piece, copy, branch, class range and
/// literal unit the measure visits in `work`, which ends at most
/// [`WORK_MAX`]: once it is reached nothing more is laid out, and what
/// was is measured, as past [`UNITS_MAX`] (#1891).
#[allow(clippy::len_zero)] // Verus specifies `len`, not `is_empty`.
fn overlap_measure(hir: &Hir, utf: bool, work: &mut usize) -> bool
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    let top = uncaptured(hir);
    match top.kind() {
        HirKind::Concat(subs) => {
            // A leading optional piece may carry the overlap itself
            // (`a{0,10000}<`): measured from it first, as when it runs.
            if subs.len() > 0
                && optional(&subs[0])
                && overlap_from(&subs[0], subs.as_slice(), 1, utf, work)
            {
                return true;
            }
            let mut i: usize = 0;
            let mut go = true;
            while go && i < subs.len() && *work < WORK_MAX
                invariant
                    i <= subs@.len(),
                    *old(work) <= *work <= WORK_MAX,
                decreases subs@.len() - i + if go { 1int } else { 0int },
            {
                if skippable(&subs[i], utf, work) && *work < WORK_MAX {
                    *work += 1;
                    i += 1;
                } else {
                    go = false;
                }
            }
            if i >= subs.len() || *work >= WORK_MAX {
                return false;
            }
            overlap_from(&subs[i], subs.as_slice(), i + 1, utf, work)
        },
        _ => {
            let none: Vec<Hir> = Vec::new();
            overlap_from(top, none.as_slice(), 0, utf, work)
        },
    }
}

/// The most groups [`uncaptured`] looks through around one piece.
const CAPTURES_MAX: u32 = 64;

/// `h` with the groups around it (up to [`CAPTURES_MAX`]) looked
/// through: a group's states are the same as its contents'.
fn uncaptured(h: &Hir) -> &Hir {
    let mut cur = h;
    let mut k: u32 = 0;
    while k < CAPTURES_MAX
        invariant
            k <= CAPTURES_MAX,
        decreases CAPTURES_MAX - k,
    {
        match cur.kind() {
            HirKind::Capture(c) => {
                cur = &c.sub;
                k += 1;
            },
            _ => {
                k = CAPTURES_MAX;
            },
        }
    }
    cur
}

/// Whether `h` is a repeat that may run zero times (`x*`, `x?`,
/// `(?:..){0,n}`): a pattern led by it also matches what follows it.
// (`match`, not `matches!`: the forms Verus specifies.)
#[allow(clippy::match_like_matches_macro)]
fn optional(h: &Hir) -> bool {
    match uncaptured(h).kind() {
        HirKind::Repetition(r) => r.min == 0,
        _ => false,
    }
}

/// How deep [`holds_unbounded`] looks into groups, repeats, sequences
/// and alternations; past it the answer is `true` (the empty unit).
const HOLD_DEPTH: u32 = 64;

/// Whether `h` holds, anywhere inside it, a repeat with no bound
/// (`x*`, `x+`, `(?:x*|[ab])`, `(?:x+)?`, `(?:x*[ab]){n}`). Such a
/// piece is the empty unit ([`push_piece`]), as every piece main's
/// measure did not lay out (#1880), so the runs on its two sides do not
/// join: past an unbounded repeat the VM, having no unit to scan for,
/// walks the rest of a run of `x` from every start (`x*a{4000}` on
/// 100,000 `x`s then 3,999 `a`s: 13.9 s, where the lazy DFA takes 214 ms
/// and libpcre2 3.5 s), and the DFA takes one pass. A step of `work` per
/// node; `true` past `depth` levels or once `work` reaches [`WORK_MAX`].
fn holds_unbounded(h: &Hir, depth: u32, utf: bool, work: &mut usize) -> bool
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
    decreases depth,
{
    if depth == 0 || *work >= WORK_MAX {
        return true;
    }
    *work += 1;
    match h.kind() {
        HirKind::Capture(c) => holds_unbounded(&c.sub, depth - 1, utf, work),
        HirKind::Repetition(r) => {
            (r.max.is_none() && !continuation_run(r, utf, work))
                || holds_unbounded(&r.sub, depth - 1, utf, work)
        },
        HirKind::Alternation(subs) => {
            let mut i: usize = 0;
            while i < subs.len()
                invariant
                    i <= subs@.len(),
                    depth > 0,
                    *old(work) <= *work <= WORK_MAX,
                decreases subs@.len() - i,
            {
                if holds_unbounded(&subs[i], depth - 1, utf, work) {
                    return true;
                }
                i += 1;
            }
            false
        },
        HirKind::Concat(subs) => {
            let mut i: usize = 0;
            while i < subs.len()
                invariant
                    i <= subs@.len(),
                    depth > 0,
                    *old(work) <= *work <= WORK_MAX,
                decreases subs@.len() - i,
            {
                if holds_unbounded(&subs[i], depth - 1, utf, work) {
                    return true;
                }
                i += 1;
            }
            false
        },
        _ => false,
    }
}

/// Whether, in a UTF pattern whose subjects are valid UTF-8 (`utf`: not
/// `PCRE2_MATCH_INVALID_UTF`), `r` repeats a byte class of continuation
/// units only (`[\x80-\xBF]*`, the tail of UTF's `.`). In valid UTF-8 a
/// run of them is at most 3 long, so the walk from a start is bounded
/// by the pattern, as for #1880's `a{4000}`: [`holds_unbounded`] passes
/// over it. Outside UTF a run is as long as the subject's
/// (`(?:[bc][^bc]*){4000}` on runs of `x` walks every later run from
/// each start), so it does not.
fn continuation_run(r: &hir::Repetition, utf: bool, work: &mut usize) -> bool
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    if !utf {
        return false;
    }
    match r.sub.kind() {
        HirKind::Class(c) => match c {
            hir::Class::Bytes(_) => {
                let u = class_unit(c, work);
                // Bits 0 to 63 of the second word are 0x80 to 0xBF.
                *work < WORK_MAX && u.0 == 0 && u.1 >> 64u32 == 0
            },
            _ => false,
        },
        _ => false,
    }
}

/// Whether `h` is an [`optional`] repeat with a bound (`x?`,
/// `(?:..){0,n}`), which the measure passes over at the start of a
/// sequence, holding no unbounded one ([`holds_unbounded`]): past `x*`
/// or `(?:x*)?` the search would start in the run of `x` the VM walks
/// from every start.
fn skippable(h: &Hir, utf: bool, work: &mut usize) -> bool
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    let bounded = match uncaptured(h).kind() {
        HirKind::Repetition(r) => r.min == 0 && r.max.is_some(),
        _ => false,
    };
    bounded && !holds_unbounded(h, HOLD_DEPTH, utf, work)
}

/// Whether the units of `lead` followed by `rest[from..]` overlap past
/// [`OVERLAP_FROM`]. An alternation `lead` holds the states of each of
/// its branches, so each branch is laid out with the rest after it and
/// their figures summed ([`overlap_total`]), until the units laid out
/// reach [`UNITS_MAX`] or the steps spent reach [`WORK_MAX`] (the
/// branches after are not measured; each branch costs a step, so one
/// that lays out nothing still counts).
fn overlap_from(lead: &Hir, rest: &[Hir], from: usize, utf: bool, work: &mut usize) -> bool
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    // A lead holding an unbounded repeat (`(?:x*|[ab])`) is the empty
    // unit, first in the sequence, so no shift is found, as on main.
    if holds_unbounded(lead, HOLD_DEPTH, utf, work) {
        return false;
    }
    let lead = uncaptured(lead);
    match lead.kind() {
        HirKind::Alternation(branches) => {
            let mut total: usize = 0;
            let mut laid: usize = 0;
            let mut b: usize = 0;
            while b < branches.len() && laid < UNITS_MAX && *work < WORK_MAX
                invariant
                    b <= branches@.len(),
                    *old(work) <= *work <= WORK_MAX,
                decreases branches@.len() - b,
            {
                *work += 1;
                let mut units: Vec<Unit> = Vec::new();
                push_seq(&branches[b], &mut units, utf, work);
                push_rest(rest, from, &mut units, utf, work);
                laid = laid.saturating_add(units.len());
                total = overlap_total(units.as_slice(), total);
                if total > OVERLAP_FROM {
                    return true;
                }
                b += 1;
            }
            false
        },
        _ => {
            let mut units: Vec<Unit> = Vec::new();
            push_seq(lead, &mut units, utf, work);
            push_rest(rest, from, &mut units, utf, work);
            overlaps_past(units.as_slice())
        },
    }
}

/// Appends the units of `rest[from..]` ([`push_seq`]) to `units`, a step
/// of `work` per piece, until it reaches [`WORK_MAX`].
fn push_rest(rest: &[Hir], from: usize, units: &mut Vec<Unit>, utf: bool, work: &mut usize)
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    if from >= rest.len() {
        return;
    }
    let mut j = from;
    while j < rest.len() && *work < WORK_MAX
        invariant
            j <= rest@.len(),
            *old(work) <= *work <= WORK_MAX,
        decreases rest@.len() - j,
    {
        *work += 1;
        push_seq(&rest[j], units, utf, work);
        j += 1;
    }
}

/// Appends the units of `h` to `units`: each piece's ([`push_piece`]) of
/// a sequence, a group's contents looked through ([`uncaptured`]), or the
/// piece's own; a step of `work` per piece, until it reaches
/// [`WORK_MAX`].
fn push_seq(h: &Hir, units: &mut Vec<Unit>, utf: bool, work: &mut usize)
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    let h = uncaptured(h);
    match h.kind() {
        HirKind::Concat(subs) => {
            let mut k: usize = 0;
            while k < subs.len() && *work < WORK_MAX
                invariant
                    k <= subs@.len(),
                    *old(work) <= *work <= WORK_MAX,
                decreases subs@.len() - k,
            {
                *work += 1;
                push_piece(&subs[k], units, utf, work);
                k += 1;
            }
        },
        _ => push_piece(h, units, utf, work),
    }
}

/// One code unit's values, a set of 256 as two words (bit `b` of the
/// first for `b < 128`, of the second for the rest). The empty set
/// matches nothing: it stands for what [`push_seq`] does not lay out,
/// and meets no unit, itself included.
type Unit = (u128, u128);

/// The most units [`push_seq`] lays out, and the most [`overlap_from`]
/// lays out over an alternation's branches: past it the rest of the
/// pattern is not measured (a 2^17-unit pattern makes far more NFA
/// states than the bound needs).
const UNITS_MAX: usize = 1 << 17;

/// The most steps [`overlap_measure`] spends: each piece, repeat copy,
/// alternation branch, class range and literal unit it visits is one,
/// so the measure's work is bounded whatever the pattern, also where
/// pieces lay out no unit (`x*`) and [`UNITS_MAX`] does not move (#1891).
/// A pattern measured in full spends a few steps per unit, far below it.
const WORK_MAX: usize = 1 << 22;

/// Whether the code units `a` and `b` match have one in common.
#[inline(always)]
fn meets(a: Unit, b: Unit) -> bool {
    (a.0 & b.0) != 0 || (a.1 & b.1) != 0
}

/// `u` with the values `lo..=hi` added.
fn unit_with(u: Unit, lo: u8, hi: u8) -> Unit {
    let mut r = u;
    let end = hi as u32;
    let mut b = lo as u32;
    while b <= end
        invariant
            end <= 255,
            b <= 256,
        decreases 256 - b,
    {
        if b < 128 {
            r.0 |= 1u128 << b;
        } else {
            r.1 |= 1u128 << (b - 128);
        }
        b += 1;
    }
    r
}

/// The values a class matches as one code unit: its characters below
/// 0x80 (one unit each, in UTF-8 too). A character past ASCII takes more
/// than one unit in UTF mode and is left out, so on an ASCII text the
/// class's unit is exact, and the figure [`overlap_total`] reads is the
/// one such a text makes (#1891). A step of `work` per range, until it
/// reaches [`WORK_MAX`] (the ranges after are left out).
#[allow(clippy::cast_possible_truncation)] // a value below 0x80 casts whole
fn class_unit(c: &hir::Class, work: &mut usize) -> Unit
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    let mut u: Unit = (0, 0);
    match c {
        hir::Class::Bytes(c) => {
            let r = c.ranges();
            let mut i: usize = 0;
            while i < r.len() && *work < WORK_MAX
                invariant
                    i <= r@.len(),
                    *old(work) <= *work <= WORK_MAX,
                decreases r@.len() - i,
            {
                *work += 1;
                u = unit_with(u, r[i].start(), r[i].end());
                i += 1;
            }
        },
        hir::Class::Unicode(c) => {
            let r = c.ranges();
            let mut i: usize = 0;
            while i < r.len() && *work < WORK_MAX
                invariant
                    i <= r@.len(),
                    *old(work) <= *work <= WORK_MAX,
                decreases r@.len() - i,
            {
                *work += 1;
                let lo = r[i].start() as u32;
                let hi = r[i].end() as u32;
                let top = if hi < 0x80 {
                    hi
                } else {
                    0x7f
                };
                if lo <= top {
                    u = unit_with(u, lo as u8, top as u8);
                }
                i += 1;
            }
        },
    }
    u
}

/// Appends the units of `h`, a literal, a class, or a sequence of
/// literals, classes and pieces that may repeat zero times ([`optional`],
/// laid out as the empty text they may match; a UTF dot is a class and
/// its continuation units, #1891), a group around any of them looked
/// through ([`uncaptured`]), to `units` (up to [`UNITS_MAX`]); `false`,
/// appending nothing, for any other `Hir`. A step of `work` per piece of
/// a sequence each time it is visited; a sequence not checked in full
/// before `work` reaches [`WORK_MAX`] is not laid out (`false`).
fn push_simple(h: &Hir, units: &mut Vec<Unit>, work: &mut usize) -> bool
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    let h = uncaptured(h);
    match h.kind() {
        HirKind::Concat(subs) => {
            let mut k: usize = 0;
            let mut ok = true;
            while k < subs.len() && ok && *work < WORK_MAX
                invariant
                    k <= subs@.len(),
                    *old(work) <= *work <= WORK_MAX,
                decreases subs@.len() - k,
            {
                *work += 1;
                let s = &subs[k];
                ok = optional(s) || leaf(s, work);
                k += 1;
            }
            if !ok || k < subs.len() {
                return false;
            }
            let mut k: usize = 0;
            while k < subs.len() && *work < WORK_MAX
                invariant
                    k <= subs@.len(),
                    *old(work) <= *work <= WORK_MAX,
                decreases subs@.len() - k,
            {
                *work += 1;
                push_leaf(&subs[k], units, work);
                k += 1;
            }
            true
        },
        _ => push_leaf(h, units, work),
    }
}

/// Whether `h`, a group around it looked through, is a literal, a class
/// or an alternation with a class among its branches ([`branch_unit`]).
fn leaf(h: &Hir, work: &mut usize) -> bool
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    match uncaptured(h).kind() {
        HirKind::Literal(_) => true,
        HirKind::Class(_) => true,
        HirKind::Alternation(bs) => branch_unit(bs.as_slice(), work).is_some(),
        _ => false,
    }
}

/// The values the branches of an alternation that are classes match as
/// one code unit, or `None` if none is. The other branches are left out,
/// as the text they match need not be there: a UTF class with the
/// surrogates is the class and their three-unit forms past ASCII
/// (`class::ranges_hir`, #1891). A step of `work` per branch, until it
/// reaches [`WORK_MAX`] (the branches after are left out).
fn branch_unit(bs: &[Hir], work: &mut usize) -> Option<Unit>
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    let mut u: Unit = (0, 0);
    let mut any = false;
    let mut i: usize = 0;
    while i < bs.len() && *work < WORK_MAX
        invariant
            i <= bs@.len(),
            *old(work) <= *work <= WORK_MAX,
        decreases bs@.len() - i,
    {
        *work += 1;
        if let HirKind::Class(c) = uncaptured(&bs[i]).kind() {
            let v = class_unit(c, work);
            u = (u.0 | v.0, u.1 | v.1);
            any = true;
        }
        i += 1;
    }
    if any {
        Some(u)
    } else {
        None
    }
}

/// Appends the units of `h`, a literal, a class or an alternation with a
/// class among its branches ([`branch_unit`]), a group around any of
/// them looked through ([`uncaptured`]), to `units` (up to
/// [`UNITS_MAX`]); `false`, appending nothing, for any other `Hir`. A
/// step of `work` per literal unit, until it reaches [`WORK_MAX`].
fn push_leaf(h: &Hir, units: &mut Vec<Unit>, work: &mut usize) -> bool
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    let h = uncaptured(h);
    match h.kind() {
        HirKind::Alternation(bs) => match branch_unit(bs.as_slice(), work) {
            Some(u) => {
                units.push(u);
                true
            },
            None => false,
        },
        HirKind::Literal(lit) => {
            let b = affine::literal_units(lit);
            let mut i: usize = 0;
            while i < b.len() && units.len() < UNITS_MAX && *work < WORK_MAX
                invariant
                    i <= b@.len(),
                    *old(work) <= *work <= WORK_MAX,
                decreases b@.len() - i,
            {
                *work += 1;
                units.push(unit_with((0, 0), b[i], b[i]));
                i += 1;
            }
            true
        },
        HirKind::Class(c) => {
            units.push(class_unit(c, work));
            true
        },
        _ => false,
    }
}

/// Appends the units of `h`, one piece of a sequence (a group around it
/// looked through, [`uncaptured`]), to `units`: a literal's, a class's,
/// or those of a bounded repeat of either, laid out to its most copies
/// (each copy a prefix may end in). A piece holding an unbounded repeat
/// ([`holds_unbounded`]) appends the empty unit, which meets none; any
/// other piece that may repeat zero times and is not laid out appends
/// nothing (the empty text it may match); anything else appends the
/// empty unit. A step of `work` per copy;
/// once it reaches [`WORK_MAX`] nothing more is appended.
fn push_piece(h: &Hir, units: &mut Vec<Unit>, utf: bool, work: &mut usize)
    requires
        *old(work) <= WORK_MAX,
    ensures
        *old(work) <= *final(work) <= WORK_MAX,
{
    if units.len() >= UNITS_MAX || *work >= WORK_MAX {
        return;
    }
    // A piece holding an unbounded repeat is the empty unit, as on main.
    if holds_unbounded(h, HOLD_DEPTH, utf, work) {
        units.push((0, 0));
        return;
    }
    let h = uncaptured(h);
    let done = match h.kind() {
        HirKind::Repetition(r) => match r.max {
            Some(max) => {
                let mut k: u32 = 0;
                let mut simple = true;
                while k < max && simple && units.len() < UNITS_MAX && *work < WORK_MAX
                    invariant
                        k <= max,
                        *old(work) <= *work <= WORK_MAX,
                    decreases max - k,
                {
                    *work += 1;
                    let before = units.len();
                    simple = push_simple(&r.sub, units, work);
                    if units.len() == before {
                        // An empty copy adds nothing again.
                        k = max;
                    } else {
                        k += 1;
                    }
                }
                simple
            },
            None => false,
        },
        _ => push_simple(h, units, work),
    };
    // A piece that may repeat zero times and is not laid out stands for
    // the empty text it may match.
    if !done && !optional(h) {
        units.push((0, 0));
    }
}

/// Whether the unanchored lazy DFA's states over the units `u` may hold
/// more than [`OVERLAP_FROM`] NFA states in all ([`overlap_total`] from
/// none). A sequence led by `\A` or `^` (an anchored search, which makes
/// no state per prefix), or by any other piece not laid out, starts with
/// the empty unit, which meets none, so no shift is found.
fn overlaps_past(u: &[Unit]) -> bool {
    overlap_total(u, 0) > OVERLAP_FROM
}

/// `from` plus the NFA states the unanchored lazy DFA's states over the
/// units `u` may hold in all, summed over the prefixes, or some figure
/// past [`OVERLAP_FROM`] once that sum passes it; `from` itself for a
/// sequence whose `n (n + 1) / 2` is within the bound (it computes
/// nothing). After a text whose last `j` units match the first `j` of
/// `u`, the state holds the state after them and, for each shorter
/// prefix it also holds, a shift `d` at which the first `j - d` units
/// each meet the unit `d` places on ([`meets`]); so `1` plus the shifts
/// `d < j` whose run of meeting units reaches `j` bound it. Summed over
/// `j`, that is `n` plus, for each shift, the length of its run, which
/// for a literal is the sum of its prefixes' borders (Knuth, Morris and
/// Pratt). The walk costs `n` plus that sum, and stops past the bound.
/// What is proved is that the walk ends and stays in bounds; the figure
/// answers only which engine runs a call, and both answer the same.
fn overlap_total(u: &[Unit], from: usize) -> usize {
    let n = u.len();
    if n == 0 || n.saturating_mul(n.saturating_add(1)) / 2 <= OVERLAP_FROM {
        return from;
    }
    let mut total: usize = from.saturating_add(n);
    if total > OVERLAP_FROM {
        return total;
    }
    let mut d: usize = 1;
    while d < n
        invariant
            n == u@.len(),
            1 <= d <= n,
        decreases n - d,
    {
        let mut k: usize = 0;
        while k < n - d && meets(u[k], u[d + k])
            invariant
                n == u@.len(),
                1 <= d < n,
                k <= n - d,
            decreases n - d - k,
        {
            total = total.saturating_add(1);
            if total > OVERLAP_FROM {
                return total;
            }
            k += 1;
        }
        d += 1;
    }
    total
}

/// A built automaton's [`Shape`]: what the build measured, the looks
/// `facts` (the `Hir`'s) give, and from the forward NFA's `counts`
/// ([`nfa_counts`], built as the meta engine builds its own), the states
/// the cost reads and the heap check's bound ([`memory_bound`], BD1, kept
/// with the counts it is computed from), and the parts of the cost that
/// depend on those states alone ([`cost_in`]).
/// `spans` are the lowering's span bounds ([`Shape::min_len`],
/// [`Shape::whole_max`]).
#[allow(clippy::too_many_arguments)]
fn shape_of_build(
    unit_starts: bool,
    states_bound: usize,
    capture_slots: usize,
    every_group_set: bool,
    facts: &Facts,
    counts: Option<NfaCounts>,
    spans: (usize, Option<usize>),
    wide_lead: bool,
    span_groups: bool,
    overlap: bool,
) -> Shape {
    let states = match counts {
        Some(c) => c.states,
        None => states_bound,
    };
    Shape {
        min_len: spans.0,
        whole_max: spans.1,
        unit_starts,
        states,
        line_start: facts.line_start,
        start_anchored: facts.start_anchored,
        capture_slots,
        every_group_set,
        peeks_back: facts.peeks_back,
        peeks_ahead: facts.peeks_ahead,
        bound: memory_bound(capture_slots, counts),
        counts,
        heap_bytes: heap_of(states, capture_slots),
        one: work_of(states, 1, capture_slots, overlap),
        all: work_of(states, capture_slots / 2, capture_slots, overlap),
        overlap,
        wide_lead,
        span_groups,
    }
}

/// A fresh id. vstd specifies `fetch_add` without its value, so nothing
/// is proved of the id.
#[inline(always)]
fn next_id() -> u64 {
    NEXT_ID.fetch_add(1, Ordering::Relaxed)
}

/// An empty automaton cell, over `OnceLock::new`'s contract (S-r3-1). The
/// type is opaque through engine.rs's specification (EN2's S-s3-12).
#[inline(always)]
fn new_regex_cell() -> OnceLock<Option<Built>> {
    OnceLock::new()
}

/// An empty mapper cell, over `OnceLock::new`'s contract (S-r3-1), as
/// [`new_regex_cell`] is.
#[inline(always)]
fn new_jit_cell() -> OnceLock<native::Jit> {
    OnceLock::new()
}

/// A pattern's switch for CAP ([`Linear::cap`]): 1 while a search that
/// wants groups may take them from the span, else 0. The C API's path
/// reads it once per call ([`Linear::cap_on`]), so a pattern CAP does
/// not serve pays a load and a branch.
#[derive(Debug)]
pub(crate) struct CapFlag {
    on: AtomicU8,
}

/// A cleared [`CapFlag`].
#[inline(always)]
fn cap_flag_cleared() -> CapFlag {
    CapFlag { on: AtomicU8::new(0) }
}

/// CAP's state for a pattern whose every group is a fixed distance from
/// the match's ends, kept in the allocation behind `Built::alive` so that
/// the automaton is no larger for it ([`cap_state`]).
#[derive(Debug)]
pub(crate) struct Cap {
    /// Where each group's start and end are in every match ([`affine`]).
    edges: Vec<[affine::Edge; 2]>,
    /// The separators the edges name ([`affine::Mark`]).
    marks: Vec<affine::Mark>,
    /// What the meta engine's match-only searches for groups from the span
    /// have cost, the rent toward the dense DFA ([`cap_charge`]).
    rent: AtomicU64,
    /// [`cap_settle`]'s facts once the window has passed
    /// ([`CAP_SETTLED`]), 0 before.
    route: AtomicU8,
}

/// CAP's state for the automaton built from `hir` ([`affine::analyse`]),
/// or `None` where the analysis refuses, or where the building thread
/// turned CAP off (`cap_off_for_tests`). A pattern whose matches all
/// start at a line start (`line_start`) takes no separators: CAP would
/// keep its one-pass entry closed (`cap_settle`), which was measured only
/// for groups a fixed distance from the ends (#1288).
#[allow(clippy::len_zero)] // Verus specifies `len`, not `is_empty`.
fn cap_new(hir: &Hir, captures: u32, every_group_set: bool, line_start: bool) -> Option<Cap> {
    #[cfg(any(test, feature = "test-util"))]
    if cap_off_here() {
        return None;
    }
    match affine::analyse(hir, captures, every_group_set) {
        Some((edges, marks)) => {
            if line_start && marks.len() != 0 {
                return None;
            }
            Some(Cap { edges, marks, rent: AtomicU64::new(0), route: AtomicU8::new(0) })
        },
        None => None,
    }
}
// regex-syntax's `Visitor`, as the trait the walk below implements, and
// its `visit` (verus/theorems/SX11.md, S-s2-24): nothing is said of what a
// walk returns.
#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
#[allow(unreachable_pub)]
pub trait ExVisitor {
    type ExternalTraitSpecificationFor: hir::Visitor;

    type Output;

    type Err;

    fn finish(self) -> Result<Self::Output, Self::Err>;

    fn start(&mut self);

    fn visit_pre(&mut self, _hir: &Hir) -> Result<(), Self::Err>;

    fn visit_post(&mut self, _hir: &Hir) -> Result<(), Self::Err>;

    fn visit_alternation_in(&mut self) -> Result<(), Self::Err>;

    fn visit_concat_in(&mut self) -> Result<(), Self::Err>;
}

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<V: hir::Visitor>[ hir::visit::<V> ](hir: &Hir, visitor: V) -> Result<V::Output, V::Err>;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ hir::Properties::static_explicit_captures_len ](p: &hir::Properties) -> Option<usize>;

/// [`every_group_set`]'s walk: marks each group's node; fails on a second
/// node, group 0 or a group above the count (the synthetic group).
struct Once(Vec<bool>);

impl hir::Visitor for Once {
    type Output = ();

    type Err = ();

    fn finish(self) -> Result<(), ()> {
        Ok(())
    }

    fn visit_pre(&mut self, h: &Hir) -> Result<(), ()> {
        if let HirKind::Capture(c) = h.kind() {
            let i = usize::try_from(c.index).map_err(|_| ())?;
            match self.0.get_mut(i) {
                Some(seen) if i > 0 && !*seen => *seen = true,
                _ => return Err(()),
            }
        }
        Ok(())
    }
}

/// Whether every group `1..=captures` is set in every match of `hir`, so
/// a match's capture count is `captures + 1` without running a capture
/// engine (#188).
///
/// regex-syntax's static capture count is the number of capture nodes
/// every match passes through (a concatenation sums its parts, an
/// alternation needs the same count in each branch, a repeat that can run
/// zero times has none). It equals the number of capture nodes in `hir`
/// only when every node is on every path. The lowering can copy a group (a
/// nullable loop's copies, `(?|`'s shared numbers) and drop one (`(a){0}`),
/// and a copy can stand in for a dropped group in both counts, so each
/// group must also have exactly one node.
fn every_group_set(hir: &Hir, captures: u32) -> bool {
    let Ok(n) = usize::try_from(captures) else {
        return false;
    };
    let Some(len) = n.checked_add(1) else {
        return false;
    };
    let props = hir.properties();
    // `visit` walks with a heap stack, not recursion.
    props.explicit_captures_len() == n
        && props.static_explicit_captures_len() == Some(n)
        && hir::visit(hir, Once(vec![false; len])).is_ok()
}

/// One element of a pattern's top-level sequence, as [`brackets_of`]
/// reads it: whether it is a group, how many groups it has (itself
/// included), and its least and greatest length.
#[derive(Clone, Copy)]
struct Element {
    group: bool,
    groups: usize,
    min: Option<usize>,
    max: Option<usize>,
}

/// [`Built::brackets`] for a pattern of one group (`captures` 1, no
/// synthetic group) whose top-level sequence is `elements`: when the group
/// is one of them and every other has no group and one length (literals,
/// classes of one width, looks), the sums of the lengths before and after
/// it. Every match then has the group from its start plus `before` to its
/// end less `after`: each other element matches exactly its length.
// (`match` for `?`: the verified code is written in the forms Verus specifies.)
#[allow(clippy::question_mark)]
fn brackets_of(elements: Option<Vec<Element>>, captures: u32, synthetic: Option<u32>) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some((b, a)) ==> (elements matches Some(v) && brackets(v@, b as int, a as int)),
{
    if captures != 1 || synthetic.is_some() {
        return None;
    }
    let elements = match elements {
        Some(v) => v,
        None => return None,
    };
    let ghost es = elements@;
    let mut before: usize = 0;
    let mut after: usize = 0;
    let mut seen = false;
    let ghost mut at: int = 0;
    let mut i: usize = 0;
    while i < elements.len()
        invariant
            es == elements@,
            i <= es.len(),
            !seen ==> forall|j: int| 0 <= j < i ==> (#[trigger] es[j]).groups == 0,
            !seen ==> fixed(es.subrange(0, i as int)) && before == widths(es.subrange(0, i as int)),
            !seen ==> after == 0,
            seen ==> 0 <= at < i && es[at].group && es[at].groups == 1,
            seen ==> forall|j: int| 0 <= j < i && j != at ==> (#[trigger] es[j]).groups == 0,
            seen ==> fixed(es.subrange(0, at)) && before == widths(es.subrange(0, at)),
            seen ==> fixed(es.subrange(at + 1, i as int)) && after == widths(es.subrange(at + 1, i as int)),
        decreases elements.len() - i,
    {
        let e = elements[i];
        if e.groups > 0 {
            // The pattern's one group, as an element of its own: a second
            // group element, or a group inside another element, is refused.
            if !e.group || e.groups != 1 || seen {
                return None;
            }
            seen = true;
            proof {
                at = i as int;
                assert(es.subrange(at + 1, at + 1) =~= Seq::<Element>::empty());
                assert(widths(Seq::<Element>::empty()) == 0);
            }
            i += 1;
            continue;
        }
        let n = match (e.min, e.max) {
            (Some(lo), Some(hi)) => {
                if lo != hi {
                    return None;
                }
                lo
            },
            _ => return None,
        };
        if seen {
            after = match after.checked_add(n) {
                Some(s) => s,
                None => return None,
            };
            proof {
                let (s0, s1) = (es.subrange(at + 1, i as int), es.subrange(at + 1, i + 1));
                assert(s1.drop_last() =~= s0);
                assert(s1.last() == e);
            }
        } else {
            before = match before.checked_add(n) {
                Some(s) => s,
                None => return None,
            };
            proof {
                let (s0, s1) = (es.subrange(0, i as int), es.subrange(0, i + 1));
                assert(s1.drop_last() =~= s0);
                assert(s1.last() == e);
            }
        }
        i += 1;
    }
    // A group regex-syntax dropped (`(a){0}`) leaves no element for it.
    if !seen {
        return None;
    }
    proof {
        assert(brackets(es, before as int, after as int)) by {
            assert(0 <= at < es.len());
            assert(es.subrange(at + 1, i as int) =~= es.subrange(at + 1, es.len() as int));
        }
    }
    Some((before, after))
}

/// The group's widths: exactly one element of `es`, at `g`, is a group
/// with no group inside it; every other has no group and one length
/// ([`fixed`]); `before` is the sum of the lengths before `g` and `after`
/// of those after it ([`widths`]). Every match of such a sequence has the
/// group from its start plus `before` to its end less `after`.
spec fn brackets(es: Seq<Element>, before: int, after: int) -> bool {
    exists|g: int|
        0 <= g < es.len() && es[g].group && es[g].groups == 1 && (forall|j: int|
            0 <= j < es.len() && j != g ==> (#[trigger] es[j]).groups == 0) && fixed(es.subrange(0, g))
            && fixed(es.subrange(g + 1, es.len() as int)) && before == widths(es.subrange(0, g)) && after
            == widths(es.subrange(g + 1, es.len() as int))
}

/// Every element of `es` has one length: its least and greatest are the
/// same.
spec fn fixed(es: Seq<Element>) -> bool {
    forall|j: int| 0 <= j < es.len() ==> (#[trigger] es[j]).min is Some && es[j].min == es[j].max
}

/// The sum of the least lengths of `es`.
spec fn widths(es: Seq<Element>) -> int
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        widths(es.drop_last()) + match es.last().min {
            Some(n) => n as int,
            None => 0,
        }
    }
}

/// Whether a one-pass entry of kind `kind` (`Linear::native_entry`, 1 to
/// 6; [`Linear::entry_may`] reads kind 4's closing itself) takes a call
/// with the match options `opts`.
#[inline(always)]
fn entry_takes(kind: u8, opts: u32) -> bool {
    match kind {
        1 | 3 | 5 | 6 => opts & NO_JIT == 0,
        2 => opts & (ANCHORED | NO_JIT) == ANCHORED,
        _ => false,
    }
}

impl Linear {
    /// Whether the one-pass entry (`exec_native`) may take a call with the
    /// match options `opts`: native code was made for the table (an
    /// `Encoded`, whose code is proved; `native::native_of`), and the search's matches
    /// all start at the start offset on a pattern that is not ASCII-only
    /// and wants more than group 0. Any other call goes to the matcher
    /// without the entry's call chain. `PCRE2_NO_JIT` turns the entry away:
    /// upstream documents it as running `pcre2_match` on the interpreter
    /// when the pattern has JIT code (`pcre2_jit_match` drops the bit
    /// first, as upstream's does).
    #[inline(always)]
    pub(crate) fn entry_may(&self, opts: u32) -> bool {
        proof {
            use_type_invariant(self);
        }
        match self.native_entry.get() {
            Some(4) => opts & NO_JIT == 0 && self.asks.counts.load() & ENTRY_CLOSED == 0,
            Some(7) => opts & (!NO_UTF_CHECK | self.refuses) == 0 && self.asks.counts.load() & FAST_OFF == 0,
            Some(k) => entry_takes(*k, opts),
            None => false,
        }
    }

    /// [`Linear::entry_may_jit`]'s `Some(true)` as one load and compare
    /// ([`Linear::ready`]'s word, [`Linear::publish_ready`]): whether the
    /// entry takes a call with the options `opts`, the C API's options
    /// mask and the linear engine's refused options and `never` folded in.
    /// `false` may also be a call the entry takes, before the word is
    /// published: the caller then runs the matcher, which answers the same
    /// (JS3). The word is a routing hint, not a proved fact of the entry:
    /// the entry's own checks (`exec_native`) run again on every call it
    /// takes. A kind 5 or 6 entry's word, while its fast route is on, has
    /// [`FAST`] in its wanted half: it takes no call, and `NativeWord::fast`
    /// reads it without the bit.
    #[inline(always)]
    pub(crate) fn ready(&self) -> u64 {
        proof {
            use_type_invariant(self);
        }
        vstd::atomic_with_ghost!(&self.ready => load(); ghost g => {})
    }

    /// [`Linear::ready`]'s word for the entry's state now: the entry's kind
    /// ([`Linear::native_entry`], [`entry_takes`]), whether a kind 4 entry
    /// was closed, the mapper, and the facts' refused options and `never`.
    fn ready_word(&self) -> u64 {
        proof {
            use_type_invariant(self);
        }
        let base = self.refuses | !crate::options::PUBLIC_MATCH_OPTIONS | NO_JIT;
        if self.jit.get().is_none() {
            NO_MAPPER
        } else if self.never {
            NOT_READY
        } else {
            match self.native_entry.get() {
                Some(1) | Some(3) => base as u64,
                // Kind 7 sends only the calls its route may take there:
                // no option but `PCRE2_NO_UTF_CHECK`, and none to the entry.
                Some(7) => if self.asks.counts.load() & FAST_OFF == 0 {
                    ((!NO_UTF_CHECK | self.refuses) as u64) | FAST | DENSE
                } else {
                    NOT_READY
                },
                Some(5) | Some(6) => if self.asks.counts.load() & FAST_OFF == 0 {
                    (base as u64) | FAST
                } else {
                    base as u64
                },
                // Kind 2 takes only `PCRE2_ANCHORED` calls, which the facts
                // refuse under `PCRE2_MATCH_INVALID_UTF` ([`refused`]).
                Some(2) => if self.refuses & ANCHORED == 0 {
                    ((base | ANCHORED) as u64) | ((ANCHORED as u64) << 32u64)
                } else {
                    NOT_READY
                },
                Some(4) => if self.asks.counts.load() & ENTRY_CLOSED == 0 {
                    base as u64
                } else {
                    NOT_READY
                },
                _ => NOT_READY,
            }
        }
    }

    /// Publishes [`Linear::ready`]'s word for the entry's state now
    /// ([`Linear::ready_word`]). Called after each change of that state.
    ///
    /// Of the state, only [`ENTRY_CLOSED`] and [`FAST_OFF`] change while
    /// match calls race:
    /// [`Linear::native_entry`] is set once, and before its publisher
    /// reads it, and the mapper before any match (`Linear::jit`'s
    /// callers, as upstream's, do not JIT-compile a pattern another thread
    /// matches). A call that read an open kind 4 entry may store its word
    /// after the closing call stored [`NOT_READY`]; it reads the state
    /// again after its store, and both stores and the bit are sequentially
    /// consistent, so it then sees the bit and stores [`NOT_READY`] again.
    /// [`ENTRY_CLOSED`] is never cleared, so that word is the last; so too
    /// for [`FAST_OFF`] and the word without [`FAST`].
    fn publish_ready(&self) {
        proof {
            use_type_invariant(self);
        }
        let w = self.ready_word();
        vstd::atomic_with_ghost!(&self.ready => store(w); ghost g => {});
        let now = self.ready_word();
        if now != w {
            vstd::atomic_with_ghost!(&self.ready => store(now); ghost g => {});
        }
    }

    /// [`Linear::entry_may`] for a C API match call
    /// (`Regex::native_may_jit`): `None` for a pattern never JIT-compiled,
    /// which reads only the mapper's cell, else whether the entry takes the
    /// call (the mapper's cell, then the entry's).
    #[allow(clippy::manual_map)] // Verus takes `match`, not a closure.
    #[inline(always)]
    pub(crate) fn entry_may_jit(&self, opts: u32) -> Option<bool> {
        match self.jit.get() {
            None => None,
            Some(_) => Some(self.entry_may(opts)),
        }
    }

    /// Whether this call waits on the VM (TIER): the automaton is not
    /// built and the pattern has had fewer than [`ENTRY_WINDOW`] such
    /// calls ([`TierCell::call`]). A pattern used a few times (PHP's
    /// compile churn, a one-shot `\p{..}` class) never pays for the
    /// automaton, its tables or its native code; one used more builds them
    /// on its window'th call, as the one-pass entry decides on its
    /// window'th ask (#738). Where the process's patterns have mostly
    /// outlived their windows, a pattern's first call skips it and builds
    /// ([`window_skipped`]). Which engine answers is not observable (JS3),
    /// so the count only moves cost. The count is relaxed: calls racing
    /// the window's may each wait or build.
    #[inline(always)]
    pub(crate) fn waits(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        if !self.built_none() || no_wait() {
            return false;
        }
        let prev = self.tier.call();
        if prev == 0 && window_skipped() {
            self.tier.close();
            return false;
        }
        if prev == ENTRY_WINDOW {
            window_outlived();
        }
        in_window(prev)
    }

    /// Ends the wait (TIER): the next call builds the automaton. A call
    /// whose VM attempt passed the linear engine's worst case
    /// ([`Linear::wait_limit`]), or the caller's depth or heap limit, ends
    /// it at once.
    pub(crate) fn end_wait(&self) {
        proof {
            use_type_invariant(self);
        }
        self.tier.close();
    }

    /// Counts an ask after a deferred Build ([`BUILD_DUE`]) while the
    /// automaton waits: whether it is one of the first [`ENTRY_WINDOW`]
    /// such asks ([`TierCell::ask`]).
    #[inline(always)]
    pub(crate) fn asks_waited(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.tier.ask()
    }

    /// The match calls a waiting call's VM attempt may make before it is
    /// abandoned for the linear engine (TIER's backstop for a pathological
    /// first call): the linear engine's own worst case on the rest of the
    /// subject, its positions times the pattern's expanded size (the
    /// states a position can reach), at least 1.
    pub(crate) fn wait_limit(&self, rest: usize) -> (r: u32) {
        let positions = (rest as u64).saturating_add(1);
        let states = (self.facts.size as u64).saturating_add(1);
        u32::try_from(positions.saturating_mul(states)).unwrap_or(u32::MAX)
    }

    /// The match limit of one driver run of a waiting call: [`Linear::wait_limit`]
    /// for the call, halved under `PCRE2_MATCH_INVALID_UTF`, where the driver
    /// may run the call a second time on the first fragment once the first
    /// run found its end (`driver::Ran::Again`), with a budget of its own.
    /// It stays below [`crate::vm::memo::UPSTREAM_LIMIT`], so a window run
    /// never memoizes: memoization's warm-up restart and exact rerun reset
    /// the match-call count inside an attempt, and the driver's per-call
    /// count would no longer bound the run. So the runs of one call make at
    /// most `wait_limit(rest)` match calls in all.
    pub(crate) fn wait_run_limit(&self, rest: usize) -> (r: u32)
        ensures
            r < crate::vm::memo::UPSTREAM_LIMIT,
    {
        let all = self.wait_limit(rest);
        let run = if self.facts.invalid_utf {
            all / 2
        } else {
            all
        };
        if run >= crate::vm::memo::UPSTREAM_LIMIT {
            crate::vm::memo::UPSTREAM_LIMIT - 1
        } else {
            run
        }
    }

    /// The fast route ([`fast_find`]) ran the native search and the code gave
    /// it back: the pattern's calls go to the entry from then on, its word
    /// published without [`FAST`].
    pub(crate) fn fast_off(&self) {
        proof {
            use_type_invariant(self);
        }
        self.asks.counts.set(FAST_OFF);
        self.publish_ready();
    }

    /// Whether a call after `pcre2_jit_compile` that the one-pass entry did
    /// not take asks for it (`Regex::native_ask`, from the C API's
    /// `run_begun`, [`Linear::ask_entry`]): until the entry is decided.
    #[inline(always)]
    pub(crate) fn entry_pending(&self) -> bool {
        self.entry_done.get().is_none()
    }

    /// Whether the window has decided the entry for the gate's sake: the
    /// asks are done, or they opened the entry with no code (kind 4),
    /// whose asks no longer count the calls the gate rules out.
    #[inline(always)]
    pub(crate) fn gate_decided(&self) -> bool {
        self.entry_done.get().is_some() || matches!(self.native_entry.get(), Some(4))
    }

    /// Whether the window may open the dense route (kind 7) for this
    /// pattern: no groups, and none of the facts [`fast_find`] refuses.
    /// A pattern whose unanchored calls go to the VM ([`Linear::dollar_to_vm`])
    /// does not get it: on a short rest the route walks the dense DFA where
    /// [`exec_n`] without it would hand the call to the VM, and while the
    /// window waits it hands the VM a call the DFA would take without it
    /// (#1582).
    #[inline(always)]
    pub(crate) fn dense_routes(&self) -> bool {
        let f = &self.facts;
        f.captures == 0 && f.synthetic.is_none() && !f.ascii_only && !f.utf && !f.firstline && !self.dollar_to_vm(0)
    }

    /// Whether a call with the match options `opts` goes to the VM for a `$`
    /// under a newline other than LF (CR or NUL; under CRLF, ANY and
    /// ANYCRLF `newline` is LF): the pattern has such a `$`, is not
    /// compiled anchored, and the call is not `PCRE2_ANCHORED`. regex-automata's
    /// reverse DFA, which finds an unanchored match's start, takes a `\n`
    /// for a line end whatever the newline ([`exec_n`]), so [`exec_n`]
    /// sends such a call to the VM unless the dense DFA takes it. Every
    /// other route that would answer it asks this too, so that it answers
    /// as [`exec_n`] does, and the match limit as the VM counts it (JS6,
    /// #1582): the table route ([`table_route`]), the find code
    /// ([`Linear::finds_unanchored`]), the one-pass entry's kind
    /// ([`Linear::entry_kind`]), the entry with no code (kind 4,
    /// [`Linear::ask_entry`]), the dense route ([`Linear::dense_routes`])
    /// and the wide search's table entry ([`exec_wide`]). `opts` is 0 for
    /// what holds of the pattern's calls without options.
    #[inline(always)]
    pub(crate) fn dollar_to_vm(&self, opts: u32) -> bool {
        let f = &self.facts;
        f.dollar && f.newline != b'\n' && !f.anchored && opts & ANCHORED == 0
    }

    /// Whether the dense route is open ([`Linear::native_entry`] 7).
    #[inline(always)]
    pub(crate) fn dense_route(&self) -> bool {
        matches!(self.native_entry.get(), Some(7))
    }

    /// Whether an unanchored group-0 search leaves the dense DFA unbuilt
    /// (counting it): after `pcre2_jit_compile`, for at most
    /// [`ENTRY_WINDOW`] such searches before the window decides the entry
    /// of a pattern the dense route may take, so a route the window opens
    /// builds the tables a short rest walks ([`dense_of`]). A caller whose
    /// calls never ask (`pcre2_substitute`, a few calls) waits no longer,
    /// and the DFA is then built as without the route.
    #[inline(always)]
    fn dense_waits(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        if !(self.jit.get().is_some() && self.dense_routes() && self.native_entry.get().is_none() && self.entry_pending()) {
            return false;
        }
        if self.dense_cell.load() & WAITED >= ENTRY_WINDOW {
            return false;
        }
        self.dense_cell.add(1);
        true
    }

    /// Whether the dense route turns away a call on a rest of `rest` units
    /// before its gate: an unanchored search whose DFA a long rest never
    /// walks ([`LONG_OFF`]).
    #[inline(always)]
    pub(crate) fn dense_declines(&self, rest: usize) -> bool {
        proof {
            use_type_invariant(self);
        }
        rest > DENSE_SHORT_REST && self.dense_cell.load() & LONG_OFF != 0 && self.dense_route()
    }

    /// Notes that the route's unanchored searches never walk a long rest.
    fn long_off(&self) {
        proof {
            use_type_invariant(self);
        }
        self.dense_cell.set(LONG_OFF);
    }

    /// A call the one-pass entry did not take asks for it, with whether
    /// the gate ruled it out (`rejected`) and whether the gate takes the
    /// pattern as anchored (`anchored`, a hint: `exec_native` checks the
    /// automaton's anchoring again). The asks are counted, rejects apart,
    /// and the [`ENTRY_WINDOW`]th decides the entry ([`decide`]), so a
    /// pattern matched a few times (PHP's compile row) makes no code:
    /// nothing, or the automaton, the table and its code now
    /// ([`Linear::build_entry`]), or an entry with no code (kind 4) whose
    /// gate answers the calls it rules out, as a router's patterns see
    /// mostly. Under kind 4 the first ask past the gate makes the code,
    /// and closes the entry when none is made ([`ENTRY_CLOSED`]). An entry
    /// a search opened is decided by its next ask. Out of line and cold,
    /// so that the calls after the decision pay none of it.
    #[cold]
    #[inline(never)]
    pub(crate) fn ask_entry(&self, rejected: bool, anchored: bool) {
        proof {
            use_type_invariant(self);
        }
        match self.native_entry.get() {
            Some(4) => {
                if !rejected {
                    self.build_entry();
                    if self.asks.counts.load() & CODE_MADE == 0 {
                        self.asks.counts.set(ENTRY_CLOSED);
                        self.publish_ready();
                    }
                    let _ = crate::lazy::set(&self.entry_done, ());
                }
                return;
            },
            Some(_) => {
                let _ = crate::lazy::set(&self.entry_done, ());
                return;
            },
            None => {},
        }
        // A Build the window decided while the automaton waited on the VM
        // (TIER, [`BUILD_DUE`]): it waits [`ENTRY_WINDOW`] more asks, or until
        // the automaton is built, so a pattern called a few times makes no
        // native code; the window's asks are the same as before TIER.
        if self.asks.counts.load() & BUILD_DUE != 0 {
            if self.built_none() && !no_wait() && self.asks_waited() {
                return;
            }
            self.build_entry();
            let _ = crate::lazy::set(&self.entry_done, ());
            return;
        }
        // Only asks that see the window open count, so the count passes
        // the window by at most the calls racing this one.
        if self.asks.counts.load() & ASK_COUNT >= ENTRY_WINDOW {
            return;
        }
        let prev = self.asks.counts.add(if rejected { 1 | ASK_REJECT } else { 1 });
        if prev & ASK_COUNT != ENTRY_WINDOW - 1 {
            return;
        }
        let earlier = (prev >> 12u32) & ASK_COUNT;
        assert(earlier <= ASK_COUNT) by {
            assert((prev >> 12u32) & 0xfffu32 <= 0xfffu32) by (bit_vector);
        }
        let rejects = earlier + if rejected { 1u32 } else { 0u32 };
        let f = &self.facts;
        match decide(f.ascii_only || (f.captures == 0 && f.synthetic.is_none()), f.anchored || anchored, ENTRY_WINDOW, rejects) {
            EntryPlan::Nothing => {
                if self.dense_routes() {
                    let _ = crate::lazy::set(&self.native_entry, 7);
                    self.publish_ready();
                }
                let _ = crate::lazy::set(&self.entry_done, ());
            },
            // A pattern whose calls without `PCRE2_ANCHORED` go to the VM
            // ([`Linear::dollar_to_vm`]) gets nothing, as an unanchored one
            // does: kind 4 takes every call once its code is made, and the
            // kind is set once, so it could not become kind 2 (#1582).
            EntryPlan::GateOnly => if self.dollar_to_vm(0) {
                let _ = crate::lazy::set(&self.entry_done, ());
            } else {
                let _ = crate::lazy::set(&self.native_entry, 4);
                self.publish_ready();
            },
            EntryPlan::Build => {
                if self.built_none() && !no_wait() {
                    self.asks.counts.set(BUILD_DUE);
                    return;
                }
                self.build_entry();
                let _ = crate::lazy::set(&self.entry_done, ());
            },
        }
    }

    /// [`Linear::ask_entry`] under the build claim: an ask while another
    /// thread holds it is not made, so it does not wait on that thread's
    /// build (#1258); the next ask is.
    pub(crate) fn ask_entry_now(&self, rejected: bool, anchored: bool) {
        if self.claim_builds() {
            self.ask_entry(rejected, anchored);
            self.release_builds();
        }
    }

    /// Notes that the table's native code was made (`native::native_of`),
    /// before any caller of that build sees it.
    pub(crate) fn note_code(&self) {
        proof {
            use_type_invariant(self);
        }
        self.asks.counts.set(CODE_MADE);
    }

    /// The entry's build: the automaton if no search has built it, and for
    /// a pattern the entry takes, the one-pass table (as the
    /// [`ENTRY_WINDOW`]th capture search would, #677) and its native code,
    /// which the table's run here makes ([`run_table`]: the asks have
    /// reached the window, [`table_code_due`]). The entry's unanchored calls on short
    /// subjects run only the code made here, and the matcher runs such a
    /// pattern's table only on its tries (`TRIES_MIN_REST`), so no search
    /// of theirs would make it.
    #[allow(clippy::single_match)] // Verus takes `match`, not `if let`.
    fn build_entry(&self) {
        match self.regex() {
            Some(b) => {
                if self.entry_kind(b, false) != 0 {
                    match built_table(self, b, true) {
                        Some(Some(op)) => {
                            // This run of the table makes its code
                            // (`native::native_of`, S-op1-3); the empty
                            // subject's answer is not read.
                            if op.slots <= onepass::SLOTS {
                                let mut slots = [UNSET; onepass::SLOTS];
                                let _ = run_table(op, b, &[], 0, &mut slots, self);
                            } else {
                                let mut slots = [UNSET; onepass::WIDE];
                                let _ = run_table(op, b, &[], 0, &mut slots, self);
                            }
                        },
                        _ => {},
                    }
                }
            },
            None => {},
        }
    }

    /// Whether a search of this pattern that wants groups goes to
    /// [`cap_pre`] ([`Linear::cap`]): one load and a branch.
    #[inline(always)]
    pub(crate) fn cap_on(&self) -> bool {
        #[cfg(test)]
        if affine_tests::cap_off() {
            return false;
        }
        self.cap.on.load(Ordering::Relaxed) != 0
    }

    /// Whether a capture search of this pattern asks the table route
    /// ([`exec_route`]): until the route is decided off. One load and a
    /// branch.
    #[inline(always)]
    pub(crate) fn route_open(&self) -> bool {
        self.route_word() & ROUTE_OFF == 0
    }

    /// [`Linear::route`]'s word.
    #[inline(always)]
    fn route_word(&self) -> u32 {
        proof {
            use_type_invariant(self);
        }
        self.route.load()
    }

    /// Decides the table route on or off, from the pattern's first capture
    /// search ([`table_route`]).
    fn route_decide(&self, on: bool) {
        proof {
            use_type_invariant(self);
        }
        self.route.set(
            if on {
                ROUTE_ON
            } else {
                ROUTE_OFF
            },
        );
    }

    /// Counts a call the table route answered or turned away, and turns the
    /// route off once [`ROUTE_DECLINES`] or more calls were turned away and
    /// they are more than half the answers. Counting stops at
    /// [`ROUTE_SETTLED`] answers; racing calls may lose a count, which only
    /// moves when the route is decided.
    fn route_note(&self, answered: bool) {
        proof {
            use_type_invariant(self);
        }
        let s = self.route.load();
        if s & ROUTE_OFF != 0 || s & ROUTE_ANSWERS >= ROUTE_SETTLED {
            return;
        }
        let prev = self.route.add(
            if answered {
                1
            } else {
                ROUTE_DECLINE
            },
        );
        let ans = prev & ROUTE_ANSWERS;
        let dec = (prev >> 16u32) & 0x3fffu32;
        assert(ans <= 0xffffu32 && dec <= 0x3fffu32) by (bit_vector)
            requires
                ans == prev & 0xffffu32,
                dec == (prev >> 16u32) & 0x3fffu32,
        ;
        let (ans, dec) = if answered {
            (ans + 1, dec)
        } else {
            (ans, dec + 1)
        };
        if dec >= ROUTE_DECLINES && dec * 2 > ans {
            self.route.set(ROUTE_OFF);
        }
    }

    /// Whether the unanchored search's native code was made for the entry
    /// (JF1; [`Linear::native_entry`] 3).
    #[inline(always)]
    pub(crate) fn entry_finds(&self) -> bool {
        matches!(self.native_entry.get(), Some(3 | 5))
    }

    /// The one-pass entry's kind for `b`, the pattern's automaton
    /// ([`Linear::native_entry`]): 0 for a pattern it never takes, else 1
    /// or 2 by where its matches start, or 3 with `find`, the unanchored
    /// search's native code, when that may answer.
    fn entry_kind(&self, b: &Built, find: bool) -> u8
        requires
            *b == built_of(self),
    {
        let f = &self.facts;
        let shape = shape_of(b, Ghost(self));
        // A line-start pattern whose groups come from the span: its searches
        // are match-only ([`exec_native`] turns them away), so an open
        // entry would only add a try to each call.
        if f.captures == 0 && shape.every_group_set && f.synthetic.is_none() && self.dense_routes() {
            7
        } else if f.ascii_only || (f.captures == 0 && shape.every_group_set && f.synthetic.is_none())
            || (shape.line_start && cap_state(b).is_some()) {
            0
        } else if f.anchored || shape.start_anchored && !self.dollar_to_vm(0) {
            // 6 is 1 with the fast route ([`fast_find`]'s anchored arm).
            if !f.utf && !f.firstline && !shape.unit_starts && !self.wide { 6 } else { 1 }
        } else if find && !f.utf && !f.firstline && !shape.unit_starts {
            // 5 is 3 with the fast route ([`fast_find`]), whose search has
            // [`onepass::SLOTS`] slots.
            if f.synthetic.is_none() && !self.wide { 5 } else { 3 }
        } else {
            // Also a start-anchored pattern whose unanchored calls go to the
            // VM ([`Linear::dollar_to_vm`]; it has no find code,
            // [`Linear::finds_unanchored`]): kind 2 takes only
            // `PCRE2_ANCHORED` calls, the ones [`exec_n`] keeps (#1582).
            2
        }
    }

    /// Whether `b`, the pattern's automaton, gets the unanchored search's
    /// native code (JF1, `native::native_of`): its matches need not start
    /// at the start offset, and its searches try every position (not UTF,
    /// where a continuation unit is not tried). A pattern whose unanchored
    /// calls go to the VM ([`Linear::dollar_to_vm`]) gets none: the VM's
    /// match limit counts more than the linear engine's one call per
    /// position, and a call answered here would part from `pcre2_match`
    /// with no native code at a tight limit (JS6, #1582).
    fn finds_unanchored(&self, b: &Built) -> bool
        requires
            *b == built_of(self),
    {
        let f = &self.facts;
        !f.anchored && !shape_of(b, Ghost(self)).start_anchored && !f.utf && !f.firstline && !self.dollar_to_vm(0)
    }

    /// Opens the one-pass entry ([`Linear::native_entry`]) for `b`, the
    /// pattern's automaton, once its native code was made
    /// (`native::native_of`; only an `Encoded`, whose code is proved, is
    /// mapped, `Mapper::map`).
    fn set_entry(&self, b: &Built, find: bool)
        requires
            *b == built_of(self),
    {
        let _ = crate::lazy::set(&self.native_entry, self.entry_kind(b, find));
        self.publish_ready();
    }
}

impl Linear {
    /// The refused options, and whether no call runs here, are the facts'
    /// ([`refused_options`], [`never_runs`]).
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.refuses == refused(self.facts)
        &&& self.never == never_spec(self.facts)
        &&& self.asks.wf()
        &&& self.try_profile.wf()
        &&& self.dense_cell.wf()
        &&& self.first.wf()
        &&& self.builds.wf()
        &&& self.route.wf()
        &&& self.tier.wf()
        &&& self.required matches Some(u) ==> self.req_path@ matches Some(m) && paths_hold(m, u)
        &&& self.ready.well_formed()
        &&& ir_ok(&self.ir)
        &&& reach_ok(&self.checked@, self.facts)
    }

    /// The IR the check lowered, which the facts speak of: the facts'
    /// `ascii_reach` bitmap holds what each node of it the lowering's walk
    /// reached consumes (the type invariant's `reach_ok`; a caller here
    /// gets it with `use_type_invariant` and `reveal(reach_ok)`).
    pub(crate) closed spec fn checked(&self) -> Ir {
        self.checked@
    }

    /// Whether this is the pattern's first search to take a search state
    /// ([`take_slot`]): the one call that finds [`Linear::first`] clear
    /// and sets it. The later calls only load it.
    #[inline(always)]
    fn first_search(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.first.load() == 0 && self.first.set(1) == 0
    }

    /// Takes the pattern's build claim: whether no other thread holds it.
    /// A search that does not get it goes back to `engine::exec_in`, whose
    /// VM answers it under TIER's backstop (TI1), or else waits for the
    /// build: so threads that start on the same patterns at once do not
    /// all queue behind one build, and each call answers as with no other
    /// thread (#1258). Only a routing hint: no contract reads it. A build
    /// that unwinds keeps the claim, and the pattern's later builds are
    /// waited for.
    fn claim_builds(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.builds.load() & BUILDING == 0 && self.builds.set(BUILDING) & BUILDING == 0
    }

    /// Gives the claim [`Linear::claim_builds`] took back.
    fn release_builds(&self) {
        proof {
            use_type_invariant(self);
        }
        self.builds.clear(BUILDING);
    }

    /// A one-pass table of the pattern searches with [`onepass::WIDE`]
    /// slots ([`Linear::wide`]): its calls run [`exec_wide`] where
    /// [`exec`] declines them.
    pub(crate) fn wide(&self) -> bool {
        self.wide
    }

    /// The lowering's facts.
    pub(crate) closed spec fn spec_facts(&self) -> Facts {
        self.facts
    }

    /// The required code unit and its other case.
    pub(crate) closed spec fn spec_required(&self) -> Option<(u8, u8)> {
        self.required
    }

    /// The VM program's paths the required unit was confirmed over
    /// ([`Linear::req_path`]).
    pub(crate) closed spec fn spec_req_path(&self) -> Option<Paths> {
        self.req_path@
    }

    /// Keeps the VM's required unit `required` where it is confirmed over
    /// the VM's program `prog` (`vm::starts::req_check`), which WT1 covers
    /// (`wt_check`): every path of `prog` to "matched" consumes the unit or
    /// its other case. A unit the check does not confirm (one of a counted
    /// group repeat, which `A` may leave early, or of a repeated multi-unit
    /// UTF character, whose run `A` does not read) is dropped: the search
    /// then runs without the check, which costs only the scan it saves.
    /// `agreement_premises` reads the recorded paths as those of the
    /// program the pattern's VM runs, which S-le1-1 takes on trust: the
    /// caller passes that program (`engine::compile`, the one call).
    // Kept out of line, as `set_program` is.
    #[inline(never)]
    pub(crate) fn prove_required<U: CodeUnit>(&mut self, prog: &crate::vm::Program<U>, required: Option<(u8, u8)>)
        ensures
            final(self).spec_facts() == old(self).spec_facts(),
            final(self).checked() == old(self).checked(),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.required = None;
        if let Some(pair) = required {
            if crate::vm::starts::wt_check(prog) && crate::vm::starts::req_check(prog, pair) {
                proof {
                    lemma_vm_paths(*prog, pair);
                }
                self.req_path = Ghost(Some(vm_paths(*prog)));
                self.required = Some(pair);
            }
        }
    }

    /// The automaton, built on first use ([`Linear::build`]).
    ///
    /// Trusted (S-s4-20): `OnceLock::get_or_init`.
    #[verifier::external_body]
    fn regex(&self) -> (r: Option<&Built>)
        ensures
            r matches Some(b) ==> *b == built_of(self),
    {
        crate::lazy::get_or_init(&self.regex, || self.build()).as_ref()
    }

    /// [`Linear::regex`] for a search: `Err` while another thread holds
    /// the build claim ([`Linear::claim_builds`]) and the automaton is not
    /// built, unless the search waits for it (`block`, #1258).
    #[inline(always)]
    fn regex_now(&self, block: bool) -> (r: Result<Option<&Built>, ()>)
        ensures
            r matches Ok(Some(b)) ==> *b == built_of(self),
    {
        if block || !self.built_none() {
            Ok(self.regex())
        } else {
            self.regex_claimed()
        }
    }

    /// [`Linear::regex_now`] before the automaton is built: built here
    /// under the build claim, or `Err` without it.
    #[cold]
    #[inline(never)]
    fn regex_claimed(&self) -> (r: Result<Option<&Built>, ()>)
        ensures
            r matches Ok(Some(b)) ==> *b == built_of(self),
    {
        if !self.claim_builds() {
            return Err(());
        }
        let r = self.regex();
        self.release_builds();
        Ok(r)
    }

    /// The automaton, built from the `Hir`, which is lowered then too
    /// (#343). This is the one place the automaton is made: the forward
    /// NFA's counts ([`nfa_counts`]) are taken from the `Hir` here, which
    /// [`Built`] does not keep; the builds that wait for their first use
    /// lower it again ([`Linear::hir_again`]). It takes the mapper
    /// `pcre2_jit_compile` recorded ([`Linear::jit`]), so that its searches
    /// can make native code.
    // (`match` for `?`: the verified code is written in the forms Verus specifies.)
    #[allow(clippy::question_mark)]
    fn build(&self) -> Option<Built> {
        proof {
            use_type_invariant(self);
            reveal(ir_ok);
        }
        // The check that made this `Linear` took the same path through the
        // same IR and tables, so this lowers; `None` (memory) means the VM,
        // as a refused build does.
        let lowered = match lower::lower(&self.ir, &self.tables) {
            Some(l) => l,
            None => return None,
        };
        check_facts(&lowered.facts, &self.facts);
        let facts = lowered.facts;
        let spans = (lowered.min_len, lowered.whole_max);
        let hir = lowered.hir;
        let meta = meta_cell(self.facts.newline, self.id);
        let counts = nfa_counts(&hir);
        // The PikeVM's search state grows with states times slots, not
        // with the subject: past the cap the VM runs the pattern.
        if let Some(c) = counts {
            if bound_terms(c.slots, c)[1] > PIKEVM_CAP {
                return None;
            }
        }
        let (states_bound, capture_slots) = match meta_start(&meta, &hir, self.facts.size, counts) {
            Some(s) => s,
            None => return None,
        };
        let unit_starts = self.facts.utf && !hir.properties().is_utf8();
        let every_group_set = every_group_set(&hir, self.facts.captures);
        let cap = cap_new(&hir, self.facts.captures, every_group_set, facts.line_start);
        let cap_some = cap.is_some();
        if cap_some {
            self.cap.on.store(1, Ordering::Relaxed);
        }
        let brackets = brackets_of(top_elements(&hir), self.facts.captures, self.facts.synthetic);
        let span_groups = brackets.is_some() || cap_some;
        let wide_lead = self.facts.utf && class::leads_wide(&self.ir);
        let overlap = overlap_past(&hir, self.facts.utf && !facts.invalid_utf);
        let shape = shape_of_build(
            unit_starts,
            states_bound,
            capture_slots,
            every_group_set,
            &facts,
            counts,
            spans,
            wide_lead,
            span_groups,
            overlap,
        );
        Some(new_built(self.id, shape, meta, self.jit.get(), brackets, hir, Arc::new(cap)))
    }

    /// The `Hir` the automaton was built from, lowered again from the kept
    /// IR for the builds that wait for their first use: the meta engine
    /// ([`meta_ready`]), the one-pass table ([`built_table`]) and the dense
    /// DFA ([`dense_first`]). [`Built`] does not keep it (#2540). `None`
    /// when memory runs out, and that build then fails as a refused one
    /// does: the search runs on the VM.
    fn hir_again(&self) -> Option<Hir> {
        proof {
            use_type_invariant(self);
            reveal(ir_ok);
        }
        match lower::lower(&self.ir, &self.tables) {
            Some(l) => Some(l.hir),
            None => None,
        }
    }

    /// The automaton if a search or the entry's ask has built it, without
    /// building it: the one-pass entry's ([`exec_native`]), which runs
    /// before the C API prepares the thread for a `RandomState`
    /// (`cg-pcre2-capi`'s `cancel.rs`), so it must build nothing. An entry
    /// opened with no code (kind 4) finds none until a call past its gate
    /// asks, after the prepare, and `None` sends the call there.
    ///
    /// Trusted (S-s4-20, as [`Linear::regex`]): `OnceLock::get`.
    #[verifier::external_body]
    #[inline(always)]
    fn built(&self) -> (r: Option<&Built>)
        ensures
            r matches Some(b) ==> *b == built_of(self),
    {
        self.regex.get().and_then(Option::as_ref)
    }

    /// Whether the automaton is not built yet (TIER).
    #[inline(always)]
    pub(crate) fn built_none(&self) -> bool {
        self.regex.get().is_none()
    }

    /// The one-pass table, built now if it is not yet; `None` when the
    /// pattern has none.
    #[verifier::external_body]
    #[cfg(test)]
    pub(crate) fn onepass_table(&self) -> Option<&onepass::OnePass> {
        self.regex().and_then(|b| built_table(self, b, true).flatten())
    }

    /// The slots of the one-pass table the searches built, if they built
    /// one; builds nothing.
    #[verifier::external_body]
    #[cfg(test)]
    pub(crate) fn onepass_built_slots(&self) -> Option<usize> {
        self.built()?.onepass.get()?.as_ref().map(|t| t.slots)
    }

    /// The pattern's explicit groups and its synthetic group (the lowering's
    /// facts), which [`Linear::wide`] is decided from.
    #[verifier::external_body]
    #[cfg(test)]
    pub(crate) fn groups(&self) -> (u32, Option<u32>) {
        (self.facts.captures, self.facts.synthetic)
    }

    /// The IR the program keeps ([`Pending::finish`]), which the VM's
    /// prefilter makes the literal facts from (`engine::compile`).
    pub(crate) fn ir(&self) -> &Ir {
        &self.ir
    }

    /// Keeps the read of the one-pass matcher's NFA from the VM's program,
    /// for a pattern with groups or a synthetic one (OP1 layer B), which
    /// [`Linear::read_vm`] makes when the table is first built: a pattern
    /// called a few times never builds the table.
    // Kept out of line: its one caller is `engine::finish_tail`'s cold
    // linear-program arm, and inlined there it grows finish_tail's frame,
    // and the spills on its hot path cost every compile.
    #[inline(never)]
    pub(crate) fn set_program<U: CodeUnit>(&mut self, prog: &crate::vm::Program<U>)
        ensures
            final(self).spec_facts() == old(self).spec_facts(),
            final(self).checked() == old(self).checked(),
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.facts.captures == 0 && self.facts.synthetic.is_none() {
            return;
        }
        // Compile-time `PCRE2_ENDANCHORED` is not in the program's instructions:
        // the VM applies it as each match ends, and the lowering appends `\z`
        // to the `Hir` ([`lower::lower`]). A table read from the program would
        // lack it, so meta's NFA, which has the `\z`, builds the table.
        if self.ir.options.compile & ENDANCHORED != 0 {
            return;
        }
        // A program the read refuses before its first instruction is not
        // copied.
        if !vm_nodes::admits(prog, self.facts.synthetic) {
            return;
        }
        // Left without one when memory runs out, as for a program
        // `admits` refuses.
        self.vm_prog = vm_nodes::narrowed(prog);
    }

    /// The one-pass matcher's NFA read from the VM's program:
    /// [`vm_nodes::nodes_of`] over the copy [`Linear::set_program`] kept.
    /// The table's build makes it and drops it ([`built_table`]), so it is
    /// not kept beside the table (#2541).
    fn read_vm(&self) -> Option<onepass::Read> {
        match &self.vm_prog {
            Some(prog) => {
                let ascii = lower::ascii_word(&self.tables);
                vm_nodes::nodes_of(prog, self.facts.newline, self.facts.synthetic, ascii, self.facts.utf_dot, self.facts.invalid_utf)
            },
            None => None,
        }
    }

    /// Whether a pattern too large for [`TRIES_MAX_SIZE`] tries start
    /// positions ([`Linear::tries_big`]): while its profile is open (its
    /// first [`ENTRY_WINDOW`] rounds of tries), and after it if most rounds
    /// found the match ([`try_decision`]).
    ///
    /// The profile is a hint: which positions a search tries never changes
    /// its answer, so no contract reads it.
    #[inline(always)]
    pub(crate) fn tries_profiled(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.tries_big && self.try_profile.load() & TRY_OFF == 0
    }

    /// Counts a round of tries on a pattern too large for
    /// [`TRIES_MAX_SIZE`] (`paid`: the tries found the match), and on the
    /// window's round decides ([`try_decision`]): the tries stay only when
    /// they found the match in most of the window's rounds (5 of 8), as on
    /// a pattern whose start positions start its matches (one line per
    /// match, pl); they stop when they did not, as on a rule set's scans of
    /// ordinary text, whose common start positions seldom start a match.
    ///
    /// The decision is made once per compiled pattern and never reopens:
    /// a pattern whose traffic changes after its first rounds keeps what
    /// they showed. That costs only time, bounded per search by the slot's
    /// backoff (`Backoff`), never an answer: the tries find what the
    /// search would.
    #[cold]
    pub(crate) fn note_try(&self, paid: bool) {
        proof {
            use_type_invariant(self);
        }
        if self.try_profile.load() & (TRY_ON | TRY_OFF) != 0 {
            return;
        }
        let step: u32 = if paid {
            1
        } else {
            1 | TRY_FAIL
        };
        assert(step == try_step(paid));
        let before = self.try_profile.add(step);
        let decided = try_decision(before.wrapping_add(step));
        if decided != 0 {
            self.try_profile.set(decided);
        }
    }

    /// Gives the search the VM's start-of-match facts in bytes (`opt`),
    /// the newline convention, and whether the study anchors the pattern.
    pub(crate) fn set_starts(&mut self, opt: StartOpt<u8>, newline: Newline, study_anchored: bool)
        ensures
            final(self).spec_facts() == old(self).spec_facts(),
            final(self).checked() == old(self).checked(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let f = &self.facts;
        let picked = (opt.first.is_some() || opt.startline || opt.bitmap.is_some()) && !study_anchored && !f.anchored
            && !f.firstline;
        self.tries = picked && f.size <= TRIES_MAX_SIZE;
        self.tries_big = picked && f.size > TRIES_MAX_SIZE;
        self.starts = opt;
        self.newline = newline;
    }

    /// Whether a match with `options` runs here; `pattern` holds the
    /// pattern's `(*NOTEMPTY)` items and `(*LIMIT_MATCH=)`.
    pub(crate) fn accepts(&self, options: &MatchOptions, pattern: &PatternFacts) -> (r: bool)
        ensures
            r ==> runs_with(options.options, self.spec_facts(), pattern.notempty || pattern.notempty_atstart),
    {
        self.usable(options, pattern, true).is_some()
    }

    /// Whether a call with `options` passes the checks [`Linear::usable`]
    /// makes before the automaton (TIER asks before the automaton is built:
    /// a call that does not is the VM's); `pattern` as there.
    #[inline(always)]
    pub(crate) fn takes(&self, options: &MatchOptions, pattern: &PatternFacts) -> (r: bool)
        ensures
            r ==> runs_with(options.options, self.spec_facts(), pattern.notempty || pattern.notempty_atstart),
    {
        // One call per position (design 7): a limit of 0 goes to the VM,
        // which trips it at the first start position it tries.
        let match_limit = pattern.match_limit.map_or(options.limits.match_limit, |l: u32| l.min(options.limits.match_limit));
        // So does a depth limit of 0 or 1 ([`depth_trips`]).
        let depth_zero = depth_trips(options, pattern);
        // Under MATCH_INVALID_UTF an empty match, an anchored search and
        // FIRSTLINE (which the VM applies again in each fragment) are the
        // VM's ([`Facts::invalid_utf`]): `refuses` has `PCRE2_ANCHORED` then,
        // and `never` the rest, both folded when the pattern was compiled.
        if options.options & self.refuses != 0 || self.never || self.facts.nullable && (pattern.notempty
            || pattern.notempty_atstart) || match_limit == 0 || depth_zero || !self.lower_fits(options, pattern) {
            return false;
        }
        proof {
            use_type_invariant(self);
            lemma_runs_with(options.options, self.facts, pattern.notempty || pattern.notempty_atstart);
        }
        true
    }

    /// What the check counted for the lowering's `Hir`, in KiB
    /// ([`Linear::lower_kib`]).
    pub(crate) closed spec fn spec_lower_kib(&self) -> u32 {
        self.lower_kib
    }

    /// Whether the lowering's `Hir` fits a call's heap limit (#2070): the
    /// lower of `options`' and the pattern's `(*LIMIT_HEAP=)`, in KiB, is
    /// at least what the check counted ([`Linear::lower_kib`]). The
    /// automaton is built from the `Hir` on a call the engine takes, inside
    /// that call, so a call it does not fit goes to the VM, built or not:
    /// which engine answers does not depend on earlier calls.
    #[inline(always)]
    pub(crate) fn lower_fits(&self, options: &MatchOptions, pattern: &PatternFacts) -> (r: bool)
        ensures
            r == (options.limits.heap_limit >= self.spec_lower_kib() && (pattern.heap_limit matches Some(l) ==> l
                >= self.spec_lower_kib())),
    {
        // (`lowest(..) >= self.lower_kib`, in the forms Verus specifies.)
        options.limits.heap_limit >= self.lower_kib && match pattern.heap_limit {
            Some(l) => l >= self.lower_kib,
            None => true,
        }
    }

    /// [`Linear::usable`] with `build` for a search ([`exec_n`]): `Err`
    /// while another thread builds the automaton ([`Linear::regex_now`]).
    #[inline(always)]
    fn usable_now(&self, options: &MatchOptions, pattern: &PatternFacts, block: bool) -> (r: Result<Option<&Built>, ()>)
        ensures
            r matches Ok(Some(b)) ==> *b == built_of(self),
            r matches Ok(Some(_)) ==> runs_with(options.options, self.spec_facts(), pattern.notempty || pattern.notempty_atstart),
    {
        if !self.takes(options, pattern) {
            return Ok(None);
        }
        self.regex_now(block)
    }

    /// [`Linear::accepts`], with the automaton when it does: built now if
    /// `build`, else only if it was ([`Linear::built`]).
    #[inline(always)]
    fn usable(&self, options: &MatchOptions, pattern: &PatternFacts, build: bool) -> (r: Option<&Built>)
        ensures
            r matches Some(b) ==> *b == built_of(self),
            r is Some ==> runs_with(options.options, self.spec_facts(), pattern.notempty || pattern.notempty_atstart),
    {
        if !self.takes(options, pattern) {
            return None;
        }
        if build {
            self.regex()
        } else {
            self.built()
        }
    }
}

// ---- Driver-level agreement (LE1 (b)) ----
//
// What the VM driver's search reports, over the attempts it makes, and
// the premises under which `exec` reports the same. The attempts are the
// automaton's (S-le1-1): the VM's attempt at a position is taken to be
// the automaton's anchored leftmost-first match there, with the end moved
// back to a synthetic group's start (a tail `$` or `\Z` that consumed the
// final newline) and every group clipped to that end. That attempt-level
// equality stays a seam, whose evidence is the fuzz harness's
// linear-against-VM property (`check_linear`); what is proved is the
// driver's part: which attempt is reported, and how.

/// The automaton `linear` builds on first use (`Linear::regex`, S-le1-1): the
/// one whose attempts [`ra_end`] and the rest describe.
uninterp spec fn built_of(linear: &Linear) -> Built;

/// The end of the match `linear`'s automaton finds anchored at `p` of
/// `subject`, leftmost-first, if it finds one (S-le1-1).
pub(crate) uninterp spec fn ra_end(linear: &Linear, subject: Seq<u8>, p: int) -> Option<int>;

/// Group `g`'s span in that match (S-le1-1).
pub(crate) uninterp spec fn ra_group(linear: &Linear, subject: Seq<u8>, p: int, g: int) -> Option<(int, int)>;

/// The automaton's matches may start on a continuation unit
/// (`Shape::unit_starts`, S-le1-1).
pub(crate) uninterp spec fn ra_unit_starts(linear: &Linear) -> bool;

/// Group `g`'s span in the slot's last capture search (S-le1-1).
uninterp spec fn slot_group(slot: &Slot, g: int) -> Option<(int, int)>;

/// `input` is anchored (S-le1-1).
#[allow(unreachable_pub)]
pub uninterp spec fn input_anchored(input: &Input<'_>) -> bool;

/// Unit `q` of `s` is a continuation unit.
pub(crate) open spec fn cont(s: Seq<u8>, q: int) -> bool {
    0 <= q < s.len() && vstd::utf8::is_continuation_byte(s[q])
}

/// A newline unit `nl` is in `s` from `start` to before `q`.
pub(crate) open spec fn newline_between(s: Seq<u8>, start: int, q: int, nl: u8) -> bool {
    exists|k: int| start <= k < q && k < s.len() && s[k] == nl
}

/// The VM's match at `p`, from the automaton's (S-le1-1): its end, moved
/// back to the synthetic group's start when that group is set.
pub(crate) open spec fn vm_end(linear: &Linear, s: Seq<u8>, p: int) -> Option<int> {
    match ra_end(linear, s, p) {
        None => None,
        Some(e) => Some(
            match linear.spec_facts().synthetic {
                Some(g) => match ra_group(linear, s, p, g as int) {
                    Some(span) => span.0,
                    None => e,
                },
                None => e,
            },
        ),
    }
}

/// The VM's ovector pair `g` for its match at `p` (the driver's
/// `fill_ovector`): pair 0 is the match, every other group its span
/// clipped to the match's end, or unset.
pub(crate) open spec fn vm_pair(linear: &Linear, s: Seq<u8>, p: int, g: int) -> (int, int) {
    let end = match vm_end(linear, s, p) {
        Some(e) => e,
        None => p,
    };
    if g == 0 {
        (p, end)
    } else {
        match ra_group(linear, s, p, g) {
            None => (UNSET as int, UNSET as int),
            Some(span) => (
                if span.0 < end {
                    span.0
                } else {
                    end
                },
                if span.1 < end {
                    span.1
                } else {
                    end
                },
            ),
        }
    }
}

/// The VM is anchored: `PCRE2_ANCHORED` in the pattern's options
/// (`PCRE2_INFO_ALLOPTIONS`, which holds the compile options and the
/// study's implicit anchoring) or the match's. `driver::run_inner` also
/// reads the program's compile options, whose `PCRE2_ANCHORED` is in the
/// facts (`engine::Program::anchoring_in_facts`, which `compile` ensures).
pub(crate) open spec fn vm_anchored(pattern: &PatternFacts, options: &MatchOptions) -> bool {
    pattern.anchored || options.options & ANCHORED != 0
}

/// The linear engine is anchored (`exec`'s `anchored`).
pub(crate) open spec fn lin_anchored(linear: &Linear, options: &MatchOptions) -> bool {
    linear.spec_facts().anchored || options.options & ANCHORED != 0
}

/// The VM's bumpalong loop makes an attempt at `q` (driver.rs,
/// `Search::bumpalong`, design 4.3): the start offset, and unless
/// anchored each later position that is not a continuation unit in UTF
/// mode (`next_char`), none past the offset limit, and under
/// `PCRE2_FIRSTLINE` none past the first newline. The start-of-match
/// optimizations skip only positions where the attempt fails (SO1).
pub(crate) open spec fn vm_tries(
    linear: &Linear,
    pattern: &PatternFacts,
    s: Seq<u8>,
    start: int,
    options: &MatchOptions,
    q: int,
) -> bool {
    let f = linear.spec_facts();
    let anchored = vm_anchored(pattern, options);
    let limit = options.limits.offset_limit;
    &&& start <= q <= s.len()
    &&& (q == start || (!anchored && !(f.utf && cont(s, q))))
    &&& (limit == UNSET || q <= limit)
    &&& (f.firstline && !anchored ==> !newline_between(s, start, q, f.newline))
}

/// The VM's attempt at `q` matches: it finds a match, and not an empty
/// one that `PCRE2_NOTEMPTY` (anywhere) or `PCRE2_NOTEMPTY_ATSTART` (at
/// the start offset) rejects, or their `(*NOTEMPTY)` items.
pub(crate) open spec fn vm_matches(
    linear: &Linear,
    pattern: &PatternFacts,
    s: Seq<u8>,
    start: int,
    options: &MatchOptions,
    q: int,
) -> bool {
    let notempty = options.options & NOTEMPTY != 0 || pattern.notempty;
    let atstart = options.options & NOTEMPTY_ATSTART != 0 || pattern.notempty_atstart;
    vm_end(linear, s, q) matches Some(e) && !(e == q && (notempty || (atstart && q == start)))
}

/// The VM's CRLF advance skips `q` (design 4.3, `Search::crlf_skip`): an
/// LF right after a CR, past the start offset, under a newline of more
/// than one unit in a pattern with no explicit CR or LF ([`Facts::crlf`]).
/// The bumpalong loop steps over it after a failed attempt at the CR; the
/// start-of-match optimizations may still try it.
/// Opaque, so the routes that check it do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn crlf_skips(f: Facts, s: Seq<u8>, start: int, q: int) -> bool {
    f.crlf && start < q < s.len() && s[q - 1] == 0x0du8 && s[q] == 0x0au8
}

/// [`crlf_skips`]: such a match goes to the VM.
#[inline(always)]
fn crlf_skipped(f: &Facts, subject: &[u8], start: usize, q: usize) -> (r: bool)
    ensures
        r == crlf_skips(*f, subject@, start as int, q as int),
{
    reveal(crlf_skips);
    f.crlf && start < q && q < subject.len() && subject[q - 1] == b'\r' && subject[q] == b'\n'
}

/// The VM's search reports the match at `p`: the first attempt that
/// matches, at a position the CRLF advance does not skip ([`crlf_skips`]),
/// so it is tried whether or not the positions skipped are.
pub(crate) open spec fn vm_finds(
    linear: &Linear,
    pattern: &PatternFacts,
    s: Seq<u8>,
    start: int,
    options: &MatchOptions,
    p: int,
) -> bool {
    &&& vm_tries(linear, pattern, s, start, options, p)
    &&& vm_matches(linear, pattern, s, start, options, p)
    &&& !crlf_skips(linear.spec_facts(), s, start, p)
    &&& forall|q: int|
        start <= q < p && vm_tries(linear, pattern, s, start, options, q) ==> !vm_matches(
            linear,
            pattern,
            s,
            start,
            options,
            q,
        )
}

/// The VM's search reports no match: no attempt matches.
pub(crate) open spec fn vm_fails(
    linear: &Linear,
    pattern: &PatternFacts,
    s: Seq<u8>,
    start: int,
    options: &MatchOptions,
) -> bool {
    forall|q: int| vm_tries(linear, pattern, s, start, options, q) ==> !vm_matches(linear, pattern, s, start, options, q)
}

/// The premises of the agreement, each a fact about the automaton's
/// attempts that the driver's bookkeeping does not establish:
///
/// - S-le1-2, UTF-8 matches: an automaton whose matches do not start on
///   continuation units (`unit_starts` clear, its `Hir` UTF-8) matches
///   only empty at one past the start offset.
/// - S-le1-3, empty matches: a pattern the lowering found not nullable
///   (`Facts::nullable`, its shortest match) has no empty match.
/// - S-le1-4, implicit anchoring (#375): where the VM and the linear
///   engine disagree on anchoring (the study anchors a pattern that
///   starts with `.*` or `\p{Any}*`; `\G` anchors the linear engine), an
///   attempt that matches at a position the unanchored one tries means
///   the attempt at the start offset matches.
/// - The required unit (#371), which [`Linear::prove_required`] keeps only
///   where it confirmed it over the VM's program: S-le1-1's attempt-level
///   equality, read through SO1's WT1, that the VM's attempt at `q`
///   matching to `e` is a path of the VM's program from `q` to `e`
///   ([`on_path`]); every such path holds the unit ([`paths_hold`]).
pub(crate) open spec fn agreement_premises(
    linear: &Linear,
    pattern: &PatternFacts,
    s: Seq<u8>,
    start: int,
    options: &MatchOptions,
) -> bool {
    let f = linear.spec_facts();
    &&& !ra_unit_starts(linear) ==> forall|q: int|
        #![trigger ra_end(linear, s, q)]
        start < q && cont(s, q) && ra_end(linear, s, q) is Some ==> ra_end(linear, s, q) == Some(q)
    &&& !f.nullable ==> forall|q: int| vm_end(linear, s, q) != Some(q)
    &&& vm_anchored(pattern, options) != lin_anchored(linear, options) ==> forall|q: int|
        #![trigger ra_end(linear, s, q)]
        start < q <= s.len() && !(f.utf && cont(s, q)) && ra_end(linear, s, q) is Some ==> ra_end(
            linear,
            s,
            start,
        ) is Some
    &&& linear.spec_req_path() matches Some(m) ==> forall|q: int|
        #![trigger vm_end(linear, s, q)]
        start <= q <= s.len() && vm_end(linear, s, q) is Some ==> on_path(m, s, q, vm_end(linear, s, q)->Some_0)
}

/// Paths over byte subjects: `m(s, q, e)` is a path over `s` from `q` to
/// `e`.
pub(crate) type Paths = spec_fn(Seq<u8>, int, int) -> bool;

/// `m(s, q, e)`: a path in `m` over `s` from `q` to `e`.
pub(crate) open spec fn on_path(m: Paths, s: Seq<u8>, q: int, e: int) -> bool {
    m(s, q, e)
}

/// Every path in `m` from inside its subject ends inside it and consumes
/// one of `units`.
pub(crate) open spec fn paths_hold(m: Paths, units: (u8, u8)) -> bool {
    forall|s: Seq<u8>, q: int, e: int|
        0 <= q <= s.len() && #[trigger] on_path(m, s, q, e) ==> e <= s.len() && exists|k: int|
            q <= k < e && (s[k] == units.0 || s[k] == units.1)
}

/// The paths of the VM's program `p` over a byte subject: an attempt at
/// `q` of `A(p)` ([`matched`](crate::vm::witness::matched)) over the
/// subject of `U` units whose values are the bytes, reaching "matched" at
/// `e`.
pub(crate) open spec fn vm_paths<U: CodeUnit>(p: crate::vm::Program<U>) -> Paths {
    |b: Seq<u8>, q: int, e: int|
        exists|s: Seq<U>|
            s.len() == b.len() && (forall|i: int| 0 <= i < b.len() ==> #[trigger] s[i].spec_value() == b[i] as u32)
                && #[trigger] crate::vm::witness::matched(&p, s, q, e)
}

/// A unit `req_check` confirmed over `p` is on every path of `p`.
proof fn lemma_vm_paths<U: CodeUnit>(p: crate::vm::Program<U>, units: (u8, u8))
    requires
        crate::vm::starts::req_holds(&p, units),
    ensures
        paths_hold(vm_paths(p), units),
{
    let m = vm_paths(p);
    assert forall|b: Seq<u8>, q: int, e: int| 0 <= q <= b.len() && #[trigger] on_path(m, b, q, e) implies e <= b.len()
        && exists|k: int| q <= k < e && (b[k] == units.0 || b[k] == units.1) by {
        let s = choose|s: Seq<U>|
            s.len() == b.len() && (forall|i: int| 0 <= i < b.len() ==> #[trigger] s[i].spec_value() == b[i] as u32)
                && #[trigger] crate::vm::witness::matched(&p, s, q, e);
        assert(e <= s.len() && crate::vm::starts::req_between(units, s, q, e));
        let k = choose|k: int| q <= k < e && crate::vm::starts::pair_has(units, #[trigger] crate::vm::witness::unit(s, k));
        assert(s[k].spec_value() == b[k] as u32);
        assert(b[k] == units.0 || b[k] == units.1);
    }
}

/// A unit `b` some item of the pattern consumes: in the bitmap `reach`
/// ([`Facts::ascii_reach`]).
pub(crate) open spec fn consumable(reach: [u8; 16], b: u8) -> bool {
    b < 0x80 && reach@[(b / 8) as int] & (1u8 << (b & 7)) != 0
}

/// Every unit from `from` to before `stop` is ASCII, and at `stop` the
/// subject ends or has an ASCII unit no item consumes, where every path of
/// the search from `from` has stopped.
pub(crate) open spec fn reach_stop(reach: [u8; 16], s: Seq<u8>, from: int, stop: int) -> bool {
    &&& from <= stop <= s.len()
    &&& forall|i: int| from <= i < stop ==> #[trigger] s[i] < 0x80
    &&& (stop == s.len() || (s[stop] < 0x80 && !consumable(reach, s[stop])))
}

/// Where [`read_ascii`] held for `start..=to`, and for a non-leading UCP
/// `\b` [`reach_ascii`] from `to`, S-le1-1 holds at every position there
/// ([`seam_at`]).
/// Where [`read_ascii`] held for `start..=to`, S-le1-1 holds at every
/// position there ([`seam_at`]).
proof fn lemma_seams(linear: &Linear, s: Seq<u8>, start: int, to: int)
    requires
        0 <= start,
        linear.spec_facts().ascii_only ==> forall|i: int| start - 1 <= i <= to && 0 <= i < s.len() ==> #[trigger] s[i] < 0x80,
        linear.spec_facts().ascii_only ==> (linear.spec_facts().ascii_reach matches Some(reach) ==> exists|stop: int|
            reach_stop(reach, s, to, stop)),
    ensures
        forall|q: int| start <= q <= to ==> #[trigger] seam_at(linear, s, q),
{
    if linear.spec_facts().ascii_only {
        if let Some(reach) = linear.spec_facts().ascii_reach {
            let stop = choose|stop: int| reach_stop(reach, s, to, stop);
            assert forall|q: int| start <= q <= to implies #[trigger] seam_at(linear, s, q) by {
                assert(reach_stop(reach, s, to, stop));
                assert forall|i: int| q <= i < stop implies #[trigger] s[i] < 0x80 by {
                    if i < to {
                        assert(start - 1 <= i <= to && 0 <= i < s.len());
                    }
                }
                assert(reach_stop(reach, s, q, stop));
            }
        }
    }
}

/// S-le1-1 holds for the attempt at `q`: always, but for a pattern whose
/// UCP `\b` lowered as ASCII's ([`Facts::ascii_only`]), only where the units
/// that `\b` reads there are ASCII (UB1: there the VM's UCP `\b` answers as
/// ASCII's): for a leading `\b` the one before `q` and the one at it; for
/// one elsewhere ([`Facts::ascii_reach`]) also every unit from `q` to where
/// every path of the search from `q` has stopped ([`reach_stop`]).
pub(crate) open spec fn seam_at(linear: &Linear, s: Seq<u8>, q: int) -> bool {
    linear.spec_facts().ascii_only ==> {
        &&& forall|i: int| q - 1 <= i <= q && 0 <= i < s.len() ==> #[trigger] s[i] < 0x80
        &&& (linear.spec_facts().ascii_reach matches Some(reach) ==> exists|stop: int| reach_stop(reach, s, q, stop))
    }
}

/// The required unit and its other case are not in `s` from `start` on, so
/// the VM's start-of-match check finds no match without an attempt.
pub(crate) open spec fn required_absent(linear: &Linear, s: Seq<u8>, start: int) -> bool {
    linear.spec_required() matches Some(units) && forall|k: int|
        start <= k < s.len() ==> #[trigger] s[k] != units.0 && s[k] != units.1
}

/// What `exec` reports is the VM's: a match at the VM's position, with
/// the VM's pairs in every ovector pair it writes, or no match where the
/// VM finds none. Every attempt the report rests on is one where S-le1-1
/// holds ([`seam_at`]): each the VM tries up to the match, or, without a
/// match, each it tries, unless the required unit is absent.
pub(crate) open spec fn agrees(
    linear: &Linear,
    pattern: &PatternFacts,
    s: Seq<u8>,
    start: int,
    options: &MatchOptions,
    o: MatchOutcome,
    ov: Seq<usize>,
) -> bool {
    match o.status {
        MatchStatus::Matched => {
            &&& vm_finds(linear, pattern, s, start, options, o.startchar as int)
            &&& forall|g: int|
                0 <= g && 2 * g + 1 < ov.len() && g <= linear.spec_facts().captures ==> ov[2 * g] == vm_pair(
                    linear,
                    s,
                    o.startchar as int,
                    g,
                ).0 && ov[2 * g + 1] == vm_pair(linear, s, o.startchar as int, g).1
            &&& forall|q: int|
                #![trigger vm_tries(linear, pattern, s, start, options, q)]
                vm_tries(linear, pattern, s, start, options, q) && q <= o.startchar ==> seam_at(linear, s, q)
        },
        MatchStatus::NoMatch => {
            &&& vm_fails(linear, pattern, s, start, options)
            &&& (required_absent(linear, s, start) || forall|q: int|
                #![trigger vm_tries(linear, pattern, s, start, options, q)]
                vm_tries(linear, pattern, s, start, options, q) ==> seam_at(linear, s, q))
        },
        MatchStatus::Partial => false,
    }
}

/// The linear engine tries `q` (`exec`'s search loop): the start offset,
/// and unless anchored each later position that is not a continuation
/// unit in UTF mode.
pub(crate) open spec fn lin_tries(linear: &Linear, s: Seq<u8>, start: int, options: &MatchOptions, q: int) -> bool {
    tries(s, start, lin_anchored(linear, options), linear.spec_facts().utf, q)
}

/// A search from `start`, anchored or not, tries `q`.
pub(crate) open spec fn tries(s: Seq<u8>, start: int, anchored: bool, utf: bool, q: int) -> bool {
    q == start || (!anchored && !(utf && cont(s, q)))
}

/// The driver's part of LE1 (b): `found`, the first position `exec`'s
/// search loop tries where the automaton matches (or none), and
/// `reported`, whether it survives the offset limit and FIRSTLINE, give
/// the VM's report.
proof fn lemma_agree(
    linear: &Linear,
    pattern: &PatternFacts,
    s: Seq<u8>,
    start: int,
    options: &MatchOptions,
    found: Option<int>,
    reported: bool,
)
    requires
        0 <= start <= s.len(),
        agreement_premises(linear, pattern, s, start, options),
        runs_with(options.options, linear.spec_facts(), pattern.notempty || pattern.notempty_atstart),
        forall|q: int|
            start <= q <= s.len() && lin_tries(linear, s, start, options, q) && (found matches Some(p) ==> q < p)
                ==> ra_end(linear, s, q) is None,
        found matches Some(p) ==> {
            &&& start <= p <= s.len()
            &&& ra_end(linear, s, p) is Some
            &&& p > start ==> !lin_anchored(linear, options)
            &&& p > start && linear.spec_facts().utf && cont(s, p) ==> ra_end(linear, s, p) != Some(p)
                && !ra_unit_starts(linear)
        },
        reported == (found matches Some(p) && (options.limits.offset_limit == UNSET || p
            <= options.limits.offset_limit) && !(linear.spec_facts().firstline && !lin_anchored(linear, options)
            && newline_between(s, start, p, linear.spec_facts().newline))),
        reported ==> !crlf_skips(linear.spec_facts(), s, start, found->Some_0),
    ensures
        reported ==> vm_finds(linear, pattern, s, start, options, found->Some_0),
        !reported ==> vm_fails(linear, pattern, s, start, options),
{
    let f = linear.spec_facts();
    let la = lin_anchored(linear, options);
    let va = vm_anchored(pattern, options);
    let limit = options.limits.offset_limit;
    // The VM's attempt matches exactly where the automaton's does: the
    // NOTEMPTY options never reject a match here (`runs_with`, S-le1-3).
    assert forall|q: int| #[trigger] vm_matches(linear, pattern, s, start, options, q) == (ra_end(linear, s, q) is Some) by {
        if ra_end(linear, s, q) is Some && !f.nullable {
            assert(vm_end(linear, s, q) != Some(q));
        }
    }
    // The first position found is one the linear engine tries.
    if found is Some {
        let p = found->Some_0;
        if p > start && f.utf && cont(s, p) {
            assert(ra_end(linear, s, p) == Some(ra_end(linear, s, p)->Some_0));
        }
        assert(lin_tries(linear, s, start, options, p));
    }
    if la == va {
        // The same positions, less those past the limit or the first line,
        // which stay past them further on.
        assert forall|q: int| #[trigger] vm_tries(linear, pattern, s, start, options, q) implies lin_tries(
            linear,
            s,
            start,
            options,
            q,
        ) by {}
        if reported {
            let p = found->Some_0;
            assert(vm_tries(linear, pattern, s, start, options, p));
        } else {
            assert forall|q: int| vm_tries(linear, pattern, s, start, options, q) implies !vm_matches(
                linear,
                pattern,
                s,
                start,
                options,
                q,
            ) by {
                if found is Some && q >= found->Some_0 {
                    let p = found->Some_0;
                    if !(limit == UNSET || p <= limit) {
                        assert(false);
                    } else if q > p {
                        let k = choose|k: int| start <= k < p && k < s.len() && s[k] == f.newline;
                        assert(newline_between(s, start, q, f.newline));
                    }
                }
            }
        }
    } else if va {
        // The VM tries only the start offset; a later match the linear
        // engine finds means one at the start (S-le1-4).
        if found is Some {
            let p = found->Some_0;
            if p > start {
                assert(ra_end(linear, s, start) is Some);
                assert(lin_tries(linear, s, start, options, start));
                assert(false);
            }
            assert(!newline_between(s, start, start, f.newline));
        }
        if !reported {
            assert forall|q: int| vm_tries(linear, pattern, s, start, options, q) implies !vm_matches(
                linear,
                pattern,
                s,
                start,
                options,
                q,
            ) by {
                assert(q == start);
                assert(lin_tries(linear, s, start, options, q));
            }
        }
    } else {
        // The linear engine tries only the start offset; a later match the
        // VM would find means one there (S-le1-4).
        assert forall|q: int| start < q && #[trigger] vm_tries(linear, pattern, s, start, options, q) && ra_end(
            linear,
            s,
            q,
        ) is Some implies ra_end(linear, s, start) is Some by {}
        assert(lin_tries(linear, s, start, options, start));
        if found is Some {
            assert(found->Some_0 == start);
        }
        if reported {
            assert(!newline_between(s, start, start, f.newline));
            assert(vm_tries(linear, pattern, s, start, options, start));
        } else {
            assert forall|q: int| vm_tries(linear, pattern, s, start, options, q) implies !vm_matches(
                linear,
                pattern,
                s,
                start,
                options,
                q,
            ) by {
                if q > start && ra_end(linear, s, q) is Some {
                    assert(ra_end(linear, s, start) is Some);
                }
            }
        }
    }
}

/// The linear engine's part of the match data. Its search caches belong to
/// each pattern ([`Built`]), so that a match data used with many patterns
/// does not rebuild one on every call (#265). A pattern it runs twice in a
/// row, after its first [`OWN_AFTER`] calls (#1271), gets a search state of its own here, so that its calls skip the
/// pool, which costs a thread-local lookup and two atomic accesses per
/// call (#251). It keeps those of the [`OWN_SLOTS`] such patterns it ran
/// last, so patterns run in turn keep theirs.
#[derive(Debug, Default)]
pub(crate) struct Cache {
    /// The steps the last match charged: one per position searched.
    steps: u64,
    /// The search states of up to [`OWN_SLOTS`] patterns, with their
    /// [`Linear`] ids, the most recently used last.
    own: Vec<(u64, Box<Slot>)>,
    /// The [`Linear`] id of the last call's pattern (0: none).
    last: u64,
    /// How many times [`take_slot`] gave one of `own`, wrapping.
    takes: u32,
    /// The calls [`take_slot`] saw, up to [`OWN_AFTER`].
    calls: u32,
    /// The last call ran as a group-0 search whose groups CAP writes from
    /// the span ([`cap_pre`], [`cap_done`]).
    cap_pending: bool,
    /// The offsets of CAP's separators in the last match ([`cap_done`]).
    marks: Vec<usize>,
    /// The last search found another thread holding its pattern's build
    /// claim, and went to the VM ([`Cache::take_busy`], #1258).
    busy: bool,
    /// This search waits for another thread's build rather than leave it
    /// ([`Cache::set_block`]).
    block: bool,
}

fn error(code: i32) -> (r: MatchError)
    ensures
        r.code == code && r.offset == 0,
{
    MatchError { code, offset: 0 }
}

/// The most units past a match [`reach_ascii`] reads before it lets the VM
/// answer: twice what the search read from the start offset to the
/// match's end, plus [`REACH_SLACK`], and never more than [`REACH_MAX`].
/// So the scan adds at most a constant factor to the search, and a
/// global-match loop, whose calls each start where the last match ended,
/// stays linear in the subject (design 4.4).
fn reach_limit(start: usize, m_end: usize) -> usize {
    let read = m_end.saturating_sub(start);
    let limit = read.saturating_mul(2).saturating_add(REACH_SLACK);
    if limit < REACH_MAX {
        limit
    } else {
        REACH_MAX
    }
}

/// [`reach_limit`]'s allowance for a short match.
const REACH_SLACK: usize = 16;

/// [`reach_limit`]'s ceiling, however long the match.
const REACH_MAX: usize = 4096;

/// From `from`, a unit no item consumes (not in the bitmap `reach`) comes
/// before any unit that is not ASCII, or the subject ends first, within
/// `max` units ([`reach_stop`], [`reach_limit`]).
fn reach_ascii(subject: &[u8], from: usize, reach: &[u8; 16], max: usize) -> (r: bool)
    requires
        from <= subject@.len(),
    ensures
        r ==> exists|stop: int| reach_stop(*reach, subject@, from as int, stop),
{
    let mut i = from;
    let mut n: usize = 0;
    while i < subject.len()
        invariant
            from <= i <= subject@.len(),
            forall|j: int| from <= j < i ==> #[trigger] subject@[j] < 0x80,
        decreases subject@.len() - i,
    {
        if n >= max {
            return false;
        }
        let b = subject[i];
        if b >= 0x80 {
            return false;
        }
        let k = (b / 8) as usize;
        proof {
            assert(b & 7 < 8) by (bit_vector);
        }
        if k < 16 && reach[k] & (1u8 << (b & 7)) == 0 {
            proof {
                assert(reach_stop(*reach, subject@, from as int, i as int));
            }
            return true;
        }
        i += 1;
        n += 1;
    }
    proof {
        assert(reach_stop(*reach, subject@, from as int, i as int));
    }
    true
}

/// The units a leading `\b` read deciding positions `from..=to`, the one
/// before each and the one at it (as far as the subject has them), are
/// ASCII.
fn read_ascii(subject: &[u8], from: usize, to: usize) -> (r: bool)
    ensures
        r ==> forall|i: int| from - 1 <= i <= to && 0 <= i < subject@.len() ==> #[trigger] subject@[i] < 0x80,
{
    let lo = from.saturating_sub(1);
    let hi = if to < subject.len() { to + 1 } else { subject.len() };
    if lo > hi {
        return true;
    }
    let part = vstd::slice::slice_subrange(subject, lo, hi);
    let r = part.is_ascii();
    proof {
        if r {
            assert forall|i: int| from - 1 <= i <= to && 0 <= i < subject@.len() implies #[trigger] subject@[i] < 0x80 by {
                assert(part@[i - lo] == subject@[i]);
            }
        }
    }
    r
}

/// UB1, the guard's half: where [`read_ascii`] holds for `from..=to`, the
/// units `\b` reads at each position there are ASCII characters
/// ([`crate::vm::unicode::ascii_around`]), so the VM's UCP `\b` answers as
/// ASCII's at each (`vm::unicode::step`). `floor` is the VM's: below the
/// start offset when the unit before it is ASCII.
proof fn lemma_read_ascii_around(subject: Seq<u8>, floor: int, from: int, to: int, p: int)
    requires
        forall|i: int| from - 1 <= i <= to && 0 <= i < subject.len() ==> #[trigger] subject[i] < 0x80,
        0 <= from <= p <= to,
        p <= subject.len(),
        floor >= 0,
    ensures
        crate::vm::unicode::ascii_around(subject, floor, p),
{
    if floor < p {
        assert(subject[p - 1] < 0x80);
    }
    if p < subject.len() {
        assert(subject[p] < 0x80);
    }
}

/// Upstream's UTF check of the subject (the VM driver's, without
/// `PCRE2_MATCH_INVALID_UTF`, under which nothing is checked here).
fn check_utf(subject: &[u8], start: usize, max_lookbehind: u32) -> (r: Result<(), MatchError>)
    ensures
        start < subject@.len() && vstd::utf8::is_continuation_byte(subject@[start as int]) ==> r == Err::<(), MatchError>(
            error_spec(if start > 0 {
                codes::ERROR_BADUTFOFFSET
            } else {
                codes::ERROR_UTF8_ERR20
            }),
        ),
{
    if subject.get(start).copied().is_some_and(
        |b: u8| -> (r: bool)
            ensures
                r == vstd::utf8::is_continuation_byte(b),
            { utf::is_continuation(b) },
    ) {
        return Err(error(if start > 0 {
            codes::ERROR_BADUTFOFFSET
        } else {
            codes::ERROR_UTF8_ERR20
        }));
    }
    let back = usize::try_from(max_lookbehind).unwrap_or(usize::MAX);
    let check = utf::back_chars(subject, start, back);
    let rest = suffix(subject, check).ok_or(error(codes::ERROR_INTERNAL))?;
    utf::validate(rest).map_err(|e: utf::Utf8Error| MatchError { code: e.code, offset: check.saturating_add(e.offset) })
}

/// [`error`]'s result.
spec fn error_spec(code: i32) -> MatchError {
    MatchError { code, offset: 0 }
}

/// The largest expanded size whose meta engine waits for the first search
/// that takes a search state ([`Linear::regex`], [`meta_ready`]).
const LAZY_META_SIZE: u32 = 4096;

/// Whether a pattern's meta engine waits for the first search that takes a
/// search state ([`meta_ready`]): its forward NFA builds (`nfa_builds`)
/// and its expanded size is at most [`LAZY_META_SIZE`]. A capture search
/// the one-pass table answers takes no search state ([`table_route`]), and
/// under compile churn many patterns make only those. Its capture slots are
/// then its forward NFA's (`NfaCounts::slots`), which are the meta
/// engine's.
fn meta_waits(size: u32, nfa_builds: bool) -> (r: bool)
    ensures
        r == (nfa_builds && size <= LAZY_META_SIZE),
{
    nfa_builds && size <= LAZY_META_SIZE
}

/// What the cost model reads of a pattern's meta engine
/// ([`shape_of_build`]): the bound on its states and its capture slots;
/// `None` when the engine does not build, and the pattern runs on the VM.
/// An engine that waits ([`meta_waits`]) is not built here: its states
/// are counted from the forward NFA (`counts`), so the bound is not read
/// (0), and its capture slots are the NFA's, which are the engine's.
/// Otherwise `cell` builds it now ([`meta_of`]).
// A match, not `Option::map` with a closure, which the proof would need a
// contract for.
#[allow(clippy::manual_map)]
fn meta_start(cell: &MetaCell, hir: &Hir, size: u32, counts: Option<NfaCounts>) -> (r: Option<(usize, usize)>)
    ensures
        size <= LAZY_META_SIZE ==> (counts matches Some(c) ==> r == Some((0usize, c.slots))),
{
    if let Some(c) = counts {
        if meta_waits(size, true) {
            return Some((0, c.slots));
        }
    }
    match meta_of(cell, hir) {
        Some((_, states_bound, capture_slots)) => Some((states_bound, capture_slots)),
        None => None,
    }
}

/// `cell`'s meta engine, built from `hir` on the first ask with the pool
/// of its search states, and the bound on its states and its capture
/// slots; `None` when it does not build (memory or the NFA's size limit).
///
/// Trusted (S-s4-20): `OnceLock::get_or_init` and regex-automata's
/// builder, the calls alone.
#[verifier::external_body]
fn meta_of<'a>(cell: &'a MetaCell, hir: &Hir) -> Option<(&'a Meta, usize, usize)> {
    let meta = crate::lazy::get_or_init(&cell.cell, || {
        let regex = meta::Regex::builder().configure(cell.config.clone()).build_from_hir(hir).ok()?;
        // A clone shares the automaton (an `Arc`).
        let (r, id) = (regex.clone(), cell.id);
        #[cfg(test)]
        let counted = Arc::clone(&cell.creates);
        let make: SlotFn = Box::new(move || {
            #[cfg(test)]
            counted.fetch_add(1, Ordering::Relaxed);
            Slot::new(&r, id)
        });
        // The automaton's bytes include its forward NFA's state vector, so
        // they bound the states (#371).
        let states_bound = regex.memory_usage() / size_of::<thompson::State>();
        let capture_slots = regex.group_info().slot_len();
        Some(Meta { regex, slots: Pool::new(make), states_bound, capture_slots })
    });
    meta.as_ref().map(|m| (m, m.states_bound, m.capture_slots))
}

} // verus!

// Not derived: the checked IR is ghost. The output is the derived one's.
impl core::fmt::Debug for Pending {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Pending")
            .field("lowered", &self.lowered)
            .finish()
    }
}

// Not derived: `refuses` follows from `facts`, and the compile fingerprints
// (`tests/compile_core.rs`) hash this output. It shows the program the
// first use builds (#343): the `Hir` lowered from the kept IR, with the
// lowering's facts and `every_group_set`, so the fingerprints pin what the
// lazy build makes. The IR and tables are not shown; the `Hir` is what
// they make.
impl core::fmt::Debug for Linear {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let lowered = lower::lower(&self.ir, &self.tables);
        let (hir, facts) = lowered
            .as_ref()
            .map_or((None, self.facts), |l| (Some(&l.hir), l.facts));
        let shown: &dyn core::fmt::Debug = hir.map_or(&None::<Hir>, |h| h);
        f.debug_struct("Linear")
            .field("id", &self.id)
            .field("hir", shown)
            .field("regex", &self.regex)
            .field("facts", &facts)
            .field(
                "every_group_set",
                &hir.is_some_and(|h| every_group_set(h, facts.captures)),
            )
            .finish()
    }
}

impl Cache {
    /// The steps the last linear match charged against `match_limit`, one
    /// per position searched.
    #[cfg(test)]
    pub(crate) fn steps(&self) -> u64 {
        self.steps
    }
}

/// Makes a [`Slot`] for the pool of a [`Meta`].
type SlotFn = Box<dyn Fn() -> Slot + Send + Sync + UnwindSafe + RefUnwindSafe>;

/// The meta engine and its search states, built together ([`meta_of`]),
/// so every state has the engine's cache.
#[derive(Debug)]
struct Meta {
    regex: meta::Regex,
    /// The search state, one per thread that uses the code at once. The
    /// thread that first matches takes its slot without locking, as the
    /// meta engine's own pool does. `Pool::new` has a fixed capacity, so it
    /// never asks `available_parallelism` (#313).
    slots: Pool<Slot, SlotFn>,
    /// The bound on the automaton's states and its capture slots, which
    /// the cost model reads of an engine built at once ([`meta_start`]).
    states_bound: usize,
    capture_slots: usize,
}

/// A pattern's meta engine: built at once or by the first search that
/// takes a search state ([`meta_ready`]), with `config` and owned by the
/// pattern `id`; `None` inside when that build failed (memory or the NFA's
/// size limit), and the searches that need it then run on the VM.
#[derive(Debug)]
struct MetaCell {
    cell: OnceLock<Option<Meta>>,
    config: meta::Config,
    id: u64,
    /// The states the pool has made, for tests: 1 when only the owner has
    /// used the pool.
    #[cfg(test)]
    creates: Arc<std::sync::atomic::AtomicUsize>,
}

/// The automaton and its search caches.
#[derive(Debug)]
struct Built {
    /// The id of the [`Linear`] it belongs to: its states' owner
    /// ([`Slot::owner`]).
    id: u64,
    /// The meta engine and its search states ([`MetaCell`]).
    meta: MetaCell,
    /// What the engine reads of the automaton ([`Shape`]).
    shape: Shape,
    /// The `Hir` the automaton was built from, for the tests. Outside them
    /// the builds that wait for their first use lower it again
    /// ([`Linear::hir_again`]): kept, it was a third of what ModSecurity's
    /// CRS patterns hold (#2540).
    #[cfg(test)]
    hir: Hir,
    /// For a pattern whose one group sits in the top-level sequence
    /// between fixed-width pieces (`L1 (X) L2`), the
    /// widths before and after it: the group's span is the match's less
    /// them, so a capture search is the match-only search ([`search`]).
    brackets: Option<(usize, usize)>,
    /// Alive while the pattern is: the thread caches' entries for it hold
    /// a `Weak` of it, and drop their state once it is gone ([`local`]).
    /// Its allocation also holds CAP's state ([`Cap`], [`cap_state`]), so
    /// that the automaton, which `Linear` and `Program` hold inline, is no
    /// larger for it: 32 bytes more moved fields read on every call.
    alive: Arc<Option<Cap>>,
    /// The thread that uses the pool ([`Meta::slots`], by [`local`]'s thread
    /// number), 0 until one does: the first thread to search the pattern,
    /// which then takes its state there without a lock as the pool's owner.
    /// Every other thread asks its own cache, so threads that share a
    /// pattern write no line in common. Set once, from 0
    /// ([`local::OwnerCell`]).
    owner: local::OwnerCell,
    /// Set by the owner once its first search has taken a state from
    /// the pool, which makes it the pool's owner: regex-automata's pool is
    /// owned by the first thread that asks it. Another thread asks the pool
    /// only once this is set ([`take_slot`]), so the owner is always the
    /// pool's, and takes its state there without a lock.
    ready: AtomicBool,
    /// The one-pass table, when the pattern has groups and is one-pass
    /// ([`onepass::build`]): an anchored capture search runs it instead of
    /// the meta engine. Built on the first call the table route takes
    /// ([`table_route`]), in place of the meta engine's build, or else on
    /// the pattern's [`ENTRY_WINDOW`]th capture search ([`onepass_of`]): a
    /// pattern matched a few times (PHP's compile churn) never pays for it.
    onepass: OnceLock<Option<onepass::OnePass>>,
    /// The capture searches that have asked for the table before it was
    /// built ([`onepass_of`]).
    onepass_asks: AtomicU32,
    /// The dense DFA, built on the first search for group 0 ([`dense_of`]):
    /// `None` inside when the pattern has none.
    dense: OnceLock<Option<dense::Dense>>,
    /// The mapper `pcre2_jit_compile` gave and the native code made with
    /// it ([`cells_of`]).
    code: native::NativeCells,
}

/// The search state for one pattern and thread, kept in the pattern's
/// pool (or in a match data's [`Cache`]).
#[derive(Debug)]
struct Slot {
    /// The [`Linear`] id of the pattern whose regex made `cache`
    /// ([`belongs`]).
    owner: u64,
    cache: meta::Cache,
    captures: Captures,
    /// The cache's memory as [`cache_memory`] last measured it in this call,
    /// for the thread's cache to bound what it keeps ([`local::give_back`]).
    measured: Option<usize>,
    backoff: Backoff,
}

impl Slot {
    fn new(regex: &meta::Regex, owner: u64) -> Slot {
        Slot {
            owner,
            cache: regex.create_cache(),
            captures: regex.create_captures(),
            measured: None,
            backoff: Backoff::default(),
        }
    }
}

#[cfg(test)]
impl Built {
    /// A search state of its own, outside the pool.
    fn slot(&self) -> Slot {
        Slot::new(&meta_built(self).unwrap().regex, self.id)
    }
}

/// [`meta_ready`] for the tests, from the `Hir` they keep.
#[cfg(test)]
fn meta_built(built: &Built) -> Option<&Meta> {
    meta_of(&built.meta, &built.hir).map(|(m, _, _)| m)
}

/// Where a search keeps the search state it uses when it is not the match
/// data's own: one from the pattern's pool (regex-automata's guard, which
/// returns it when dropped), or one lent by the thread's cache ([`local`]),
/// which [`Lent`] gives back when dropped. The search itself works on the
/// `&mut Slot` [`take_slot`] gives, so it does not test which kind of state
/// it has on every use.
struct Pooled<'p> {
    guard: Option<PoolGuard<'p, Slot, SlotFn>>,
    /// The state the thread's cache lent.
    lent: Option<Lent>,
    /// A state of the call's own, dropped after it: on a thread other than
    /// the pattern's owner that cannot borrow one, before the owner has
    /// used the pool.
    fresh: Option<Box<Slot>>,
}

/// A state the thread's cache lent, with its pattern's [`Linear`] id;
/// dropping it gives it back ([`local::give_back`]).
struct Lent(u64, Option<Box<Slot>>);

impl Drop for Lent {
    fn drop(&mut self) {
        if let Some(slot) = self.1.take() {
            local::give_back(self.0, slot);
        }
    }
}

/// Each thread's search states, by [`Linear`] id, for a match data's first
/// call ([`take_slot`]): a match data made per call (HAProxy's, Varnish's)
/// never has one of its own. A match data used before (grep's, PHP's) goes
/// to the pool as it did, whose owner thread pays no lock. A state is lent to
/// the call and given back after it, so a thread's repeated matches of the
/// same patterns take no lock and touch no shared cache line, where the
/// pattern's pool takes a mutex on every thread but its owner.
///
/// - Ids are unique per compiled pattern and never reused (a `u64` counter
///   that does not wrap), and a [`Built`] belongs to one [`Linear`], so a
///   state found by id is always one its own pattern's regex made: an entry
///   left by a freed pattern is never found for another.
/// - An entry holds a `Weak` of its pattern's [`Built::alive`], so a
///   freed pattern's state is dropped when a pattern new to its set comes
///   (a call that finds its own entry reads no other `Weak`), as well as
///   when it is evicted (round robin in the set) or the thread exits.
/// - A pattern's first call on the thread builds its state, lent to the
///   call and kept after it, so that no thread but the pattern's owner
///   asks its pool before the owner has ([`take_slot`]).
/// - Memory: a state over [`ENTRY_BYTES`] when it comes back (as the heap
///   check measured it after the search, or measured then), or
///   one that would take the thread's kept states over [`THREAD_BYTES`], is
///   dropped and its entry marks the pattern as using the pool. So a thread
///   keeps at most `THREAD_BYTES` of search states (as `memory_usage`
///   counts them), plus the one it is using, and [`SLOTS`] entries.
///
/// The cache and its visits are verified (verus/theorems/CS4.md): each
/// visit's `Visit::post` states what it does. Trusted: the thread-local
/// access (`with`) and the one-line reads of std's atomics and `Weak` and
/// of the opaque `Built` and `Slot` that the visits call.
mod local {
    use super::{Built, Meta, Slot};
    use std::cell::RefCell;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Arc, Weak};
    use vstd::atomic_ghost::{AtomicInvariantPredicate, AtomicU64 as GhostAtomicU64};
    use vstd::atomic_with_ghost;
    use vstd::prelude::*;
    use vstd::resource::Loc;
    use vstd::resource::algebra::ResourceAlgebra;
    use vstd::resource::pcm::{PCM, Resource};

    /// A `Weak` of a pattern's `Built::alive`: gone once the pattern is.
    #[derive(Debug)]
    pub(super) struct Alive(Weak<Option<super::Cap>>);

    /// The entries per thread; at least 64, so that a configuration's 50
    /// URL patterns fit. Ids go out in compile order and pick their set
    /// by `id % SETS`, so patterns compiled together spread evenly.
    const SLOTS: usize = SETS * WAYS;
    const _: () = assert!(SLOTS >= 64);

    /// The next thread number; 0 is no thread.
    static THREADS: AtomicU64 = AtomicU64::new(1);

    verus! {

    #[cfg(verus_keep_ghost)]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[allow(missing_debug_implementations, unreachable_pub)]
    pub struct ExAlive(Alive);

    pub(super) const SETS: usize = 32;
    pub(super) const WAYS: usize = 4;
    /// A state bigger than this when it comes back is not kept.
    pub(super) const ENTRY_BYTES: usize = 256 * 1024;
    /// The most a thread keeps, over all its entries.
    pub(super) const THREAD_BYTES: usize = 4 * 1024 * 1024;

    #[derive(Debug)]
    pub(super) enum State {
        /// No entry.
        Empty,
        /// The state, of `bytes` when it came back.
        Held(Box<Slot>, usize),
        /// Lent to a call on this thread.
        Lent,
        /// Its state was over a bound: the pattern uses its pool.
        Pool,
    }

    #[derive(Debug)]
    pub(super) struct Entry {
        id: u64,
        /// The pattern's `Built::alive`, for every entry but an empty one.
        alive: Option<Alive>,
        state: State,
    }

    #[derive(Debug)]
    pub(super) struct Cache {
        /// `SETS` sets once the thread first looks (none before: the
        /// thread-local is a constant, with no lazy initialization).
        sets: Vec<[Entry; WAYS]>,
        /// Each set's next entry to replace: a byte, so the thread-local
        /// stays small enough for a `dlopen`ed library's static TLS.
        next: [u8; SETS],
        /// The bytes of the held states.
        bytes: usize,
        /// This thread's number (from `THREADS`), 0 until it first looks.
        thread: u64,
    }

    // The bytes the held states came back with: the count `Cache::bytes`
    // keeps.

    spec fn held_of(e: Entry) -> int {
        match e.state {
            State::Held(_, b) => b as int,
            _ => 0,
        }
    }

    spec fn set_held(a: [Entry; WAYS]) -> int {
        held_of(a@[0]) + held_of(a@[1]) + held_of(a@[2]) + held_of(a@[3])
    }

    spec fn total(s: Seq<[Entry; WAYS]>) -> int
        decreases s.len(),
    {
        if s.len() == 0 { 0 } else { total(s.drop_last()) + set_held(s.last()) }
    }

    proof fn lemma_total_update(s: Seq<[Entry; WAYS]>, i: int, a: [Entry; WAYS])
        requires 0 <= i < s.len(),
        ensures total(s.update(i, a)) == total(s) - set_held(s[i]) + set_held(a),
        decreases s.len(),
    {
        if i == s.len() - 1 {
            assert(s.update(i, a).drop_last() =~= s.drop_last());
        } else {
            lemma_total_update(s.drop_last(), i, a);
            assert(s.update(i, a).drop_last() =~= s.drop_last().update(i, a));
        }
    }

    proof fn lemma_total_push(s: Seq<[Entry; WAYS]>, a: [Entry; WAYS])
        ensures total(s.push(a)) == total(s) + set_held(a),
    {
        assert(s.push(a).drop_last() =~= s);
    }

    proof fn lemma_total_part(s: Seq<[Entry; WAYS]>, i: int)
        requires 0 <= i < s.len(), forall|k: int, j: int| 0 <= k < s.len() && 0 <= j < WAYS ==> held_of(#[trigger] s[k]@[j]) >= 0,
        ensures total(s) >= set_held(s[i]), set_held(s[i]) >= 0,
        decreases s.len(),
    {
        lemma_total_nonneg(s.drop_last());
        if i < s.len() - 1 {
            lemma_total_part(s.drop_last(), i);
        }
    }

    proof fn lemma_total_nonneg(s: Seq<[Entry; WAYS]>)
        ensures total(s) >= 0,
        decreases s.len(),
    {
        if s.len() > 0 {
            lemma_total_nonneg(s.drop_last());
        }
    }

    /// The cache's count is the bytes its held states came back with, within
    /// [`THREAD_BYTES`].
    pub(super) closed spec fn counted(c: Cache) -> bool {
        &&& c.bytes == total(c.sets@)
        &&& c.bytes <= THREAD_BYTES
    }

    /// A cache whose sets are made has its thread's number, which is not
    /// 0 ([`grow`]).
    pub(super) closed spec fn numbered(c: Cache) -> bool {
        c.sets@.len() >= SETS ==> c.thread != 0
    }

    spec fn entry_at(c: Cache, s: int, j: int) -> Entry {
        c.sets@[s]@[j]
    }

    spec fn is_empty(e: Entry) -> bool {
        e.state is Empty && e.alive is None
    }

    /// This thread's next number: never 0, since `THREADS` starts at 1 and
    /// a `u64` count of threads does not wrap.
    ///
    /// Trusted (CS4.md, S-s4-21): a std atomic.
    #[verifier::external_body]
    #[inline(always)]
    fn next_thread() -> (r: u64)
        ensures
            r != 0,
    {
        THREADS.fetch_add(1, Ordering::Relaxed)
    }

    /// Whether the pattern `alive` names is gone.
    ///
    /// Trusted (CS4.md, S-s4-21): std's `Weak`.
    #[verifier::external_body]
    #[inline(always)]
    fn is_gone(alive: &Alive) -> bool {
        alive.0.strong_count() == 0
    }

    /// A `Weak` of `built.alive`.
    ///
    /// Trusted (CS4.md, S-s4-21): `Built` is opaque, and std's `Weak`.
    #[verifier::external_body]
    #[inline(always)]
    fn alive_of(built: &Built) -> Alive {
        Alive(Arc::downgrade(&built.alive))
    }

    // ---- The owner ----

    /// A pattern's owner, as ghost state: `Unset` (held by the cell's
    /// invariant while the owner is 0) or `Set(v)`, which any number of
    /// holders share; two `Set`s combine only when they name one thread.
    #[allow(dead_code, unreachable_pub)]
    pub ghost enum Owner {
        Unit,
        Unset,
        Set(u64),
        Invalid,
    }

    impl ResourceAlgebra for Owner {
        open spec fn valid(self) -> bool {
            !(self is Invalid)
        }

        open spec fn op(a: Self, b: Self) -> Self {
            match (a, b) {
                (Owner::Unit, x) => x,
                (x, Owner::Unit) => x,
                (Owner::Set(p), Owner::Set(q)) => if p == q { Owner::Set(p) } else { Owner::Invalid },
                _ => Owner::Invalid,
            }
        }

        proof fn associative(a: Self, b: Self, c: Self) {
        }

        proof fn commutative(a: Self, b: Self) {
        }

        proof fn valid_op(a: Self, b: Self) {
        }
    }

    impl PCM for Owner {
        open spec fn unit() -> Self {
            Owner::Unit
        }

        proof fn op_unit(self) {
        }

        proof fn unit_valid() {
        }
    }

    /// The cell holds the owner's number, and its ghost state that number:
    /// `Unset` for 0, `Set(v)` once it is `v`.
    #[allow(unreachable_pub)]
    pub struct OwnerPred;

    impl AtomicInvariantPredicate<Loc, u64, Resource<Owner>> for OwnerPred {
        open spec fn atomic_inv(k: Loc, v: u64, g: Resource<Owner>) -> bool {
            g.loc() == k && g.value() == if v == 0 { Owner::Unset } else { Owner::Set(v) }
        }
    }

    /// The thread that uses a pattern's pool (`Built::owner`): 0 until the
    /// first search, then that thread's number for good.
    pub(super) struct OwnerCell {
        atomic: GhostAtomicU64<Loc, Resource<Owner>, OwnerPred>,
    }

    /// `t` shows that the cell at `loc` holds `v`, which is not 0: once
    /// set, the cell never changes, since `Set(v)` agrees only with itself.
    pub(super) open spec fn settled(t: Resource<Owner>, loc: Loc, v: u64) -> bool {
        t.loc() == loc && t.value() == Owner::Set(v) && v != 0
    }

    /// `t` shows that the cell at `loc` holds a thread other than `me`.
    pub(super) open spec fn not_owner(t: Resource<Owner>, loc: Loc, me: u64) -> bool {
        t.loc() == loc && (t.value() matches Owner::Set(v) && v != 0 && v != me)
    }

    /// Two tokens of one cell name the same owner.
    pub(super) proof fn lemma_one_owner(tracked a: &mut Resource<Owner>, tracked b: &Resource<Owner>, loc: Loc, v: u64, w: u64)
        requires
            settled(*old(a), loc, v),
            settled(*b, loc, w),
        ensures
            v == w,
            *final(a) == *old(a),
    {
        a.validate_2(b);
    }

    impl OwnerCell {
        pub(super) closed spec fn wf(&self) -> bool {
            self.atomic.well_formed()
        }

        pub(super) closed spec fn loc(&self) -> Loc {
            self.atomic.constant()
        }

        /// A cell with no owner yet.
        pub(super) fn new() -> (c: OwnerCell)
            ensures
                c.wf(),
        {
            let tracked r = Resource::<Owner>::alloc(Owner::Unset);
            OwnerCell { atomic: GhostAtomicU64::new(Ghost(r.loc()), 0, Tracked(r)) }
        }

        /// Whether the thread numbered `me` owns the pattern, taking it when
        /// it has no owner. When it does not, the token shows the owner set
        /// to another thread, for good; when it does (and `me` is not 0), the
        /// token shows `me`.
        #[inline(always)]
        pub(super) fn owns(&self, me: u64) -> (r: (bool, Tracked<Resource<Owner>>))
            requires
                self.wf(),
            ensures
                !r.0 ==> not_owner(r.1@, self.loc(), me),
                r.0 && me != 0 ==> settled(r.1@, self.loc(), me),
        {
            let tracked mut t: Resource<Owner>;
            let owner = atomic_with_ghost!(&self.atomic => load(); returning ret; ghost g => {
                if ret == 0 {
                    t = Resource::create_unit(g.loc());
                } else {
                    let tracked (a, b) = g.split(Owner::Set(ret), Owner::Set(ret));
                    g = a;
                    t = b;
                }
            });
            if owner == me {
                return (true, Tracked(t));
            }
            if owner != 0 {
                return (false, Tracked(t));
            }
            let won = atomic_with_ghost!(&self.atomic => compare_exchange(0, me); update prev -> next; returning ret; ghost g => {
                if ret is Ok {
                    if me != 0 {
                        let tracked g2 = g.update(Owner::Set(me));
                        let tracked (a, b) = g2.split(Owner::Set(me), Owner::Set(me));
                        g = a;
                        t = b;
                    }
                } else {
                    let tracked (a, b) = g.split(Owner::Set(prev), Owner::Set(prev));
                    g = a;
                    t = b;
                }
            });
            let r = match won {
                Ok(_) => true,
                Err(v) => v == me,
            };
            (r, Tracked(t))
        }
    }

    /// The cell `built.owner`, made by [`OwnerCell::new`].
    ///
    /// Trusted (CS4.md, S-s4-21): `Built` is opaque.
    #[verifier::external_body]
    #[inline(always)]
    fn owner_of(built: &Built) -> (c: &OwnerCell)
        ensures
            c.wf(),
            c.loc() == owner_loc(*built),
    {
        &built.owner
    }

    /// The location of `built.owner`'s ghost state.
    pub(super) uninterp spec fn owner_loc(built: Built) -> Loc;

    /// Whether the thread numbered `me` is `built`'s owner, taking the
    /// pattern when it has none.
    #[inline(always)]
    fn owns(built: &Built, me: u64) -> (r: (bool, Tracked<Resource<Owner>>))
        ensures
            !r.0 ==> not_owner(r.1@, owner_loc(*built), me),
            r.0 && me != 0 ==> settled(r.1@, owner_loc(*built), me),
    {
        owner_of(built).owns(me)
    }

    fn empty_entry() -> (e: Entry)
        ensures
            is_empty(e),
    {
        Entry { id: 0, alive: None, state: State::Empty }
    }

    fn empty_set() -> (a: [Entry; WAYS])
        ensures
            forall|j: int| 0 <= j < WAYS ==> is_empty(#[trigger] a@[j]),
            set_held(a) == 0,
    {
        let a = [empty_entry(), empty_entry(), empty_entry(), empty_entry()];
        assert(is_empty(a@[0]) && is_empty(a@[1]) && is_empty(a@[2]) && is_empty(a@[3]));
        a
    }

    /// The set for the pattern `id`.
    #[allow(clippy::cast_possible_truncation)]
    #[inline(always)]
    fn set_of(id: u64) -> (s: usize)
        ensures
            s < SETS,
    {
        (id % SETS as u64) as usize
    }

    /// `e`'s state, replaced by `state`.
    #[inline(always)]
    fn replace_state(e: &mut Entry, state: State) -> (r: State)
        ensures
            r == old(e).state,
            *final(e) == (Entry { state, ..*old(e) }),
    {
        let mut state = state;
        core::mem::swap(&mut e.state, &mut state);
        state
    }

    /// Makes the sets on first use, numbering the thread.
    #[inline(always)]
    fn ready(c: &mut Cache)
        ensures
            numbered(*old(c)) ==> final(c).thread != 0,
            final(c).sets@.len() >= SETS,
            final(c).sets@.len() >= old(c).sets@.len(),
            final(c).bytes == old(c).bytes,
            total(final(c).sets@) == total(old(c).sets@),
            forall|s: int| 0 <= s < old(c).sets@.len() ==> #[trigger] final(c).sets@[s] == old(c).sets@[s],
            forall|s: int, j: int| old(c).sets@.len() <= s < final(c).sets@.len() && 0 <= j < WAYS
                ==> is_empty(#[trigger] entry_at(*final(c), s, j)),
    {
        if c.sets.len() < SETS {
            grow(c);
        }
    }

    /// [`ready`]'s first use, out of line.
    #[cold]
    #[inline(never)]
    fn grow(c: &mut Cache)
        ensures
            final(c).thread != 0,
            final(c).sets@.len() >= SETS,
            final(c).sets@.len() >= old(c).sets@.len(),
            final(c).bytes == old(c).bytes,
            total(final(c).sets@) == total(old(c).sets@),
            forall|s: int| 0 <= s < old(c).sets@.len() ==> #[trigger] final(c).sets@[s] == old(c).sets@[s],
            forall|s: int, j: int| old(c).sets@.len() <= s < final(c).sets@.len() && 0 <= j < WAYS
                ==> is_empty(#[trigger] entry_at(*final(c), s, j)),
    {
        let ghost c0 = *c;
        while c.sets.len() < SETS
            invariant
                c.sets@.len() >= c0.sets@.len(),
                c.bytes == c0.bytes,
                total(c.sets@) == total(c0.sets@),
                forall|s: int| 0 <= s < c0.sets@.len() ==> #[trigger] c.sets@[s] == c0.sets@[s],
                forall|s: int, j: int| c0.sets@.len() <= s < c.sets@.len() && 0 <= j < WAYS
                    ==> is_empty(#[trigger] entry_at(*c, s, j)),
            decreases SETS - c.sets@.len(),
        {
            let ghost before = *c;
            let set = empty_set();
            let ghost g = set;
            c.sets.push(set);
            proof {
                lemma_total_push(before.sets@, g);
            }
            assert(c.sets@ == before.sets@.push(g));
            assert(forall|s: int, j: int| 0 <= s < before.sets@.len() && 0 <= j < WAYS
                ==> #[trigger] entry_at(*c, s, j) == entry_at(before, s, j));
            assert(forall|j: int| 0 <= j < WAYS ==> is_empty(#[trigger] entry_at(*c, before.sets@.len() as int, j)));
        }
        let ghost f = *c;
        c.thread = next_thread();
        assert(forall|s: int, j: int| #[trigger] entry_at(*c, s, j) == entry_at(f, s, j));
    }

    /// What a [`Take`] found.
    pub(super) enum Got {
        /// The thread is the pattern's owner: it uses the pool, whose own
        /// state is its. The token shows it the owner (for a thread numbered
        /// other than 0).
        Owner(Tracked<Resource<Owner>>),
        /// Another thread's pattern whose entry here is lent already or over
        /// a bound: the call uses the pool, once the owner has. This and the
        /// rest carry a token that shows the pattern's owner is another
        /// thread.
        Pool(Tracked<Resource<Owner>>),
        /// The thread's state for it, lent.
        Lent(Box<Slot>, Tracked<Resource<Owner>>),
        /// None yet: the call builds one, lent; the token is `Lent`'s.
        Build(Tracked<Resource<Owner>>),
    }

    /// The owner token a [`Got`] carries.
    spec fn token_of(r: Got) -> Resource<Owner> {
        match r {
            Got::Owner(t) => t@,
            Got::Pool(t) => t@,
            Got::Lent(_, t) => t@,
            Got::Build(t) => t@,
        }
    }

    /// The bytes `e`'s held state came back with, or 0.
    #[inline(always)]
    fn held_bytes(e: &Entry) -> (b: usize)
        ensures
            b == held_of(*e),
    {
        match &e.state {
            State::Held(_, b) => *b,
            _ => 0,
        }
    }

    /// Whether the pattern of the entry with `alive` is gone (or it has
    /// none).
    #[inline(always)]
    fn gone(alive: &Option<Alive>) -> bool {
        match alive {
            Some(a) => is_gone(a),
            None => true,
        }
    }

    /// The first empty entry of `set`, or `WAYS`.
    #[inline(always)]
    fn find_empty(set: &[Entry; WAYS]) -> (i: usize)
        ensures
            i <= WAYS,
            i < WAYS ==> set@[i as int].state is Empty,
    {
        let mut j = 0;
        while j < WAYS
            invariant
                j <= WAYS,
            decreases WAYS - j,
        {
            if matches!(set[j].state, State::Empty) {
                return j;
            }
            j += 1;
        }
        WAYS
    }

    proof fn lemma_set_held_update(a: [Entry; WAYS], b: [Entry; WAYS], i: int)
        requires
            0 <= i < WAYS,
            b@ == a@.update(i, b@[i]),
        ensures
            set_held(b) == set_held(a) - held_of(a@[i]) + held_of(b@[i]),
            set_held(a) >= held_of(a@[i]) >= 0,
    {
        assert(b@[0] == if i == 0 { b@[0] } else { a@[0] });
        assert(b@[1] == if i == 1 { b@[1] } else { a@[1] });
        assert(b@[2] == if i == 2 { b@[2] } else { a@[2] });
        assert(b@[3] == if i == 3 { b@[3] } else { a@[3] });
    }

    /// `bytes` keeps step with `set`'s held bytes, from `bytes0` and
    /// `set0`: what one takes away, the other does.
    spec fn in_step(set0: [Entry; WAYS], bytes0: usize, set: [Entry; WAYS], bytes: usize) -> bool {
        bytes0 >= set_held(set0) ==> bytes as int - set_held(set) == bytes0 as int - set_held(set0) && bytes >= set_held(set)
    }

    /// [`take_set`] on the entry `i`, the first for the pattern `id`: its
    /// held state, lent; a state already lent or over a bound sends the
    /// call to the pool.
    #[inline(always)]
    fn lend_at(set: &mut [Entry; WAYS], i: usize, bytes: &mut usize, Tracked(t): Tracked<Resource<Owner>>) -> (r: Got)
        requires
            i < WAYS,
        ensures
            in_step(*old(set), *old(bytes), *final(set), *final(bytes)),
            *final(bytes) <= *old(bytes),
            r is Pool ==> *final(set) == *old(set),
            r is Lent ==> old(set)@[i as int].state is Held && old(set)@[i as int].state->Held_0 == r->Lent_0,
            r is Lent || r is Pool,
            r is Lent ==> final(set)@ == old(set)@.update(i as int, Entry { state: State::Lent, ..old(set)@[i as int] }),
            token_of(r) == t,
    {
        let ghost s0 = *set;
        match replace_state(&mut set[i], State::Lent) {
            State::Held(slot, b) => {
                assert(set@ =~= s0@.update(i as int, Entry { state: State::Lent, ..s0@[i as int] }));
                proof { lemma_set_held_update(s0, *set, i as int); }
                *bytes = bytes.saturating_sub(b);
                Got::Lent(slot, Tracked(t))
            },
            other => {
                set[i].state = other;
                assert(set@ =~= s0@);
                Got::Pool(Tracked(t))
            },
        }
    }

    /// [`take`]'s visit to the set for `id`: `Owner` when the thread
    /// (`me`) is `built`'s owner; else the entry for `id`: its held state,
    /// lent; else, for a pattern new to the set, a new entry, lent to the
    /// call that builds its state (`Build`), after dropping the entries of
    /// patterns that are gone.
    #[inline(always)]
    #[allow(clippy::cast_possible_truncation)] // the way is below WAYS
    fn take_set(set: &mut [Entry; WAYS], next: &mut u8, bytes: &mut usize, me: u64, id: u64, built: &Built) -> (r: Got)
        requires
            me != 0,
        ensures
            in_step(*old(set), *old(bytes), *final(set), *final(bytes)),
            *final(bytes) <= *old(bytes),
            r is Owner ==> settled(token_of(r), owner_loc(*built), me),
            !(r is Owner) ==> not_owner(token_of(r), owner_loc(*built), me),
            r is Lent ==> exists|j: int| 0 <= j < WAYS && {
                &&& (#[trigger] old(set)@[j]).id == id
                &&& old(set)@[j].state is Held && old(set)@[j].state->Held_0 == r->Lent_0
                &&& final(set)@[j] == (Entry { state: State::Lent, ..old(set)@[j] })
            },
            r is Build ==> exists|j: int| 0 <= j < WAYS && (#[trigger] final(set)@[j]).id == id && final(set)@[j].state is Lent,
    {
        let (mine, Tracked(t)) = owns(built, me);
        if mine {
            return Got::Owner(Tracked(t));
        }
        let mut i = 0;
        while i < WAYS
            invariant
                i <= WAYS,
                *set == *old(set),
                *bytes == *old(bytes),
                *next == *old(next),
                not_owner(t, owner_loc(*built), me),
            decreases WAYS - i,
        {
            if set[i].id == id && !matches!(set[i].state, State::Empty) {
                return lend_at(set, i, bytes, Tracked(t));
            }
            i += 1;
        }
        // A pattern new to the set: first drop the entries of patterns that
        // are gone (only here, so that a call that finds its entry reads no
        // other pattern's `Weak`).
        let ghost set0 = *set;
        let ghost bytes0 = *bytes;
        let mut j = 0;
        while j < WAYS
            invariant
                j <= WAYS,
                in_step(set0, bytes0, *set, *bytes),
                *bytes <= bytes0,
            decreases WAYS - j,
        {
            if !matches!(set[j].state, State::Empty) && gone(&set[j].alive) {
                let ghost before = *set;
                let b = held_bytes(&set[j]);
                *bytes = bytes.saturating_sub(b);
                set[j] = empty_entry();
                assert(set@ =~= before@.update(j as int, set@[j as int]));
                proof { lemma_set_held_update(before, *set, j as int); }
            }
            j += 1;
        }
        let mut i = find_empty(set);
        if i == WAYS {
            i = (*next as usize) % WAYS;
            *next = ((i + 1) % WAYS) as u8;
            assert(set@ =~= set@.update(i as int, set@[i as int]));
            proof { lemma_set_held_update(*set, *set, i as int); }
            let b = held_bytes(&set[i]);
            *bytes = bytes.saturating_sub(b);
        }
        let ghost before = *set;
        set[i] = Entry { id, alive: Some(alive_of(built)), state: State::Lent };
        assert(set@ =~= before@.update(i as int, set@[i as int]));
        proof { lemma_set_held_update(before, *set, i as int); }
        Got::Build(Tracked(t))
    }

    /// [`give_set`] on the entry `i`, lent for `id`: it keeps `slot` within
    /// the bounds, and otherwise uses the pool from then on.
    #[inline(always)]
    fn keep_at(set: &mut [Entry; WAYS], i: usize, bytes: &mut usize, slot: Box<Slot>, size: usize)
        requires
            i < WAYS,
            old(set)@[i as int].state is Lent,
        ensures
            in_step(*old(set), *old(bytes), *final(set), *final(bytes)),
            *old(bytes) <= THREAD_BYTES ==> *final(bytes) <= THREAD_BYTES,
            final(set)@ == old(set)@.update(i as int, final(set)@[i as int]),
            final(set)@[i as int] == (Entry { state: final(set)@[i as int].state, ..old(set)@[i as int] }),
            final(set)@[i as int].state is Pool && *final(bytes) == *old(bytes) || {
                &&& final(set)@[i as int].state == State::Held(slot, size)
                &&& size <= ENTRY_BYTES && *old(bytes) + size <= THREAD_BYTES
                &&& *final(bytes) == *old(bytes) + size
            },
    {
        let ghost before = *set;
        if size > ENTRY_BYTES || *bytes > THREAD_BYTES - size {
            set[i].state = State::Pool;
        } else {
            set[i].state = State::Held(slot, size);
            *bytes += size;
        }
        assert(set@ =~= before@.update(i as int, set@[i as int]));
        proof { lemma_set_held_update(before, *set, i as int); }
    }

    /// [`give_back`]'s visit to the set for `id`: the entry for `id` that
    /// lent its state keeps `slot` (of `size` bytes) when it is within
    /// [`ENTRY_BYTES`] and the thread's kept states stay within
    /// [`THREAD_BYTES`]; otherwise the pattern uses its pool from then on
    /// and `slot` is dropped.
    #[inline(always)]
    fn give_set(set: &mut [Entry; WAYS], bytes: &mut usize, id: u64, slot: Box<Slot>, size: usize)
        ensures
            in_step(*old(set), *old(bytes), *final(set), *final(bytes)),
            *old(bytes) <= THREAD_BYTES ==> *final(bytes) <= THREAD_BYTES,
            *final(set) == *old(set) ==> *final(bytes) == *old(bytes),
            forall|j: int| 0 <= j < WAYS && #[trigger] final(set)@[j] != old(set)@[j] ==> {
                &&& old(set)@[j].id == id && old(set)@[j].state is Lent
                &&& final(set)@[j] == (Entry { state: final(set)@[j].state, ..old(set)@[j] })
                &&& final(set)@[j].state is Pool || {
                    &&& final(set)@[j].state == State::Held(slot, size)
                    &&& size <= ENTRY_BYTES && *old(bytes) + size <= THREAD_BYTES
                    &&& *final(bytes) == *old(bytes) + size
                }
            },
    {
        let mut i = 0;
        while i < WAYS
            invariant
                i <= WAYS,
                *set == *old(set),
                *bytes == *old(bytes),
            decreases WAYS - i,
        {
            if set[i].id == id && matches!(set[i].state, State::Lent) {
                let ghost s0 = *set;
                keep_at(set, i, bytes, slot, size);
                assert(old(set)@[i as int].id == id && old(set)@[i as int].state is Lent);
                assert(forall|j: int| 0 <= j < WAYS && j != i ==> #[trigger] set@[j] == s0@[j]);
                return;
            }
            i += 1;
        }
    }

    /// A visit to this thread's cache, run by [`with`].
    pub(super) trait Visit: Sized {
        /// What the visit did: the cache went from `c0` to `c1`, and `r`
        /// is its answer.
        spec fn post(&self, c0: Cache, c1: Cache, r: Got) -> bool;

        fn visit(self, c: &mut Cache) -> (r: Got)
            requires
                numbered(*old(c)),
            ensures
                self.post(*old(c), *final(c), r),
                numbered(*final(c)),
        ;
    }

    /// [`take`]'s visit: the state for the pattern `id` of `built`.
    pub(super) struct Take<'b> {
        id: u64,
        built: &'b Built,
    }

    /// [`give_back`]'s visit: `slot`, of `size` bytes, lent for `id`.
    pub(super) struct GiveBack {
        id: u64,
        slot: Box<Slot>,
        size: usize,
    }

    /// [`Take`]: the count stays the held bytes, within [`THREAD_BYTES`];
    /// the answer is `Owner` exactly on the pattern's owner; a state is
    /// lent only from the entry for its own id, which is then lent out, and
    /// one is built only for an entry for its id, lent.
    spec fn took(c0: Cache, c1: Cache, id: u64, built: Built, r: Got) -> bool {
        &&& counted(c0) ==> counted(c1)
        &&& r is Owner ==> settled(token_of(r), owner_loc(built), c1.thread)
        &&& !(r is Owner) ==> not_owner(token_of(r), owner_loc(built), c1.thread)
        &&& r is Lent ==> exists|s: int, j: int| 0 <= s < c0.sets@.len() && 0 <= j < WAYS && {
            &&& (#[trigger] entry_at(c0, s, j)).id == id
            &&& entry_at(c0, s, j).state is Held && entry_at(c0, s, j).state->Held_0 == r->Lent_0
            &&& entry_at(c1, s, j) == (Entry { state: State::Lent, ..entry_at(c0, s, j) })
        }
        &&& r is Build ==> exists|s: int, j: int| 0 <= s < c1.sets@.len() && 0 <= j < WAYS && {
            &&& (#[trigger] entry_at(c1, s, j)).id == id
            &&& entry_at(c1, s, j).state is Lent
        }
    }

    /// [`GiveBack`]: the count stays the held bytes, within
    /// [`THREAD_BYTES`]; the only entry that changes is the one for `id`
    /// that lent its state, which keeps `slot` only within the bounds.
    spec fn gave(c0: Cache, c1: Cache, id: u64, slot: Box<Slot>, size: usize) -> bool {
        &&& counted(c0) ==> counted(c1)
        &&& forall|s: int, j: int| 0 <= s < c0.sets@.len() && 0 <= j < WAYS
            && #[trigger] entry_at(c1, s, j) != entry_at(c0, s, j) ==> {
                &&& entry_at(c0, s, j).id == id && entry_at(c0, s, j).state is Lent
                &&& entry_at(c1, s, j).state is Pool || {
                    &&& entry_at(c1, s, j).state == State::Held(slot, size)
                    &&& size <= ENTRY_BYTES && c0.bytes + size <= THREAD_BYTES
                    &&& c1.bytes == c0.bytes + size
                }
            }
        &&& forall|s: int, j: int| c0.sets@.len() <= s < c1.sets@.len() && 0 <= j < WAYS
            ==> is_empty(#[trigger] entry_at(c1, s, j))
    }

    impl<'b> Visit for Take<'b> {
        closed spec fn post(&self, c0: Cache, c1: Cache, r: Got) -> bool {
            took(c0, c1, self.id, *self.built, r)
        }

        #[inline(always)]
        fn visit(self, c: &mut Cache) -> Got {
            let ghost c0 = *c;
            ready(c);
            let ghost c1 = *c;
            let s = set_of(self.id);
            proof {
                if counted(c0) {
                    lemma_total_part(c1.sets@, s as int);
                }
            }
            let me = c.thread;
            let r = take_set(&mut c.sets[s], &mut c.next[s], &mut c.bytes, me, self.id, self.built);
            proof {
                assert(c.sets@ =~= c1.sets@.update(s as int, c.sets@[s as int]));
                lemma_total_update(c1.sets@, s as int, c.sets@[s as int]);
            }
            assert(forall|s2: int| #![trigger c.sets@[s2]] 0 <= s2 < c.sets@.len() && s2 != s ==> c.sets@[s2] == c1.sets@[s2]);
            proof {
                if r is Build {
                    let j = choose|j: int| 0 <= j < WAYS && (#[trigger] c.sets@[s as int]@[j]).id == self.id
                        && c.sets@[s as int]@[j].state is Lent;
                    assert(entry_at(*c, s as int, j).id == self.id);
                }
                if r is Lent {
                    let j = choose|j: int| 0 <= j < WAYS && (#[trigger] c1.sets@[s as int]@[j]).id == self.id
                        && c1.sets@[s as int]@[j].state is Held && c1.sets@[s as int]@[j].state->Held_0 == r->Lent_0
                        && c.sets@[s as int]@[j] == (Entry { state: State::Lent, ..c1.sets@[s as int]@[j] });
                    if s as int >= c0.sets@.len() {
                        assert(is_empty(entry_at(c1, s as int, j)));
                    }
                    assert(entry_at(c0, s as int, j) == entry_at(c1, s as int, j));
                    assert(entry_at(*c, s as int, j) == (Entry { state: State::Lent, ..entry_at(c0, s as int, j) }));
                }
            }
            r
        }
    }

    impl Visit for GiveBack {
        closed spec fn post(&self, c0: Cache, c1: Cache, r: Got) -> bool {
            gave(c0, c1, self.id, self.slot, self.size)
        }

        #[inline(always)]
        fn visit(self, c: &mut Cache) -> Got {
            let ghost c0 = *c;
            ready(c);
            let ghost c1 = *c;
            let s = set_of(self.id);
            let ghost (slot, size) = (self.slot, self.size);
            proof {
                if counted(c0) {
                    lemma_total_part(c1.sets@, s as int);
                }
            }
            give_set(&mut c.sets[s], &mut c.bytes, self.id, self.slot, self.size);
            proof {
                assert(c.sets@ =~= c1.sets@.update(s as int, c.sets@[s as int]));
                lemma_total_update(c1.sets@, s as int, c.sets@[s as int]);
                assert forall|s2: int, j: int| 0 <= s2 < c0.sets@.len() && 0 <= j < WAYS
                    && #[trigger] entry_at(*c, s2, j) != entry_at(c0, s2, j) implies {
                        &&& entry_at(c0, s2, j).id == self.id && entry_at(c0, s2, j).state is Lent
                        &&& entry_at(*c, s2, j).state is Pool || {
                            &&& entry_at(*c, s2, j).state == State::Held(slot, size)
                            &&& size <= ENTRY_BYTES && c0.bytes + size <= THREAD_BYTES
                            &&& c.bytes == c0.bytes + size
                        }
                    } by {
                    assert(entry_at(c1, s2, j) == entry_at(c0, s2, j));
                    if s2 != s {
                        assert(c.sets@[s2] == c1.sets@[s2]);
                    }
                }
                assert forall|s2: int, j: int| c0.sets@.len() <= s2 < c.sets@.len() && 0 <= j < WAYS
                    implies is_empty(#[trigger] entry_at(*c, s2, j)) by {
                    assert(is_empty(entry_at(c1, s2, j)));
                    if s2 != s {
                        assert(c.sets@[s2] == c1.sets@[s2]);
                    }
                }
            }
            let tracked unit = Resource::<Owner>::create_unit(arbitrary());
            Got::Pool(Tracked(unit))
        }
    }

    /// Runs `v` on this thread's cache. `None` when the cache is gone (the
    /// thread is exiting) or in use; `v` (and a state it carries) is then
    /// dropped.
    ///
    /// Trusted (CS4.md, S-s4-21): the thread-local and its `RefCell`,
    /// which Verus does not support. It passes the visit this thread's
    /// cache, which is numbered: it starts with no sets
    /// ([`lemma_new_cache_numbered`]) and every visit keeps it numbered. The
    /// rest is the visit's.
    #[verifier::external_body]
    #[inline(always)]
    fn with<V: Visit>(v: V) -> (r: Option<Got>)
        ensures
            r matches Some(g) ==> exists|c0: Cache, c1: Cache| #[trigger] v.post(c0, c1, g),
    {
        CACHE.try_with(|cell| cell.try_borrow_mut().ok().map(|mut c| v.visit(&mut c))).ok().flatten()
    }

    /// A state of `built`'s pattern of its own.
    ///
    /// Trusted (CS4.md, S-s4-21): `Built` and `Slot` are opaque.
    #[verifier::external_body]
    #[inline(always)]
    pub(super) fn new_slot(built: &Built, meta: &Meta) -> Box<Slot>
        requires
            *meta == super::spec_meta(*built),
    {
        Box::new(Slot::new(&meta.regex, built.id))
    }

    /// `slot`'s memory: as the heap check measured it after the search
    /// (`cache_memory`), or measured now when the call ended before it.
    ///
    /// Trusted (CS4.md, S-s4-21): `Slot` is opaque (regex-automata's cache).
    #[verifier::external_body]
    #[inline(always)]
    fn size_of(slot: &mut Box<Slot>) -> usize {
        match slot.measured.take() {
            Some(n) => n,
            None => slot.cache.memory_usage(),
        }
    }

    /// Where [`take_slot`] gets a state for `built`'s pattern.
    pub(super) enum Took {
        /// The thread is the pattern's owner (`Built::owner`, which the call
        /// takes when it has none): the pool, whose own state is its.
        Owner,
        /// The pool, which a thread other than the owner uses only once the
        /// owner has (`Built::ready`): the thread's entry is lent already or
        /// over a bound, or the thread-local is gone.
        Pool,
        /// The thread's own state for the pattern, lent: held, or new.
        Lent(Box<Slot>),
    }

    /// Where this thread gets a state for `built`'s pattern (`id`): the
    /// pool on the pattern's owner; else its held state, or a new one on
    /// its first call on this thread.
    #[inline(never)]
    pub(super) fn take(id: u64, built: &Built, meta: &Meta) -> Took
        requires
            *meta == super::spec_meta(*built),
    {
        match with(Take { id, built }) {
            Some(Got::Owner(_)) => Took::Owner,
            Some(Got::Lent(slot, _)) => Took::Lent(slot),
            Some(Got::Build(_)) => Took::Lent(new_slot(built, meta)),
            _ => Took::Pool,
        }
    }

    /// Puts `slot`, lent for the pattern `id`, back into its entry, or drops
    /// it (and marks the pattern as using its pool) when it is over a bound.
    #[inline(never)]
    pub(super) fn give_back(id: u64, slot: Box<Slot>) {
        let mut slot = slot;
        let size = size_of(&mut slot);
        with(GiveBack { id, slot, size });
    }

    /// A thread's cache starts numbered: no sets.
    proof fn lemma_new_cache_numbered(c: Cache)
        requires
            c.sets@.len() == 0,
        ensures
            numbered(c),
    {
    }

    /// A thread's cache starts counted: no sets, no bytes.
    proof fn lemma_new_cache_counted(c: Cache)
        requires
            c.sets@.len() == 0,
            c.bytes == 0,
        ensures
            counted(c),
    {
    }

    } // verus!

    impl core::fmt::Debug for OwnerCell {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("OwnerCell")
        }
    }

    thread_local! {
        static CACHE: RefCell<Cache> = const {
            RefCell::new(Cache {
                sets: Vec::new(),
                next: [0; SETS],
                bytes: 0,
                thread: 0,
            })
        };
    }

    /// This thread's entries for live patterns, and the bytes they hold.
    #[cfg(test)]
    pub(super) fn usage() -> (usize, usize) {
        CACHE.with(|cell| {
            let cache = cell.borrow();
            let n = cache
                .sets
                .iter()
                .flatten()
                .filter(|e| matches!(e.state, State::Held(..)))
                .count();
            (n, cache.bytes)
        })
    }
}

verus! {

// regex-automata's search input and pool guard, opaque
// (verus/theorems/CS4.md, S-s4-21).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExInput<'h>(Input<'h>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExPooled<'p>(Pooled<'p>);

/// No pooled search state yet.
///
/// Trusted (S-s4-21): `Pooled` is opaque.
#[verifier::external_body]
#[inline(always)]
fn no_pooled<'p>() -> Pooled<'p> {
    Pooled { guard: None, lent: None, fresh: None }
}

// regex-automata's anchoring mode, and the pattern id it may name
// (opaque).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExAnchored(Anchored);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExPatternID(regex_automata::PatternID);

/// Where the search starts: `input`'s span's start.
///
/// Trusted (S-s4-21): regex-automata's `Input`.
#[allow(unreachable_pub)]
pub uninterp spec fn input_start(input: &Input<'_>) -> usize;

// S-s2-23: what the search wrappers rely on of regex-automata's `Input`.
// The start is what was set; `set_start` and `new` are callable (they
// panic only on a start past the end, which the callers never pass).
// (Verus asks for `AsRef` declared as an external trait, which needs the
// unstable `PointeeSized` bound; nothing here relies on `as_ref`.)
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
#[verifier::allow(undeclared_external_trait)]
pub assume_specification<'h, H: ?Sized + AsRef<[u8]>>[ Input::<'h>::new::<H> ](haystack: &'h H) -> (r: Input<'h>)
    ensures
        !input_anchored(&r),
;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<'h>[ Input::<'h>::anchored ](input: Input<'h>, mode: Anchored) -> (r: Input<'h>)
    ensures
        input_start(&r) == input_start(&input),
        input_anchored(&r) == (mode is Yes),
;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<'h>[ Input::<'h>::set_start ](input: &mut Input<'h>, start: usize)
    ensures
        input_start(final(input)) == start,
        input_anchored(final(input)) == input_anchored(old(input)),
;

/// What the engine reads of a built automaton, set when it is built.
#[derive(Clone, Copy, Debug)]
struct Shape {
    /// UTF mode and an `Hir` that is not UTF-8: unit dots (#330), or an
    /// encoded surrogate. A match of either may start on a continuation
    /// unit, where the VM starts none past the start offset.
    unit_starts: bool,
    /// The forward NFA's states, counted when the automaton is built
    /// ([`nfa_counts`], an NFA compiled from the same `Hir` with the meta
    /// engine's settings), or, when that NFA did not build (the meta
    /// engine's did), the automaton's bytes over a state's size, which
    /// bound them (#371). Only [`Shape::inv`] and the tests read it: what
    /// the cost needs of it is folded ([`cost_in`]).
    #[allow(dead_code)]
    states: usize,
    /// Every match starts with a multiline `^` (`Facts::line_start`,
    /// which the `Hir` gives): [`find`] tries no position away from a
    /// line start.
    line_start: bool,
    /// Every match starts with `^` or `\A` (`Facts::start_anchored`): a
    /// search runs anchored at its start.
    start_anchored: bool,
    /// The capture slots of every group, two per group (the PikeVM's slot
    /// table holds them all for each state). Only [`Shape::inv`] and the
    /// tests read it, as [`Shape::states`].
    #[allow(dead_code)]
    capture_slots: usize,
    /// Every group of the pattern is set in every match
    /// ([`every_group_set`]), so a search that needs only group 0 can skip
    /// the capture engine (#188).
    every_group_set: bool,
    /// A look at the start of a match can read the character before it
    /// (`Facts::peeks_back`, which the `Hir` gives).
    peeks_back: bool,
    /// A look at the end of a match can read the character after it
    /// (`Facts::peeks_ahead`).
    peeks_ahead: bool,
    /// At least the memory of any of its search states after a search
    /// ([`memory_bound`] of [`Shape::capture_slots`] and
    /// [`Shape::counts`], BD1).
    bound: usize,
    /// The forward NFA's counts the bound is computed from ([`nfa_counts`]),
    /// which the per-engine premises name ([`engines_within`]). Only
    /// [`Shape::inv`] and the tests read it, as [`Shape::states`].
    #[allow(dead_code)]
    counts: Option<NfaCounts>,
    /// The fewest units a match spans (the `Hir`'s `minimum_len`, 0 when
    /// it gives none).
    min_len: usize,
    /// The most units a match spans when every match starts at the
    /// subject's start and ends at its end (`\A` or `^`, and `\z` or a
    /// tail `$`, the `Hir`'s look prefix and suffix): a longer subject has
    /// none, as the meta engine's `is_impossible` answers.
    whole_max: Option<usize>,
    /// The PikeVM's search state, in bytes, that [`cost_in`] holds to the
    /// heap limit ([`heap_need`]).
    heap_bytes: usize,
    /// [`cost_in`]'s work for a search that tracks one capture pair (a
    /// match-only search).
    one: Work,
    /// [`cost_in`]'s work for a search that tracks every pair.
    all: Work,
    /// The pattern's units overlap themselves past [`OVERLAP_FROM`]
    /// ([`overlap_past`], #1871, #1880): a call on a subject
    /// goes to the VM ([`per_position_in`]). Only [`Shape::inv`] and the
    /// tests read it: the cost folds it into [`Shape::one`] and
    /// [`Shape::all`].
    #[allow(dead_code)]
    overlap: bool,
    /// A UTF pattern led by a wide class (`class::leads_wide`): its dense
    /// DFA's unanchored start is no run (`dense::build_for`).
    wide_lead: bool,
    /// The capture search's groups come from the match's span
    /// ([`Built::brackets`], or CAP's state), so its match-only search
    /// answers it, cheaper than the one-pass table ([`table_route`]).
    span_groups: bool,
}

impl Shape {
    /// The parts of a call's cost that depend on the automaton alone are
    /// its states' and capture slots' ([`cost_spec`]), and the memory
    /// bound is [`bound_spec`] of its capture slots and counts (BD1).
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.bound == bound_spec(self.capture_slots, self.counts)
        &&& self.heap_bytes == heap_need(self.states, self.capture_slots)
        &&& self.one == work_spec(self.states, 1, self.capture_slots, self.overlap)
        &&& self.all == work_spec(self.states, self.capture_slots / 2, self.capture_slots, self.overlap)
    }
}

/// A search's worst case at one position, in state visits, and the most
/// positions within [`FREE_WORK`] at that rate ([`work_spec`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Work {
    per_position: usize,
    free: usize,
}

/// The shape `linear`'s automaton was built with ([`shape_of`]).
uninterp spec fn shape_spec(linear: &Linear) -> Shape;

/// `built.shape`.
///
/// Trusted (S-s4-21): `Built` is opaque.
#[verifier::external_body]
#[inline(always)]
fn shape_of<'b>(built: &'b Built, Ghost(linear): Ghost<&Linear>) -> (r: &'b Shape)
    requires
        *built == built_of(linear),
    ensures
        r.capture_slots == spec_slots(built),
        r.counts == spec_counts(built),
        r.unit_starts == ra_unit_starts(linear),
        *r == shape_spec(linear),
        shape_holds(linear),
{
    &built.shape
}

/// `built.code`: the mapper `pcre2_jit_compile` gave the automaton and the
/// native code made with it (`native::native_of`,
/// `native::dense_walked`).
///
/// Trusted (S-s4-21): `Built` is opaque.
#[verifier::external_body]
#[inline(always)]
fn cells_of(built: &Built) -> &native::NativeCells {
    &built.code
}

/// How many patterns' search states a match data keeps ([`take_slot`]):
/// PHP runs several patterns in turn on one match data (a Markdown
/// renderer's six `preg_replace`s), each many times. A fresh state is a
/// few KiB, and its lazy DFA caches grow with use. BD1 bounds every
/// state ([`memory_bound`]), so a match data keeps at most `OWN_SLOTS`
/// states, each within its pattern's bound. On top of that, every
/// [`OWN_CHECK`]th take of a state from the list ([`take_slot`]) measures
/// all of them and drops any past [`local::ENTRY_BYTES`], as the thread's
/// cache drops one; the state of a pattern run in a row is not measured
/// while it keeps running.
const OWN_SLOTS: usize = 8;

/// How often [`take_slot`] measures a match data's own states: on every this
/// many takes of one from the list.
const OWN_CHECK: u32 = 64;

/// The calls a match data makes before a pattern it runs twice in a row
/// gets a state of its own ([`take_slot`]). One made per subject and run
/// a few times on it (GLib's) would make a cold state per subject (#1271);
/// it uses the pool's, which stays warm.
const OWN_AFTER: u32 = 64;

/// The pattern's search state for this call. A pattern a match data runs
/// twice in a row, once it has made [`OWN_AFTER`] calls, gets one of its
/// own in the match data, which keeps
/// [`OWN_SLOTS`] of them and gives up the one used longest ago for the
/// next (#251), and so does the pattern's first search
/// ([`Linear::first_search`]) on a match data that has made a call before:
/// a pattern searched again on that match data keeps it, so its pool makes
/// no second state. Otherwise the
/// pattern's first thread to ask its pool (`Built::owner`) takes one
/// there, whose owner it is (a
/// thread-local lookup and two atomic accesses, no lock), and marks the
/// pool as owned (`Built::ready`). Any other thread borrows its own
/// thread's state for the pattern ([`local`]), from its first call on that
/// thread; one whose entry is lent already or over a bound uses the pool,
/// behind its mutex, once it is owned, and a state of the call's own
/// before. So no thread but the owner asks the pool first, and the pool's
/// owner is always `Built::owner`. `pooled` holds the state until the
/// call ends, and gives a borrowed one back ([`pooled_slot`]).
///
/// Every state is one of `built`'s. The match data's states and the
/// thread's outlive the call, and a call that unwinds leaves them in place
/// (the C API catches the panic), so no contract carries what they hold
/// from one call to the next: the call uses a kept state only when it is
/// `built`'s ([`belongs`]), which every one is.
#[inline(always)]
fn take_slot<'a, 'p: 'a>(
    built: &'p Built,
    meta: &'p Meta,
    cache: &'a mut Cache,
    linear: &Linear,
    pooled: &'a mut Pooled<'p>,
) -> (r: &'a mut Slot)
    requires
        *meta == spec_meta(*built),
    ensures
        slot_ok(r, built),
{
    let own = &mut cache.own;
    let last = &mut cache.last;
    let takes = &mut cache.takes;
    let calls = &mut cache.calls;
    // The most recently used is last. A pattern with a state of its own
    // uses it on every call, so the last call's pattern has it last if it
    // has one. Every `OWN_CHECK`th take from the list (a call whose pattern
    // is not the last call's) measures every state in it: one past
    // `local::ENTRY_BYTES` is dropped, as the thread's cache drops one, and a
    // call whose state went goes on as for a pattern without one. (The heap
    // check measures only when the pattern's bound could pass the limit,
    // BD1, so it cannot tell.)
    let id = linear.id;
    let n = own.len();
    let prev = std::mem::replace(last, id);
    let young = *calls < OWN_AFTER;
    if young {
        *calls += 1;
    }
    // A young match data's run uses the pool's state (#1271).
    let twice = prev == id && !young;
    if prev == id && n > 0 && own[n - 1].0 == id && belongs(&own[n - 1].1, built) {
        return &mut own[n - 1].1;
    }
    // A pattern's first search takes a state of the match data's own, as
    // a pattern run twice in a row does: one run again keeps it, and its
    // pool makes no second state. Only on a match data that has made a
    // call before (`prev`): one made per call (Varnish's, HAProxy's
    // before 3.4) would drop the state with it, and its next call would
    // make the pool's too.
    let first = prev != id && linear.first_search() && prev != 0;
    if (twice || first || n > 0) && own_slot(built, meta, own, twice || first, id).is_some() {
        *takes = takes.wrapping_add(1);
        if takes.is_multiple_of(OWN_CHECK) {
            trim_own(own);
        }
        let k = own.len();
        if k > 0 && own[k - 1].0 == id && belongs(&own[k - 1].1, built) {
            return &mut own[k - 1].1;
        }
    }
    // The pattern's first thread uses its pool, whose owner pays no lock
    // (GNU grep, PHP, a single worker); any other thread asks its own
    // cache, whether the match data is made per call (Varnish's) or kept
    // for many (HAProxy 3.4's, one per thread).
    let took = match local::take(id, built, meta) {
        local::Took::Lent(slot) if !belongs(&slot, built) => local::Took::Pool,
        took => took,
    };
    pooled_slot(built, meta, pooled, id, took)
}

/// Drops each of the match data's own states whose memory is past
/// [`local::ENTRY_BYTES`] ([`take_slot`]), keeping the others in order.
fn trim_own(own: &mut Vec<(u64, Box<Slot>)>) {
    let mut i: usize = 0;
    while i < own.len()
        invariant
            i <= own@.len(),
        decreases own@.len() - i,
    {
        if cache_memory(&mut own[i].1) > local::ENTRY_BYTES {
            own.remove(i);
        } else {
            i += 1;
        }
    }
}

/// Whether `slot` is a state of `built`'s pattern: its owner
/// ([`Slot::owner`]) is `built`'s id.
///
/// Trusted (S-s4-26): `Built` and `Slot` are opaque. Every state is made
/// by `Slot::new` with its pattern's regex and id (`local::new_slot`,
/// `pooled_slot` and the pool's maker pass `Built::id`), and ids are
/// unique per pattern, so a
/// state with `built`'s id is one `built`'s regex made, each of its caches
/// within its engine's term (BD1's per-engine premises, S-bd1-1 to
/// S-bd1-5).
#[verifier::external_body]
#[inline(always)]
fn belongs(slot: &Slot, built: &Built) -> (r: bool)
    ensures
        r ==> slot_ok(slot, built),
{
    slot.owner == built.id
}

/// The state [`take_slot`] gives when the match data has none for the
/// pattern, held in `pooled` until the call ends: the thread's state for
/// the pattern (`Lent`, given back when the call ends), or the pool's (on
/// the owner, which then marks the pool as owned: from then on the other
/// threads may ask it too; on another thread once it is owned), or else a
/// state of the call's own, dropped after it.
///
/// Trusted (S-s4-27): `Built`, `Meta` and `Pooled` are opaque;
/// regex-automata's pool, whose states its maker made (`Slot::new` with
/// `Built::id`), a std atomic, and BD1's per-engine premises (S-bd1-1 to
/// S-bd1-5) for the pool's and a new state's caches.
#[verifier::external_body]
#[inline(always)]
fn pooled_slot<'a, 'p: 'a>(built: &'p Built, meta: &'p Meta, pooled: &'a mut Pooled<'p>, id: u64, took: local::Took) -> (r: &'a mut Slot)
    requires
        *meta == spec_meta(*built),
        took matches local::Took::Lent(s) ==> slot_ok(&*s, built),
    ensures
        slot_ok(r, built),
{
    match took {
        local::Took::Lent(slot) => pooled.lent.insert(Lent(id, None)).1.insert(slot),
        local::Took::Owner => {
            let slot: &mut Slot = pooled.guard.insert(meta.slots.get());
            if !built.ready.load(Ordering::Relaxed) {
                built.ready.store(true, Ordering::Release);
            }
            slot
        },
        local::Took::Pool if built.ready.load(Ordering::Acquire) => pooled.guard.insert(meta.slots.get()),
        local::Took::Pool => pooled.fresh.insert(Box::new(Slot::new(&meta.regex, built.id))),
    }
}

/// The input for a search of `subject` from `start`, anchored or not. (It
/// sets the start with `set_start`, not `range(start..)`, which Verus
/// cannot specify for a generic range; both leave the end at the
/// subject's and panic only past it.)
#[inline(always)]
fn make_input(subject: &[u8], start: usize, anchored: bool) -> (r: Input<'_>)
    ensures
        input_start(&r) == start,
        input_anchored(&r) == anchored,
{
    let mut input = Input::new(subject).anchored(if anchored {
        Anchored::Yes
    } else {
        Anchored::No
    });
    input.set_start(start);
    input
}

/// `input.set_start(at)`.
#[inline(always)]
fn set_input_start(input: &mut Input<'_>, at: usize)
    ensures
        input_start(final(input)) == at,
        input_anchored(final(input)) == input_anchored(old(input)),
{
    input.set_start(at);
}

/// `built`'s meta engine, the one [`meta_ready`] gives: its cell is set
/// once, so every call gives the same engine.
#[allow(unreachable_pub)]
pub uninterp spec fn spec_meta(built: Built) -> Meta;

/// `built`'s meta engine, built now if it waits for its first search
/// ([`Built::meta`]); `None` when it does not build, and the search runs on
/// the VM, as a pattern whose eager build failed does. The searches and
/// their states take the engine this gives, so none runs without it.
///
/// Trusted (S-s4-20): `Built` is opaque; the build is [`meta_of`]'s,
/// over the `Hir` lowered again from `linear`, whose automaton `built` is.
#[verifier::external_body]
#[inline(always)]
fn meta_ready<'a>(linear: &Linear, built: &'a Built) -> (r: Option<&'a Meta>)
    requires
        *built == built_of(linear),
    ensures
        r matches Some(m) ==> *m == spec_meta(*built),
{
    if let Some(m) = built.meta.cell.get() {
        return m.as_ref();
    }
    meta_of(&built.meta, &linear.hir_again()?).map(|(m, _, _)| m)
}

/// [`meta_ready`] for a search: `Err` while another thread holds the build
/// claim ([`Linear::claim_builds`]) and the engine is not built, unless the
/// search waits for it (`block`, #1258).
#[inline(always)]
fn meta_now<'a>(linear: &Linear, built: &'a Built, block: bool) -> (r: Result<Option<&'a Meta>, ()>)
    requires
        *built == built_of(linear),
    ensures
        r matches Ok(Some(m)) ==> *m == spec_meta(*built),
{
    if block || meta_set(built) {
        return Ok(meta_ready(linear, built));
    }
    if !linear.claim_builds() {
        return Err(());
    }
    let m = meta_ready(linear, built);
    linear.release_builds();
    Ok(m)
}

/// Whether `built`'s meta engine cell is set, so [`meta_ready`] only reads
/// it.
///
/// Trusted (S-s4-20): `Built` and `MetaCell` are opaque, and the cell is
/// std's `OnceLock`.
#[verifier::external_body]
#[inline(always)]
fn meta_set(built: &Built) -> bool {
    built.meta.cell.get().is_some()
}

/// One search of `input` with the slot's cache: the match-only search, or
/// the capture search's group 0, written to `start` and `end` when there
/// is one. The match lies inside the input's span, so it starts at or
/// after where the search started.
/// It is the leftmost-first match from where the search starts (S-le1-1):
/// the automaton's anchored match at the first position, from there on
/// (only there when the input is anchored), where it finds one. The
/// capture search leaves that match's groups in the slot. A pattern with
/// [`Built::brackets`] answers its capture search with the match-only
/// search and the group from the span ([`brackets_of`]). `input` is over
/// `subject` (checked in debug builds). `meta` is `built`'s engine
/// ([`meta_ready`]), whose pool or maker made the slot's cache (S-s4-27).
///
/// Trusted (S-s4-21): regex-automata's meta engine; the caches a search of
/// a state of `built` leaves are the per-engine premises (S-bd1-1 to
/// S-bd1-5, [`engines_within`]).
#[allow(clippy::too_many_arguments)]
#[verifier::external_body]
#[inline(always)]
fn search(
    built: &Built,
    meta: &Meta,
    slot: &mut Slot,
    input: &Input<'_>,
    subject: &[u8],
    match_only: bool,
    start: &mut usize,
    end: &mut usize,
    Ghost(linear): Ghost<&Linear>,
) -> (r: bool)
    requires
        *built == built_of(linear),
        *meta == spec_meta(*built),
    ensures
        spec_owner(final(slot)) == spec_owner(old(slot)),
        spec_owner(old(slot)) == spec_built_id(built) ==> engines_within(final(slot), built),
        r ==> input_start(input) <= *final(start) <= *final(end) <= subject@.len(),
        r ==> ra_end(linear, subject@, *final(start) as int) == Some(*final(end) as int),
        r && input_anchored(input) ==> *final(start) == input_start(input),
        r ==> forall|q: int|
            input_start(input) <= q < *final(start) ==> ra_end(linear, subject@, q) is None,
        r && !match_only ==> slot_group(final(slot), 0) is Some,
        r && !match_only ==> forall|g: int|
            slot_group(final(slot), g) == ra_group(linear, subject@, *final(start) as int, g),
        !r ==> forall|q: int|
            input_start(input) <= q <= subject@.len() && (input_anchored(input) ==> q == input_start(input))
                ==> ra_end(linear, subject@, q) is None,
{
    // The input is over `subject`, as the contract takes it.
    debug_assert!(core::ptr::eq(input.haystack(), subject));
    let found = if match_only {
        meta.regex.search_with(&mut slot.cache, input).map(|m| (m.start(), m.end()))
    } else if let Some((before, after)) = built.brackets {
        search_brackets(meta, slot, input, before, after)
    } else {
        meta.regex.search_captures_with(&mut slot.cache, input, &mut slot.captures);
        slot.captures.get_match().map(|m| (m.start(), m.end()))
    };
    match found {
        Some((s, e)) => {
            *start = s;
            *end = e;
            true
        },
        None => false,
    }
}

/// [`search`]'s capture search for a pattern with [`Built::brackets`]: the
/// match-only search, and the group from the match's span
/// ([`brackets_of`]). A match shorter than the widths, which the shape
/// rules out, takes the capture search. Out of line, so that [`search`]'s
/// inlined copies keep their size: inline, md4, md5 and tokenize without
/// the JIT were 0.6 to 1.3% slower.
///
/// Trusted (S-s4-21), as [`search`].
#[verifier::external_body]
#[inline(never)]
fn search_brackets(meta: &Meta, slot: &mut Slot, input: &Input<'_>, before: usize, after: usize) -> Option<(usize, usize)> {
    let m = match meta.regex.search_with(&mut slot.cache, input) {
        Some(m) => m,
        None => {
            slot.captures.set_pattern(None);
            return None;
        },
    };
    // The slots of the one group (`brackets_of`). A match shorter than the
    // widths, or a capture search with no slots for group 1, both of which
    // the shape rules out, takes the capture search.
    match bracket_span(m.start(), m.end(), before, after) {
        Some((s, e)) if slot.captures.slots_mut().len() >= 4 => {
            let at = |x: usize| regex_automata::util::primitives::NonMaxUsize::new(x);
            slot.captures.set_pattern(Some(regex_automata::PatternID::ZERO));
            let slots = slot.captures.slots_mut();
            slots[0] = at(m.start());
            slots[1] = at(m.end());
            slots[2] = at(s);
            slots[3] = at(e);
            Some((m.start(), m.end()))
        },
        _ => {
            meta.regex.search_captures_with(&mut slot.cache, input, &mut slot.captures);
            slot.captures.get_match().map(|m| (m.start(), m.end()))
        },
    }
}

/// The group's span in a match from `start` to `end` with `before` units
/// before the group and `after` after it ([`brackets_of`]), or `None`
/// when the match is shorter than them.
#[inline(always)]
fn bracket_span(start: usize, end: usize, before: usize, after: usize) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some((s, e)) ==> start <= s <= e <= end && s == start + before && e == end - after,
        r is None ==> end < start || end - start < before + after,
{
    if end < start || end - start < before || end - start - before < after {
        return None;
    }
    Some((start + before, end - after))
}

/// [`search`] for the tests, which hold the `Linear` that `built` is built
/// from and pass it as the ghost argument.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
fn search_of(
    linear: &Linear,
    built: &Built,
    slot: &mut Slot,
    input: &Input<'_>,
    subject: &[u8],
    match_only: bool,
    start: &mut usize,
    end: &mut usize,
) -> bool {
    // The contract's premise: `built` is `linear`'s automaton.
    assert!(linear.regex().is_some_and(|b| core::ptr::eq(b, built)));
    let meta = meta_ready(linear, built).unwrap();
    search(built, meta, slot, input, subject, match_only, start, end, Ghost(linear))
}

/// An upper bound on `memory_usage()` of any search state of `regex`
/// after any search, from `counts`, its forward NFA's ([`nfa_counts`]);
/// `usize::MAX` without them: [`bound_spec`], the saturating sum of the
/// five terms ([`bound_terms`]). That it bounds the memory is verified
/// ([`lemma_engines_within_bound`]) over the per-engine premises
/// ([`engines_within`], BD1), each a growth rule of one engine's cache
/// that the reasons below give. The meta engine's cache counts five
/// engines (regex-automata 0.4.18, `meta::Cache`), each by lengths, not
/// capacities:
///
/// - The PikeVM's cache is made on its first search (`PikeVMCache::get`),
///   not with the meta cache, and keeps its size: two sets of active
///   states, each a sparse set of two `states`-long vectors of 4-byte
///   ids and a slot table of `states * slots + max(slots, 2)` one-word
///   slots, with `slots` the capture slots of every group
///   (`SlotTable::reset`). Its stack is empty once a search ends (the
///   epsilon closure pops it to empty).
/// - The one-pass DFA's slots are sized when the meta cache is made: one
///   word for each explicit slot, at most `slots`. The rest of a new
///   cache, the lazy DFAs' first states and the backtracker's visited
///   set, is within those engines' terms, so the build makes no cache to
///   measure.
/// - There are at most [`LAZY_DFAS`] lazy DFAs: the core engine's forward
///   and reverse ones (`hybrid`), and the reverse one the reverse-inner
///   strategy builds for the part before its inner literal
///   (`revhybrid`). Each adds a state only after checking that its cache,
///   with it, stays within its capacity (`state_fits_in_cache`), and
///   clears the cache otherwise; the check counts the closure stack and
///   the scratch state by their capacities, and only those two grow past
///   it. The closure stack holds at most the closure's pushes: one per
///   `BinaryUnion` and one per alternate past the first of a `Union`, at
///   most two per NFA state, because the Thompson compiler gives each
///   alternate of a `Union` a fragment of its own (a compiler that shared
///   fragments between unions would break this). The scratch state is at
///   most `minimum_cache_capacity`'s largest state. Doubled for `Vec`
///   growth, the two are within the minimum capacity, which the build
///   refuses to go below: so at most twice the capacity in all, and the
///   bound takes three times.
/// - The bounded backtracker's visited set covers at most its capacity,
///   rounded up to a block, as the meta engine runs it only on spans of
///   at most `capacity / states - 1` units. Its stack can keep frames
///   after a search that matched. Every frame is pushed when a (state,
///   position) pair is first visited, at most once each per search, or as
///   a position's start: per position, at most one per alternate past the
///   first of a union, one per capture and one start, over at most
///   `capacity / states` positions.
fn memory_bound(slots: usize, counts: Option<NfaCounts>) -> (r: usize)
    ensures
        r == bound_spec(slots, counts),
{
    match counts {
        Some(c) => {
            let t = bound_terms(slots, c);
            t[0].saturating_add(t[1]).saturating_add(t[2]).saturating_add(t[3]).saturating_add(t[4])
        },
        None => usize::MAX,
    }
}

/// [`memory_bound`]'s terms, for `slots` capture slots: the one-pass DFA's
/// slots, the PikeVM's cache, the lazy DFAs, the backtracker's visited set
/// and its frames. A slot-table entry is a word, and four
/// words bound a backtracker frame (two in regex-automata 0.4).
fn bound_terms(slots: usize, counts: NfaCounts) -> (r: [usize; 5])
    ensures
        r@[0] == onepass_term(slots),
        r@[1] == pikevm_term(slots, counts),
        r@[2] == lazy_terms(),
        r@[3] == visited_term(),
        r@[4] == frames_term(counts),
{
    let states = if counts.states == 0 {
        1
    } else {
        counts.states
    };
    let word = core::mem::size_of::<usize>();
    let table_slots = states.saturating_mul(slots).saturating_add(if slots < 2 {
        2
    } else {
        slots
    });
    let pikevm = states.saturating_mul(8).saturating_add(table_slots.saturating_mul(word)).saturating_mul(2);
    let frames = (VISITED_BITS / states).saturating_mul(counts.pushes.saturating_add(1));
    [
        slots.saturating_mul(word),
        pikevm,
        HYBRID_CACHE_CAPACITY.saturating_mul(3).saturating_mul(LAZY_DFAS),
        VISITED_BITS / 8,
        frames.saturating_mul(word.saturating_mul(4)),
    ]
}

/// The NFA's states for the terms: at least one, as `bound_terms` divides
/// by them.
spec fn states_of(c: NfaCounts) -> usize {
    if c.states == 0 {
        1
    } else {
        c.states
    }
}

/// A word's bytes, `size_of::<usize>()`.
spec fn word_spec() -> usize {
    vstd::layout::size_of::<usize>() as usize
}

/// [`bound_terms`]'s one-pass term: a word per capture slot.
spec fn onepass_term(slots: usize) -> usize {
    slots.saturating_mul(word_spec())
}

/// [`bound_terms`]'s PikeVM term: two sets of active states, each two
/// `states`-long vectors of 4-byte ids and a slot table of
/// `states * slots + max(slots, 2)` words.
spec fn pikevm_term(slots: usize, c: NfaCounts) -> usize {
    let states = states_of(c);
    let table_slots = states.saturating_mul(slots).saturating_add(
        if slots < 2 {
            2
        } else {
            slots
        },
    );
    states.saturating_mul(8).saturating_add(table_slots.saturating_mul(word_spec())).saturating_mul(2)
}

/// One lazy DFA's term: three times its capacity.
spec fn lazy_term() -> usize {
    HYBRID_CACHE_CAPACITY.saturating_mul(3)
}

/// [`bound_terms`]'s lazy DFA term: [`LAZY_DFAS`] of [`lazy_term`].
spec fn lazy_terms() -> usize {
    lazy_term().saturating_mul(LAZY_DFAS)
}

/// [`bound_terms`]'s visited-set term: [`VISITED_BITS`] in bytes.
spec fn visited_term() -> usize {
    VISITED_BITS / 8
}

/// [`bound_terms`]'s frame term: the NFA's pushes and a start per
/// position, over the positions the visited set allows, four words a frame.
spec fn frames_term(c: NfaCounts) -> usize {
    ((VISITED_BITS / states_of(c)) as usize).saturating_mul(c.pushes.saturating_add(1)).saturating_mul(
        word_spec().saturating_mul(4),
    )
}

/// [`memory_bound`]: the saturating sum of the five terms, or `usize::MAX`
/// without counts.
spec fn bound_spec(slots: usize, counts: Option<NfaCounts>) -> usize {
    match counts {
        Some(c) => onepass_term(slots).saturating_add(pikevm_term(slots, c)).saturating_add(
            lazy_terms(),
        ).saturating_add(visited_term()).saturating_add(frames_term(c)),
        None => usize::MAX,
    }
}

/// What [`memory_bound`] counts of the forward NFA.
#[derive(Clone, Copy, Debug)]
struct NfaCounts {
    /// Its states.
    states: usize,
    /// The frames a visit of every state pushes in all, in the bounded
    /// backtracker: one per alternate past the first of a union, one per
    /// capture.
    pushes: usize,
    /// Its capture slots, two a group (`GroupInfo::slot_len`): the meta
    /// engine's, which builds the same NFA.
    slots: usize,
}

/// The forward NFA, built from `hir` as the meta engine builds its own
/// ([`nfa_pushes`]), counted; `None` when it does not build.
fn nfa_counts(hir: &Hir) -> Option<NfaCounts> {
    let (per_state, slots) = nfa_pushes(hir)?;
    let mut pushes: usize = 0;
    let mut i: usize = 0;
    while i < per_state.len()
        invariant
            i <= per_state@.len(),
        decreases per_state@.len() - i,
    {
        pushes = pushes.saturating_add(per_state[i]);
        i += 1;
    }
    Some(NfaCounts { states: per_state.len(), pushes, slots })
}

/// The forward NFA, built from `hir` as the meta engine builds its own:
/// for each of its states, the frames a visit of it pushes in the bounded
/// backtracker (the alternates past the first of a `Union`, one for a
/// `BinaryUnion` or a `Capture`, none for the rest); `None` when it does
/// not build. `meta::Config::to_thompson_config` sets `utf8` from
/// `utf8_empty` (off here), the size limit, and otherwise the compiler's
/// defaults (forward, no shrinking, every capture), and a look matcher
/// whose line terminator changes how a look matches, not the states.
/// Also its capture slots, which a lazily built meta engine's searches
/// are sized by ([`Linear::regex`]).
///
/// Trusted (S-bd1-6, BD1): regex-automata's NFA compiler and states; the
/// NFA is the meta engine's, so its counts are the ones the per-engine
/// premises ([`engines_within`]) state their terms over.
#[verifier::external_body]
fn nfa_pushes(hir: &Hir) -> Option<(Vec<usize>, usize)> {
    let config = thompson::Config::new().utf8(false).nfa_size_limit(Some(NFA_SIZE_LIMIT));
    let nfa = thompson::Compiler::new().configure(config).build_from_hir(hir).ok()?;
    let pushes = nfa.states().iter().map(|s| match s {
        thompson::State::Union { alternates } => alternates.len().saturating_sub(1),
        thompson::State::BinaryUnion { .. } | thompson::State::Capture { .. } => 1,
        _ => 0,
    }).collect();
    Some((pushes, nfa.group_info().slot_len()))
}
#[allow(unreachable_pub)]
pub uninterp spec fn spec_cache_memory(slot: &Slot) -> usize;

/// The pattern a search state belongs to: [`spec_built_id`] of the
/// automaton whose cache it is ([`take_slot`]).
#[allow(unreachable_pub)]
pub uninterp spec fn spec_owner(slot: &Slot) -> u64;

/// Tells automata apart, for [`spec_owner`].
#[allow(unreachable_pub)]
pub uninterp spec fn spec_built_id(built: &Built) -> u64;

/// The capture slots `built`'s shape was built with ([`shape_of`]).
#[allow(unreachable_pub)]
pub uninterp spec fn spec_slots(built: &Built) -> usize;

/// The forward NFA's counts `built`'s shape was built with ([`shape_of`]).
uninterp spec fn spec_counts(built: &Built) -> Option<NfaCounts>;

/// The bound on the memory of `built`'s search states ([`memory_bound`] of
/// its capture slots and counts, which [`Shape::inv`] keeps with the
/// shape's bound).
spec fn spec_bound(built: &Built) -> usize {
    bound_spec(spec_slots(built), spec_counts(built))
}

/// The bytes one of the five caches in a search state's meta cache
/// counts, by `engine` (0 to 4): [`mem_pikevm`], [`mem_backtrack`],
/// [`mem_onepass`], [`mem_hybrid`] and [`mem_revhybrid`].
#[allow(unreachable_pub)]
pub uninterp spec fn spec_part(slot: &Slot, engine: int) -> nat;

/// The PikeVM's cache ([`spec_part`] 0).
spec fn mem_pikevm(slot: &Slot) -> nat {
    spec_part(slot, 0)
}

/// The bounded backtracker's cache ([`spec_part`] 1).
spec fn mem_backtrack(slot: &Slot) -> nat {
    spec_part(slot, 1)
}

/// The one-pass DFA's cache ([`spec_part`] 2).
spec fn mem_onepass(slot: &Slot) -> nat {
    spec_part(slot, 2)
}

/// The core engine's lazy DFAs' cache, forward and reverse ([`spec_part`]
/// 3).
spec fn mem_hybrid(slot: &Slot) -> nat {
    spec_part(slot, 3)
}

/// The reverse-inner strategy's lazy DFA's cache ([`spec_part`] 4).
spec fn mem_revhybrid(slot: &Slot) -> nat {
    spec_part(slot, 4)
}

/// S-bd1-1: `meta::Cache::memory_usage` (regex-automata 0.4.18) is the sum
/// of its five caches' `memory_usage`: the PikeVM's, the backtracker's,
/// the one-pass DFA's, the core lazy DFAs' (`hybrid::regex::Cache`: the
/// forward and the reverse one) and the reverse-inner one's. So a search
/// state holds at most three lazy DFA caches ([`LAZY_DFAS`]).
spec fn bd1_sum(slot: &Slot) -> bool {
    spec_cache_memory(slot) as int == mem_pikevm(slot) + mem_backtrack(slot) + mem_onepass(slot) + mem_hybrid(slot)
        + mem_revhybrid(slot)
}

/// S-bd1-2: the one-pass cache holds a word for each explicit slot, sized
/// when the cache is made and never after, at most `slots`.
spec fn bd1_onepass(slot: &Slot, slots: usize) -> bool {
    mem_onepass(slot) <= onepass_term(slots)
}

/// S-bd1-3: the PikeVM's cache, made on its first search and sized by the
/// NFA alone, is within [`pikevm_term`]: its stack is empty after a
/// search, and its two sets of active states are each two `states`-long
/// sparse-set vectors and a slot table of `states * slots + max(slots, 2)`
/// slots.
spec fn bd1_pikevm(slot: &Slot, slots: usize, c: NfaCounts) -> bool {
    mem_pikevm(slot) <= pikevm_term(slots, c)
}

/// S-bd1-4: a lazy DFA's cache, after any search, is at most three times
/// its capacity ([`lazy_term`]): it adds a state only when the cache with
/// it is within the capacity (`state_fits_in_cache`), clearing it
/// otherwise, and only the closure stack's and the scratch state's
/// capacities, within the minimum capacity, grow past that check.
spec fn bd1_lazy(slot: &Slot) -> bool {
    &&& mem_hybrid(slot) <= 2 * lazy_term()
    &&& mem_revhybrid(slot) <= lazy_term()
}

/// S-bd1-5: the backtracker's cache, after any search, is its visited set,
/// at most [`VISITED_BITS`] (the engine refuses longer spans), and the
/// frames its stack keeps: per position, at most the NFA's pushes and a
/// start, over the positions the visited set allows, four words a frame.
spec fn bd1_backtrack(slot: &Slot, c: NfaCounts) -> bool {
    mem_backtrack(slot) <= visited_term() + frames_term(c)
}

/// The per-engine premises BD1 states of a search state of `built`, new,
/// as the pool keeps it, and after any search: the sum (S-bd1-1) and each
/// engine's growth rule (S-bd1-2 to S-bd1-5), over the capture slots and
/// the forward NFA's counts `built` was built with (S-bd1-6). With no
/// counts the bound is `usize::MAX`, and only the sum is stated.
spec fn engines_within(slot: &Slot, built: &Built) -> bool {
    &&& bd1_sum(slot)
    &&& bd1_onepass(slot, spec_slots(built))
    &&& bd1_lazy(slot)
    &&& spec_counts(built) matches Some(c) ==> bd1_pikevm(slot, spec_slots(built), c) && bd1_backtrack(slot, c)
}

/// `a.saturating_add(b)` is at least `x + y` for `x <= a` and `y <= b`, up
/// to `usize::MAX`.
proof fn lemma_saturating_add_ge(a: usize, b: usize, x: int, y: int)
    requires
        0 <= x <= a,
        0 <= y <= b,
    ensures
        a.saturating_add(b) as int >= (if x + y > usize::MAX {
            usize::MAX as int
        } else {
            x + y
        }),
{
}

/// The per-engine premises put a search state's memory within its
/// pattern's bound: the bound's terms cover the five caches one by one,
/// and the saturating sum covers their sum.
proof fn lemma_engines_within_bound(slot: &Slot, built: &Built)
    requires
        engines_within(slot, built),
    ensures
        spec_cache_memory(slot) <= spec_bound(built),
{
    if let Some(c) = spec_counts(built) {
        let slots = spec_slots(built);
        let m = spec_cache_memory(slot) as int;
        let max = usize::MAX as int;
        // No saturation: three lazy DFAs of three capacities fit a u32.
        assert(lazy_term() == 3 * HYBRID_CACHE_CAPACITY);
        assert(lazy_terms() == LAZY_DFAS * lazy_term());
        let p0 = mem_onepass(slot) as int;
        let p1 = mem_pikevm(slot) as int;
        let p2 = (mem_hybrid(slot) + mem_revhybrid(slot)) as int;
        let p3 = mem_backtrack(slot) as int;
        assert(p2 <= lazy_terms());
        let t3 = visited_term();
        let t4 = frames_term(c);
        let v = if p3 <= t3 {
            p3
        } else {
            t3 as int
        };
        let f = p3 - v;
        assert(0 <= f <= t4);
        let s1 = onepass_term(slots).saturating_add(pikevm_term(slots, c));
        let s2 = s1.saturating_add(lazy_terms());
        let s3 = s2.saturating_add(t3);
        let s4 = s3.saturating_add(t4);
        lemma_saturating_add_ge(onepass_term(slots), pikevm_term(slots, c), p0, p1);
        let q1 = if p0 + p1 > max {
            max
        } else {
            p0 + p1
        };
        lemma_saturating_add_ge(s1, lazy_terms(), q1, p2);
        let q2 = if q1 + p2 > max {
            max
        } else {
            q1 + p2
        };
        lemma_saturating_add_ge(s2, t3, q2, v);
        let q3 = if q2 + v > max {
            max
        } else {
            q2 + v
        };
        lemma_saturating_add_ge(s3, t4, q3, f);
        assert(s4 == spec_bound(built));
        assert(m == p0 + p1 + p2 + p3);
        assert(m <= max);
    }
}
/// The most searches in a row [`Backoff`] skips the tries for.
const TRIES_SKIP_MAX: u32 = 1023;

/// When [`find`]'s anchored tries run, in one search state. Where they
/// seldom find the match (a rule set's scans of ordinary requests) they
/// cost more than they save, so each search whose tries find no match
/// doubles the searches that skip them after it (1, 3, 7, ..., up to
/// [`TRIES_SKIP_MAX`]), and one whose tries find the match ends that.
#[derive(Debug, Default)]
pub(crate) struct Backoff {
    /// How many more searches skip the tries.
    skip: u32,
    /// How many searches the last failure made skip them.
    window: u32,
}

impl Backoff {
    /// This search runs the tries.
    fn allows(&mut self) -> bool {
        if self.skip > 0 {
            self.skip -= 1;
            false
        } else {
            true
        }
    }

    /// The tries found the match (`paid`) or not.
    fn ended(&mut self, paid: bool) {
        if paid {
            self.window = 0;
        } else {
            self.window = if self.window >= TRIES_SKIP_MAX / 2 {
                TRIES_SKIP_MAX
            } else {
                self.window * 2 + 1
            };
            self.skip = self.window;
        }
    }
}

/// `slot` is a search state of `built`'s pattern, each of its caches
/// within its engine's term ([`engines_within`], BD1), so its memory within
/// the bound ([`lemma_engines_within_bound`]): what [`take_slot`] gives and
/// [`search`] keeps.
spec fn slot_ok(slot: &Slot, built: &Built) -> bool {
    spec_owner(slot) == spec_built_id(built) && engines_within(slot, built)
}

/// `slot.backoff.allows()`: this search runs the tries ([`Backoff`]).
///
/// Trusted (S-s4-21): `Slot` is opaque; its `Backoff` is apart from its
/// cache and its groups.
#[verifier::external_body]
#[inline(always)]
fn tries_allowed(slot: &mut Slot) -> (r: bool)
    ensures
        spec_owner(&*final(slot)) == spec_owner(&*old(slot)),
        spec_cache_memory(&*final(slot)) == spec_cache_memory(&*old(slot)),
        forall|e: int| #[trigger] spec_part(&*final(slot), e) == spec_part(&*old(slot), e),
        forall|g: int| #[trigger] slot_group(&*final(slot), g) == slot_group(&*old(slot), g),
{
    slot.backoff.allows()
}

/// `slot.backoff.ended(paid)`: the tries found the match or not
/// ([`Backoff`]).
///
/// Trusted (S-s4-21): as [`tries_allowed`].
#[verifier::external_body]
#[inline(always)]
fn tries_ended(slot: &mut Slot, paid: bool)
    ensures
        spec_owner(&*final(slot)) == spec_owner(&*old(slot)),
        spec_cache_memory(&*final(slot)) == spec_cache_memory(&*old(slot)),
        forall|e: int| #[trigger] spec_part(&*final(slot), e) == spec_part(&*old(slot), e),
        forall|g: int| #[trigger] slot_group(&*final(slot), g) == slot_group(&*old(slot), g),
{
    slot.backoff.ended(paid);
}

/// [`find`] ends without a match: a failure for the backoff, as the
/// unanchored search alone answers a miss as fast. Returns `false`.
fn tries_missed(slot: &mut Slot) -> (r: bool)
    ensures
        !r,
        spec_owner(&*final(slot)) == spec_owner(&*old(slot)),
        spec_cache_memory(&*final(slot)) == spec_cache_memory(&*old(slot)),
        forall|e: int| #[trigger] spec_part(&*final(slot), e) == spec_part(&*old(slot), e),
{
    tries_ended(slot, false);
    false
}

/// The largest pattern (`Facts::size`, its expanded size) whose unanchored
/// searches always try start positions ([`Linear::tries`]). A larger one (a
/// rule set's alternation of keywords) has common start positions that
/// seldom start a match, and a failed round of tries over its automaton
/// costs thousands of instructions, more than the backoff's probes save,
/// so it tries them on a profile ([`Linear::tries_big`],
/// [`Linear::note_try`]): only while its first [`ENTRY_WINDOW`] rounds
/// run, and after them only if most of those found the match.
const TRIES_MAX_SIZE: u32 = 64;

/// [`Linear::try_profile`]'s fields.
const TRY_FAIL: u32 = 1 << 8;
const TRY_ON: u32 = 1 << 30;
const TRY_OFF: u32 = 1 << 31;

/// The shortest rest of the subject [`find`] tries start positions in: on
/// a shorter one the reverse pass they save costs less than an anchored
/// search that fails (a line of `git grep`, a request header).
pub(crate) const TRIES_MIN_REST: usize = 64;

/// The longest rest of the subject an unanchored search walks the dense DFA
/// on when its start is not a run, once the dense route is open
/// ([`Linear::dense_route`]): up to it the walk costs no more than the meta
/// engine's search state and its reverse pass (#1256).
pub(crate) const DENSE_SHORT_REST: usize = 64;

/// How many start positions [`find`] tries with an anchored search before
/// it searches unanchored from the next one.
const ANCHORED_TRIES: u32 = 4;

/// The start-of-match scan [`find`] runs for `linear` in a call from
/// `call_start`: the VM's optimizations in bytes (`Linear::set_starts`),
/// unanchored, without FIRSTLINE or partial matching.
spec fn scan_of(linear: &Linear, call_start: usize) -> StartScan<u8> {
    StartScan {
        start_offset: call_start,
        utf: linear.spec_facts().utf,
        anchored: false,
        firstline: false,
        newline: linear.newline,
        partial: false,
        opt: linear.starts,
    }
}

/// Whether the VM's start-of-match skip leaves every automaton match to
/// try: not under MATCH_INVALID_UTF when the VM tries only line starts
/// (`startline`, from a leading `.*`) and the automaton's matches need not
/// start at one, as its `.*` stops at an invalid sequence and can match
/// right after one (#954, #1358).
spec fn start_skip_sound(linear: &Linear) -> bool {
    !(linear.spec_facts().invalid_utf && linear.starts.startline && !shape_spec(linear).line_start)
}

/// [`StartScan::optimize`] from `at`, in a search from `scan`'s start
/// offset: the next position its optimizations leave to try, or none.
///
/// Trusted (S-op1-4): `scan` holds the VM's start-of-match facts for the
/// pattern, whose optimizations skip only positions where the VM's attempt
/// fails (SO1); where S-le1-1 holds ([`seam_at`]) that attempt is the
/// automaton's. The start-of-line skip passes over automaton matches in
/// the case [`start_skip_sound`] excludes, so the contract asks for it.
#[verifier::external_body]
#[inline(always)]
fn starts_from(
    scan: &StartScan<u8>,
    subject: &[u8],
    at: usize,
    first_found: &mut (Option<usize>, Option<usize>),
    req_found: &mut Option<usize>,
    Ghost(linear): Ghost<&Linear>,
) -> (r: Start)
    requires
        at <= subject@.len(),
        *scan == scan_of(linear, scan.start_offset),
        start_skip_sound(linear),
    ensures
        r matches Start::At(a) ==> at <= a <= subject@.len() && forall|q: int|
            at <= q < a && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
        r is Stop ==> forall|q: int|
            at <= q <= subject@.len() && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
{
    scan.optimize(subject, subject, at, first_found, req_found)
}

/// The prefilter's next candidate at or after `at` ([`prefilter::Prefilter::candidate`]).
///
/// Trusted (S-op1-4): `pf` is the VM's prefilter for the pattern
/// (`Program::prefilter`), whose candidates skip only positions where the
/// VM's attempt fails (#187); where S-le1-1 holds ([`seam_at`]) that
/// attempt is the automaton's.
#[verifier::external_body]
#[inline(always)]
fn candidate_from(
    pf: &prefilter::Prefilter,
    subject: &[u8],
    at: usize,
    unchecked: bool,
    memory: &mut prefilter::Memory,
    Ghost(linear): Ghost<&Linear>,
) -> (r: Option<usize>)
    requires
        at <= subject@.len(),
        prefilter::memory_within(*old(memory), subject@.len() as int),
    ensures
        prefilter::memory_within(*final(memory), subject@.len() as int),
        r matches Some(c) ==> at <= c <= subject@.len() && forall|q: int|
            at <= q < c && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
        r is None ==> forall|q: int|
            at <= q <= subject@.len() && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
{
    pf.candidate(subject, at, unchecked, memory)
}

/// What the automaton's matches have in common (S-op1-5), from the facts
/// the verified lowering recorded of its `Hir` ([`Shape`]): a match spans
/// at least [`Shape::min_len`] units, the whole subject of at most
/// [`Shape::whole_max`], starts at a line start under
/// [`Shape::line_start`] and at the subject's start under
/// [`Shape::start_anchored`]. [`shape_of`] states it (S-op1-5:
/// regex-syntax's `minimum_len`, `maximum_len` and look sets describe the
/// automaton built from the same `Hir`).
spec fn shape_holds(linear: &Linear) -> bool {
    forall|s: Seq<u8>, q: int|
        #![trigger ra_end(linear, s, q)]
        ra_end(linear, s, q) matches Some(e) ==> {
            &&& q <= e <= s.len()
            &&& e - q >= shape_spec(linear).min_len
            &&& shape_spec(linear).whole_max matches Some(m) ==> s.len() <= m
            &&& shape_spec(linear).line_start ==> q == 0 || (0 < q <= s.len() && s[q - 1]
                == linear.spec_facts().newline)
            &&& shape_spec(linear).start_anchored ==> q == 0
        }
}

/// One character on from `at` (`StartScan::next_char` in bytes): one unit,
/// then, in UTF mode, the continuation units after it.
#[inline(always)]
#[verifier::spinoff_prover]
fn next_start(subject: &[u8], at: usize, multi: bool) -> (r: usize)
    requires
        at < subject@.len(),
    ensures
        at < r <= subject@.len(),
        forall|k: int| at < k < r ==> multi && #[trigger] cont(subject@, k),
{
    cg_pcre2_syntax::units::units_len(subject);
    let mut r = at + 1;
    while r < subject.len() && multi && is_continuation_at(subject, r)
        invariant
            at < r <= subject@.len(),
            forall|k: int| at < k < r ==> multi && #[trigger] cont(subject@, k),
        decreases subject@.len() - r,
    {
        r += 1;
    }
    r
}

/// The positions after `a` up to `next` are continuation units, which a
/// search from `call_start` does not try in UTF mode: what holds up to `a`
/// holds up to `next`.
proof fn lemma_cont_skip(linear: &Linear, s: Seq<u8>, call_start: int, from: int, a: int, next: int, utf: bool)
    requires
        call_start <= from <= a < next,
        forall|q: int|
            from <= q <= a && tries(s, call_start, false, utf, q) && seam_at(linear, s, q) ==> ra_end(linear, s, q) is None,
        forall|k: int| a < k < next ==> utf && #[trigger] cont(s, k),
    ensures
        forall|q: int|
            from <= q < next && tries(s, call_start, false, utf, q) && seam_at(linear, s, q) ==> ra_end(linear, s, q) is None,
{
    assert forall|q: int|
        from <= q < next && tries(s, call_start, false, utf, q) && seam_at(linear, s, q) implies ra_end(linear, s, q) is None by {
        if q > a {
            assert(a < q < next);
            assert(cont(s, q));
            assert(utf);
        }
    }
}

/// The leftmost match of an unanchored search from `from` in a call from
/// `call_start` with the match options `opts`, written to `start` and
/// `end` as [`search`] writes it.
///
/// The VM's start-of-match optimizations (`linear.starts`) and its
/// prefilter pick the positions to try, as in its start-position loop,
/// and the search tries an anchored search at each of the first
/// [`ANCHORED_TRIES`]. An anchored search runs the one-pass DFA, or the
/// lazy DFA forward and a capture engine, over the match alone, where the
/// unanchored capture search also runs the lazy DFA in reverse to find
/// its start. No match starts anywhere else, so the first position that
/// matches gives the leftmost match, and the search ends where the VM's
/// does. After that many failures the unanchored search goes on from the
/// next position, so a call costs at most that many searches more than
/// the unanchored one, and stays linear.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn find<U: CodeUnit, const N: usize>(
    built: &Built,
    meta: &Meta,
    slot: &mut Slot,
    subject: &[u8],
    from: usize,
    call_start: usize,
    linear: &Linear,
    line_start: bool,
    prefilter: &LinearPrefilter<'_, U>,
    opts: u32,
    match_only: bool,
    table: Option<&onepass::OnePass>,
    start: &mut usize,
    end: &mut usize,
    op_slots: &mut Option<[usize; N]>,
    paid: &mut bool,
) -> (r: bool)
    requires
        *meta == spec_meta(*built),
        table matches Some(t) ==> t.slots <= N <= onepass::WIDE,
        table matches Some(t) ==> t.wf() && t.answers() && table_of(*built) == Some(*t),
        slot_ok(&*old(slot), built),
        call_start <= from <= subject@.len(),
        *built == built_of(linear),
        line_start == shape_spec(linear).line_start,
        shape_holds(linear),
        start_skip_sound(linear),
    ensures
        slot_ok(&*final(slot), built),
        r ==> from <= *final(start) <= *final(end) <= subject@.len(),
        r ==> ra_end(linear, subject@, *final(start) as int) == Some(*final(end) as int),
        r ==> forall|q: int|
            from <= q < *final(start) && tries(subject@, call_start as int, false, linear.spec_facts().utf, q)
                && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
        r && !match_only ==> last_group(final(slot), *final(op_slots), *final(start) as int, *final(end) as int, 0) is Some,
        r && !match_only ==> forall|g: int|
            last_group(final(slot), *final(op_slots), *final(start) as int, *final(end) as int, g) == ra_group(
                linear,
                subject@,
                *final(start) as int,
                g,
            ),
        !r ==> forall|q: int|
            from <= q <= subject@.len() && tries(subject@, call_start as int, false, linear.spec_facts().utf, q)
                && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
{
    let len = subject.len();
    let f = &linear.facts;
    let scan = StartScan {
        start_offset: call_start,
        utf: f.utf,
        anchored: false,
        firstline: false,
        newline: linear.newline,
        partial: false,
        opt: linear.starts,
    };
    let ghost s = subject@;
    let ghost utf = linear.spec_facts().utf;
    // The subject is UTF-8 that was not checked (`Prefilter::candidate`).
    let unchecked = f.utf && opts & NO_UTF_CHECK != 0;
    let mut first_found: (Option<usize>, Option<usize>) = (None, None);
    let mut req_found: Option<usize> = None;
    let mut memory = prefilter::Memory::empty();
    let mut at = from;
    let mut tried: u32 = 0;
    // A position failed, by a try or because no match starts there.
    let mut failed = false;
    loop
        invariant
            *meta == spec_meta(*built),
            table matches Some(t) ==> t.wf() && t.answers() && table_of(*built) == Some(*t),
            table matches Some(t) ==> t.slots <= N <= onepass::WIDE,
            call_start <= from <= at <= len,
            len == subject@.len(),
            s == subject@,
            utf == linear.spec_facts().utf,
            scan == scan_of(linear, call_start),
            *f == linear.spec_facts(),
            *built == built_of(linear),
            slot_ok(&*slot, built),
            line_start == shape_spec(linear).line_start,
            shape_holds(linear),
            start_skip_sound(linear),
            tried < ANCHORED_TRIES,
            prefilter::memory_within(memory, len as int),
            forall|q: int|
                from <= q < at && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q)
                    ==> ra_end(linear, s, q) is None,
        decreases len - at,
    {
        let a = match starts_from(&scan, subject, at, &mut first_found, &mut req_found, Ghost(linear)) {
            Start::At(a) => a,
            Start::Stop => {
                proof {
                    assert forall|q: int|
                        from <= q <= len && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q) implies ra_end(
                        linear,
                        s,
                        q,
                    ) is None by {
                        if q >= at {
                        }
                    }
                }
                return tries_missed(slot);
            },
        };
        proof {
            assert forall|q: int|
                from <= q < a && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q) implies ra_end(
                linear,
                s,
                q,
            ) is None by {
                if q >= at {
                }
            }
        }
        // The optimizations pick the positions (a first code unit, a start of
        // line, a start bitmap), so the prefilter starts after the first
        // failed position, as in the VM's loop: a try often matches at the
        // first, where the prefilter would only confirm it.
        let pf = if failed {
            prefilter.get()
        } else {
            None
        };
        if let Some(pf) = pf {
            let c = match candidate_from(pf, subject, a, unchecked, &mut memory, Ghost(linear)) {
                Some(c) => c,
                None => {
                    proof {
                        assert forall|q: int|
                            from <= q <= len && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q) implies ra_end(
                            linear,
                            s,
                            q,
                        ) is None by {
                            if q >= a {
                            }
                        }
                    }
                    return tries_missed(slot);
                },
            };
            // No match starts before `c`: the optimizations go on from
            // there, or from the end of the character it is in.
            if c > a {
                proof {
                    assert forall|q: int|
                        from <= q < c && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q) implies ra_end(
                        linear,
                        s,
                        q,
                    ) is None by {
                        if q >= a {
                        }
                    }
                }
                at = c;
                while scan.utf && is_continuation_at(subject, at)
                    invariant
                        *meta == spec_meta(*built),
                        a < at <= len,
                        slot_ok(&*slot, built),
                        len == subject@.len(),
                        s == subject@,
                        scan.utf == utf,
                        call_start <= from <= a,
                        forall|q: int|
                            from <= q < at && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q)
                                ==> ra_end(linear, s, q) is None,
                    decreases len - at,
                {
                    at += 1;
                }
                continue;
            }
        }
        // A pattern whose every match starts with a multiline `^` starts
        // none away from a line start, where the VM still tries the start
        // offset.
        if line_start && a > 0 && subject[a - 1] != f.newline {
            proof {
                assert(shape_holds(linear));
                assert(s[a - 1] != linear.spec_facts().newline);
                assert(shape_spec(linear).line_start);
                assert(ra_end(linear, s, a as int) is None);
            }
            if a >= len {
                proof {
                    assert forall|q: int|
                        from <= q <= len && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q) implies ra_end(
                        linear,
                        s,
                        q,
                    ) is None by {
                        if q == a {
                        }
                    }
                }
                return tries_missed(slot);
            }
            failed = true;
            let next = next_start(subject, a, f.utf);
            assert(next > a + 1 ==> cont(subject@, (a + 1) as int));
            assert(next > a + 1 ==> f.utf);
            assert(forall|k: int| a < k < next ==> f.utf && #[trigger] cont(subject@, k));
            assert(forall|k: int| a < k < next ==> #[trigger] cont(subject@, k));
            proof {
                assert(scan.utf == utf);
                assert(ra_end(linear, s, a as int) is None);
                assert forall|q: int|
                    from <= q <= a && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q) implies ra_end(
                    linear,
                    s,
                    q,
                ) is None by {
                    if q < a {
                    }
                }
                assert forall|k: int| a < k < next implies utf && #[trigger] cont(s, k) by {
                    assert(f.utf && cont(subject@, k));
                }
                lemma_cont_skip(linear, s, call_start as int, from as int, a as int, next as int, utf);
            }
            at = next;
            continue;
        }
        let hit = match table {
            Some(op) if !match_only => search_onepass(op, built, subject, a, start, end, op_slots, linear),
            _ => {
                *op_slots = None;
                search(built, meta, slot, &make_input(subject, a, true), subject, match_only, start, end, Ghost(linear))
            },
        };
        if hit {
            *paid = true;
            return true;
        }
        // No match at `a` either.
        assert(ra_end(linear, s, a as int) is None);
        if a >= len {
            proof {
                assert forall|q: int|
                    from <= q <= len && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q) implies ra_end(
                    linear,
                    s,
                    q,
                ) is None by {
                    if q == a {
                    }
                }
            }
            return tries_missed(slot);
        }
        failed = true;
        let next = next_start(subject, a, f.utf);
        assert(next > a + 1 ==> cont(subject@, (a + 1) as int));
        assert(next > a + 1 ==> f.utf);
        assert(forall|k: int| a < k < next ==> f.utf && #[trigger] cont(subject@, k));
        assert(forall|k: int| a < k < next ==> #[trigger] cont(subject@, k));
        proof {
            assert(scan.utf == utf);
            assert forall|q: int|
                from <= q <= a && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q) implies ra_end(
                linear,
                s,
                q,
            ) is None by {
                if q < a {
                }
            }
            assert forall|k: int| a < k < next implies utf && #[trigger] cont(s, k) by {
                assert(f.utf && cont(subject@, k));
            }
            lemma_cont_skip(linear, s, call_start as int, from as int, a as int, next as int, utf);
        }
        at = next;
        if tried + 1 >= ANCHORED_TRIES {
            break;
        }
        tried += 1;
    }
    tries_ended(slot, false);
    *op_slots = None;
    search(built, meta, slot, &make_input(subject, at, false), subject, match_only, start, end, Ghost(linear))
}

/// [`find`] from `call_start`, going on one unit past an empty match on a
/// continuation unit after the start, as `exec`'s own loop does (a
/// pattern that tries start positions has no unit dots, `Linear::tries`).
/// Out of line, so `exec`'s path without the tries stays as small.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn find_utf<U: CodeUnit, const N: usize>(
    built: &Built,
    meta: &Meta,
    slot: &mut Slot,
    subject: &[u8],
    call_start: usize,
    linear: &Linear,
    line_start: bool,
    prefilter: &LinearPrefilter<'_, U>,
    opts: u32,
    match_only: bool,
    table: Option<&onepass::OnePass>,
    begin: &mut usize,
    m_end: &mut usize,
    op_slots: &mut Option<[usize; N]>,
    paid: &mut bool,
) -> (r: bool)
    requires
        *meta == spec_meta(*built),
        table matches Some(t) ==> t.slots <= N <= onepass::WIDE,
        table matches Some(t) ==> t.wf() && t.answers() && table_of(*built) == Some(*t),
        slot_ok(&*old(slot), built),
        call_start <= subject@.len(),
        subject@.len() <= isize::MAX,
        *built == built_of(linear),
        line_start == shape_spec(linear).line_start,
        shape_holds(linear),
        start_skip_sound(linear),
    ensures
        slot_ok(&*final(slot), built),
        r ==> call_start <= *final(begin) <= *final(m_end) <= subject@.len(),
        r ==> ra_end(linear, subject@, *final(begin) as int) == Some(*final(m_end) as int),
        r ==> !(linear.spec_facts().utf && *final(begin) == *final(m_end) && *final(begin) > call_start && cont(
            subject@,
            *final(begin) as int,
        )),
        r ==> forall|q: int|
            call_start <= q < *final(begin) && tries(subject@, call_start as int, false, linear.spec_facts().utf, q)
                && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
        r && !match_only ==> last_group(final(slot), *final(op_slots), *final(begin) as int, *final(m_end) as int, 0) is Some,
        r && !match_only ==> forall|g: int|
            last_group(final(slot), *final(op_slots), *final(begin) as int, *final(m_end) as int, g) == ra_group(
                linear,
                subject@,
                *final(begin) as int,
                g,
            ),
        !r ==> forall|q: int|
            call_start <= q <= subject@.len() && tries(subject@, call_start as int, false, linear.spec_facts().utf, q)
                && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
{
    let ghost s = subject@;
    let ghost utf = linear.spec_facts().utf;
    let mut from = call_start;
    loop
        invariant
            *meta == spec_meta(*built),
            table matches Some(t) ==> t.wf() && t.answers() && table_of(*built) == Some(*t),
            table matches Some(t) ==> t.slots <= N <= onepass::WIDE,
            call_start <= from <= subject@.len(),
            subject@.len() <= isize::MAX,
            s == subject@,
            utf == linear.spec_facts().utf,
            *built == built_of(linear),
            slot_ok(&*slot, built),
            line_start == shape_spec(linear).line_start,
            shape_holds(linear),
            start_skip_sound(linear),
            forall|q: int|
                call_start <= q < from && tries(s, call_start as int, false, utf, q) && seam_at(linear, s, q)
                    ==> ra_end(linear, s, q) is None,
        decreases subject@.len() + 1 - from,
    {
        if !find(built, meta, slot, subject, from, call_start, linear, line_start, prefilter, opts, match_only, table, begin, m_end, op_slots, paid) {
            return false;
        }
        if linear.facts.utf && *begin == *m_end && *begin > call_start && is_continuation_at(subject, *begin) {
            from = *begin + 1;
            continue;
        }
        return true;
    }
}

/// `built.onepass`: the one-pass table [`onepass::build`] made, once it is
/// built. The pattern's first capture searches to ask before the
/// [`ENTRY_WINDOW`]th run without it (on the meta engine, as a pattern
/// without a table does), and that one builds it: the build costs more
/// than the searches it saves at first, so a pattern matched a few times
/// never pays for it. The table route builds it on its first call instead
/// ([`table_route`]), where it answers in place of the meta engine's build.
#[inline(always)]
fn onepass_of<'a>(linear: &'a Linear, built: &'a Built) -> (r: Option<&'a onepass::OnePass>)
    requires
        *built == built_of(linear),
    ensures
        r matches Some(op) ==> op.wf() && op.answers() && table_of(*built) == Some(*op),
{
    let t = match built_table(linear, built, false) {
        Some(t) => Some(t),
        None => built_table(linear, built, true),
    };
    match t {
        Some(Some(op)) => Some(op),
        _ => None,
    }
}

/// `built.onepass` once it is built. Before that, without `build`: to the
/// pattern's capture searches to ask (`onepass_asks`) before the
/// [`ENTRY_WINDOW`]th, `Some(None)`, as for a pattern without a table, and
/// to a later one `None`, so it builds it. With `build`, the table built
/// now ([`onepass::build`], from the VM program's NFA where it was read).
///
/// Trusted (S-s4-21): `Built` is opaque; `OnceLock` builds the table once,
/// and an atomic counts the asks.
#[verifier::external_body]
#[inline(always)]
fn built_table<'a>(linear: &'a Linear, built: &'a Built, build: bool) -> (r: Option<Option<&'a onepass::OnePass>>)
    requires
        *built == built_of(linear),
    ensures
        r matches Some(Some(op)) ==> op.wf() && op.answers() && table_of(*built) == Some(*op),
{
    if build {
        return Some(crate::lazy::get_or_init(&built.onepass, || onepass::build(&linear.hir_again()?, linear.facts.newline, &linear.read_vm())).as_ref());
    }
    match built.onepass.get() {
        Some(t) => Some(t.as_ref()),
        None if built.onepass_asks.fetch_add(1, Ordering::Relaxed) + 1 < ENTRY_WINDOW => Some(None),
        None => None,
    }
}

/// `built.onepass` if a capture search or `pcre2_jit_compile` has built
/// it, without asking for it: a caller that falls back to [`exec`] leaves
/// the asking to the search there ([`built_table`]).
///
/// Trusted (S-jit-7, as S-op1-2 for [`built_table`]): `Built` is opaque.
#[verifier::external_body]
#[inline(always)]
fn onepass_built(built: &Built) -> (r: Option<&onepass::OnePass>)
    ensures
        r matches Some(op) ==> op.wf() && op.answers() && table_of(*built) == Some(*op),
{
    built.onepass.get().and_then(Option::as_ref)
}

/// The one-pass table [`onepass::build`] made for `built`'s pattern, if any.
uninterp spec fn table_of(built: Built) -> Option<onepass::OnePass>;

/// A search from `from` in a subject of `len` units that can find no
/// match: what is left is shorter than every match ([`Shape::min_len`]), or
/// the subject is longer than a match that spans all of it
/// ([`Shape::whole_max`]).
#[inline(always)]
fn impossible(shape: &Shape, len: usize, from: usize) -> (r: bool)
    requires
        from <= len,
    ensures
        r == (len - from < shape.min_len || (shape.whole_max matches Some(m) && len > m)),
{
    len - from < shape.min_len || match shape.whole_max {
        Some(m) => len > m,
        None => false,
    }
}

/// Group `g`'s span in the one-pass table's `slots` for its match
/// `begin..end`: the match for group 0, the two slots of group `g` after
/// it, or unset.
spec fn op_group<const N: usize>(slots: [usize; N], begin: int, end: int, g: int) -> Option<(int, int)> {
    if g == 0 {
        Some((begin, end))
    } else if g < 0 || g > N / 2 {
        None
    } else if slots[2 * (g - 1)] == UNSET || slots[2 * (g - 1) + 1] == UNSET {
        None
    } else {
        Some((slots[2 * (g - 1)] as int, slots[2 * (g - 1) + 1] as int))
    }
}

/// Group `g`'s span in the last search, whose match is `begin..end`: the
/// one-pass table's slots when it found the match (`op`), the slot's last
/// capture search otherwise.
spec fn last_group<const N: usize>(
    slot: &Slot,
    op: Option<[usize; N]>,
    begin: int,
    end: int,
    g: int,
) -> Option<(int, int)> {
    match op {
        Some(s) => op_group(s, begin, end, g),
        None => slot_group(slot, g),
    }
}

/// What the one-pass table answers at `at` with `N` slots, all [`UNSET`]
/// on entry: [`onepass::OnePass::search`]'s answer, its end and slots.
spec fn table_answer<const N: usize>(op: &onepass::OnePass, subject: Seq<u8>, at: int) -> (Option<usize>, Seq<usize>) {
    op.steps(subject, op.start.state as int, at, onepass::unset_slots(N as nat), None, onepass::unset_slots(N as nat))
}

/// The table's answer is the automaton's (S-op1-3): the NFA's
/// leftmost-first walk, which a table that `answers()` gives
/// ([`onepass::OnePass::search`]), is regex-automata's anchored
/// leftmost-first search over the NFA the meta engine builds from the
/// same `Hir` (S-op1-1, S-le1-1).
axiom fn axiom_table_automaton<const N: usize>(
    op: &onepass::OnePass,
    linear: &Linear,
    subject: Seq<u8>,
    at: int,
    slots: [usize; N],
)
    requires
        op.wf(),
        op.answers(),
        op.slots <= N <= onepass::WIDE,
        0 <= at <= subject.len(),
        table_of(built_of(linear)) == Some(*op),
        slots@ == table_answer::<N>(op, subject, at).1,
    ensures
        table_answer::<N>(op, subject, at).0 matches Some(e) ==> ra_end(linear, subject, at) == Some(e as int)
            && forall|g: int| op_group(slots, at, e as int, g) == ra_group(linear, subject, at, g),
        table_answer::<N>(op, subject, at).0 is None ==> ra_end(linear, subject, at) is None,
;

/// The one-pass table's anchored search at `at`: the table's answer
/// ([`table_answer`]), from its native code once that is made, from
/// [`search_table`] otherwise; with S-op1-3, the automaton's.
///
/// The code is `built`'s table's (after `pcre2_jit_compile`, made from
/// `op`, which is `built`'s, by the run of the table it is due on,
/// [`table_code_due`]: `native::native_of`; [`Linear::ask_entry`] runs
/// it on an empty subject for that).
#[inline(always)]
fn run_table<const N: usize>(op: &onepass::OnePass, built: &Built, subject: &[u8], at: usize, slots: &mut [usize; N], linear: &Linear) -> (r:
    Option<usize>)
    requires
        op.slots <= N <= onepass::WIDE,
        op.wf(),
        op.answers(),
        at <= subject@.len(),
        forall|k: int| 0 <= k < N ==> #[trigger] old(slots)[k] == UNSET,
        table_of(built_of(linear)) == Some(*op),
    ensures
        r matches Some(e) ==> at <= e <= subject@.len() && ra_end(linear, subject@, at as int) == Some(e as int)
            && forall|g: int| op_group(*final(slots), at as int, e as int, g) == ra_group(linear, subject@, at as int, g),
        r is None ==> ra_end(linear, subject@, at as int) is None,
{
    proof {
        assert(old(slots)@ =~= onepass::unset_slots(N as nat));
    }
    let r = match run_native(op, built, subject, at, slots, linear) {
        Some(r) => r,
        None => search_table(op, subject, at, slots),
    };
    proof {
        axiom_table_automaton::<N>(op, linear, subject@, at as int, *slots);
    }
    r
}

/// The table's native code's answer, once `pcre2_jit_compile` asked for
/// it and it is made (`None`, with `slots` untouched, before that).
///
/// Trusted (S-op1-3): the code is `mapper.map` of `lower(op)`, an
/// `Encoded` whose invariant proves it answers as the program (JS3,
/// JIT1 statement 10), which answers as `op.steps` (JS4); the `Native`
/// trait object it is called through has no contract.
///
/// The code's call is picked by `N`: `Native::search` at
/// [`native::SLOTS`], `Native::search_wide` at [`native::WIDE`]. A wide
/// program's code answers `None` to `Native::search`, which would read
/// here as no match, but the narrow call never reaches it: `N` is
/// [`native::SLOTS`] only for `op.slots <= SLOTS` (the requires), the code
/// is `lower(op)`'s, whose slots are `op.slots` (`native::lowers`), and
/// the mapper gives a program of width [`native::SLOTS`] 16-slot code.
///
/// It calls `native::native_of` (verified) once a mapper was given and
/// the code is due: it maps the table's code (`mapper.map` of
/// `native::onepass_code(op)`) and, for a pattern that may have it, the
/// find code (`mapper.map_find`), and opens the one-pass entry
/// (`Linear::set_entry`).
/// What this contract takes from it is that `built.code.native` is written
/// only there, with `mapper.map` of `lower(op)`'s `Encoded` for this
/// pattern's own table `op`, or with none: `OnceLock` states nothing of
/// what it holds, so no contract carries that.
#[verifier::external_body]
#[inline(always)]
fn run_native<const N: usize>(op: &onepass::OnePass, built: &Built, subject: &[u8], at: usize, slots: &mut [usize; N], linear: &Linear) -> (r:
    Option<Option<usize>>)
    requires
        op.slots <= N <= onepass::WIDE,
        op.wf(),
        at <= subject@.len(),
        forall|k: int| 0 <= k < N ==> #[trigger] old(slots)[k] == UNSET,
        table_of(built_of(linear)) == Some(*op),
    ensures
        r matches Some(e) ==> (e, final(slots)@) == table_answer::<N>(op, subject@, at as int),
        r matches Some(Some(e)) ==> at <= e <= subject@.len(),
        r is None ==> *final(slots) == *old(slots),
{
    // A pattern never JIT-compiled reads only its empty mapper cell and
    // runs the table: `native_of` (out of line) is called only once a
    // mapper was given and before the table's code is made, and makes
    // the code only when it is due ([`table_code_due`]).
    let native = match built.code.jit.get() {
        None => None,
        Some(_) => match built.code.native.get() {
            Some(n) => n.as_deref(),
            None if table_code_due(linear) => native::native_of(linear, built, op),
            None => None,
        },
    };
    match native {
        // The code's slot arrays are the table's width's (`N` is a
        // constant, so the choice costs nothing).
        Some(n) => {
            if let Ok(o) = <&mut [usize; native::SLOTS]>::try_from(&mut slots[..]) {
                Some(n.search(subject, at, o))
            } else if let Ok(o) = <&mut [usize; native::WIDE]>::try_from(&mut slots[..]) {
                Some(n.search_wide(subject, at, o))
            } else {
                None
            }
        },
        None => None,
    }
}

/// `op.search`, through [`onepass::OnePass::search_narrow`] for a table of
/// [`onepass::SLOTS`] slots (`N` is a constant, so the choice costs
/// nothing): the narrow search's code is then compiled in this crate, not
/// with the generic caller in `cg-pcre2-capi`.
///
/// Trusted (S-op1-3): the choice of call only. Both callees are verified
/// and ensure this contract, `search_narrow` at `N` = [`onepass::SLOTS`].
#[verifier::external_body]
#[inline(always)]
fn search_table<const N: usize>(op: &onepass::OnePass, subject: &[u8], at: usize, slots: &mut [usize; N]) -> (r: Option<usize>)
    requires
        op.wf(),
        op.slots <= N <= onepass::WIDE,
        at <= subject@.len(),
        forall|k: int| 0 <= k < N ==> #[trigger] old(slots)[k] == UNSET,
    ensures
        r matches Some(e) ==> at <= e <= subject@.len(),
        (r, final(slots)@) == table_answer::<N>(op, subject@, at as int),
{
    match <&mut [usize; onepass::SLOTS]>::try_from(&mut slots[..]) {
        Ok(o) => op.search_narrow(subject, at, o),
        Err(_) => op.search(subject, at, slots),
    }
}

/// Whether a search running `built`'s one-pass table makes its native
/// code now ([`run_table`]): once the call that decides the one-pass entry
/// has come (the [`ENTRY_WINDOW`]th ask, `Linear::ask_entry`, whose build
/// runs the table for it), or on the table's [`ENTRY_WINDOW`]th run
/// otherwise (`pcre2_substitute`'s matches do not ask). The code costs
/// far more than the calls it speeds up save at first, so a pattern
/// matched a few times (PHP's compile churn) makes none, as it builds no
/// entry. Which path answers is not observable (JS3, JS4). Out of line:
/// [`run_table`] calls it only before the code is made.
#[cold]
#[inline(never)]
fn table_code_due(linear: &Linear) -> bool {
    proof {
        use_type_invariant(linear);
    }
    linear.asks.counts.load() & ASK_COUNT >= ENTRY_WINDOW || linear.asks.run() as u32 + 1 >= ENTRY_WINDOW
}

/// An anchored capture search at `at` with the one-pass table: the match
/// in `start` and `end`, as [`search`] writes it, and its groups in
/// `groups` (`None` when there is no match).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn search_onepass<const N: usize>(
    op: &onepass::OnePass,
    built: &Built,
    subject: &[u8],
    at: usize,
    start: &mut usize,
    end: &mut usize,
    groups: &mut Option<[usize; N]>,
    linear: &Linear,
) -> (r: bool)
    requires
        op.slots <= N <= onepass::WIDE,
        op.wf(),
        op.answers(),
        at <= subject@.len(),
        table_of(built_of(linear)) == Some(*op),
    ensures
        r ==> at == *final(start) <= *final(end) <= subject@.len(),
        r ==> ra_end(linear, subject@, at as int) == Some(*final(end) as int),
        r ==> *final(groups) is Some && forall|g: int|
            op_group(final(groups)->Some_0, at as int, *final(end) as int, g) == ra_group(linear, subject@, at as int, g),
        !r ==> ra_end(linear, subject@, at as int) is None,
{
    let mut slots = [UNSET; N];
    match run_table(op, built, subject, at, &mut slots, linear) {
        Some(e) => {
            *groups = Some(slots);
            *start = at;
            *end = e;
            true
        },
        None => {
            *groups = None;
            false
        },
    }
}

/// Group `g`'s span in the last search, whose match is `begin..end`
/// ([`last_group`]): from the one-pass table's slots when it found the
/// match (`op`), from the slot's captures otherwise.
#[inline(always)]
fn group_of<const N: usize>(slot: &Slot, op: &Option<[usize; N]>, g: usize, begin: usize, end: usize) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some(span) ==> last_group(slot, *op, begin as int, end as int, g as int) == Some((span.0 as int, span.1 as int)),
        r is None ==> last_group(slot, *op, begin as int, end as int, g as int) is None,
{
    match op {
        Some(s) => group_op(s, g, begin, end),
        None => group(slot, g),
    }
}

/// The search cache's memory (`slot.cache.memory_usage()`), noted in the
/// slot for the thread's cache ([`local::give_back`]). Noting it changes
/// nothing a search left in the slot: its groups, its owner and its memory
/// are as they were.
///
/// Trusted (S-s4-21): regex-automata's cache.
#[verifier::external_body]
#[inline(always)]
fn cache_memory(slot: &mut Slot) -> (r: usize)
    ensures
        r == spec_cache_memory(&*old(slot)),
        spec_cache_memory(&*final(slot)) == spec_cache_memory(&*old(slot)),
        forall|e: int| #[trigger] spec_part(&*final(slot), e) == spec_part(&*old(slot), e),
        spec_owner(&*final(slot)) == spec_owner(&*old(slot)),
        forall|g: int| #[trigger] slot_group(&*final(slot), g) == slot_group(&*old(slot), g),
{
    let n = slot.cache.memory_usage();
    slot.measured = Some(n);
    n
}

/// [`Budget::check_heap`] of `slot`'s memory, measured only when `built`'s
/// bound (`bound`, from [`shape_of`]) could pass the limit: otherwise the
/// check passes, as the memory is within the bound (each cache within its
/// engine's term, [`take_slot`] and [`search`], BD1's per-engine
/// premises, summed by [`lemma_engines_within_bound`]), and measuring
/// would read every engine's cache (#251).
// `built` is read only by the proof, which a plain build erases.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[inline(always)]
fn check_cache_heap(budget: &Budget, built: &Built, bound: usize, slot: &mut Slot) -> (r: Result<(), i32>)
    requires
        bound == spec_bound(built),
        engines_within(&*old(slot), built),
    ensures
        spec_cache_memory(&*final(slot)) == spec_cache_memory(&*old(slot)),
        forall|e: int| #[trigger] spec_part(&*final(slot), e) == spec_part(&*old(slot), e),
        spec_owner(&*final(slot)) == spec_owner(&*old(slot)),
        forall|g: int| #[trigger] slot_group(&*final(slot), g) == slot_group(&*old(slot), g),
        r == (if spec_cache_memory(&*old(slot)) <= budget.spec_heap_limit_bytes() {
            Ok::<(), i32>(())
        } else {
            Err(codes::ERROR_HEAPLIMIT)
        }),
{
    proof {
        lemma_engines_within_bound(&*old(slot), built);
    }
    if bound <= budget.heap_limit_bytes() {
        Ok(())
    } else {
        budget.check_heap(cache_memory(slot))
    }
}

/// Group `g`'s span in the last capture search (`caps.get_group(g)`).
///
/// Trusted (S-s4-21): regex-automata's `Captures`.
#[verifier::external_body]
#[inline(always)]
fn group(slot: &Slot, g: usize) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some(span) ==> slot_group(slot, g as int) == Some((span.0 as int, span.1 as int)),
        r is None ==> slot_group(slot, g as int) is None,
{
    slot.captures.get_group(g).map(|s| (s.start, s.end))
}

/// Writes `pair` to the ovector at `at` if both fit. (Index writes: vstd
/// specifies neither `get_mut` over a range nor `copy_from_slice`.)
#[inline(always)]
fn write_pair(ovector: &mut [usize], at: usize, pair: [usize; 2])
    ensures
        final(ovector)@ == if at + 2 <= old(ovector)@.len() {
            old(ovector)@.update(at as int, pair[0]).update(at + 1, pair[1])
        } else {
            old(ovector)@
        },
{
    let len = ovector.len();
    if len >= 2 && at <= len - 2 {
        ovector[at] = pair[0];
        ovector[at + 1] = pair[1];
    }
}

/// Writing one whole pair that is unset or inside the subject, at an even
/// index, keeps [`crate::driver::ov_within`] (OV1).
proof fn lemma_pair_written(old: Seq<usize>, before: Seq<usize>, after: Seq<usize>, at: int, pair: Seq<usize>, len: int)
    requires
        crate::driver::ov_within(old, before, len),
        at >= 0,
        at % 2 == 0 || at + 2 > before.len(),
        pair.len() == 2,
        (pair[0] == UNSET && pair[1] == UNSET) || (pair[0] <= len && pair[1] <= len),
        after == (if at + 2 <= before.len() {
            before.update(at, pair[0]).update(at + 1, pair[1])
        } else {
            before
        }),
    ensures
        crate::driver::ov_within(old, after, len),
{
    if at + 2 <= before.len() {
        assert forall|i: int| 0 <= i < after.len() && #[trigger] after[i] != old[i] implies crate::driver::pair_within(after, i / 2, len) by {
            if i == at || i == at + 1 {
                assert(i / 2 == at / 2);
            } else if i / 2 == at / 2 {
                assert(false);
            } else {
                assert(after[i] == before[i]);
                assert(after[2 * (i / 2)] == before[2 * (i / 2)]);
                assert(after[2 * (i / 2) + 1] == before[2 * (i / 2) + 1]);
            }
        }
    }
}

/// The smaller of `a` and `b`, if `b` is given (`exec`'s `lowest`).
#[inline(always)]
fn lowest(a: u32, b: Option<u32>) -> u32 {
    b.map_or(a, |b: u32| a.min(b))
}

/// The work a whole call may cost whatever the match limit (#371): what
/// the build's default limit lets the VM spend at one start position. A
/// state visited at one position is one unit.
const FREE_WORK: usize = defaults::MATCH_LIMIT as usize;

/// The capture pairs whose copying costs as much as one state visit
/// (#371): measured on the PikeVM, a state visit with 19 pairs costs
/// about twice one with a single pair, and one with 663 pairs 26 times.
const PAIRS_PER_VISIT: usize = 16;

/// Bytes the PikeVM's search state holds per NFA state and capture slot,
/// plus one: two tables (this position's threads and the next's) of
/// 8-byte slots, and two sets of 4-byte state ids.
const STATE_BYTES: usize = 16;

/// The worst case at one position, in state visits, from which a search
/// past [`FREE_WORK`] first checks the subject for the required code unit
/// (#371). Below it the meta engine's own literal scans and lazy DFA find
/// a missing literal about as fast as that scan would, so a call that
/// finds a match would pay for both: a 16 MB scan for `Sherlock` match by
/// match ran at half speed with the check.
const SCAN_FROM: usize = 1024;

/// The work at one position, in state visits, from which copying the
/// capture slots alone sends a call to the VM (#1785). The meta engine's
/// lazy DFA gives up on a large unanchored automaton whose state sets
/// grow with the subject, and its PikeVM fallback then copies every slot
/// on each visit, a match-only search too: 3,900 sequential groups took
/// 48 s there and 2,000 `(a*)` groups 5.4 s (the VM, 4 ms and 2 ms).
/// Only a pattern of more than 15 groups has a copying term
/// ([`PAIRS_PER_VISIT`]). About 840 groups of three states each pass
/// this one, and 1,000 groups of any of `(a)`, `(a?)`, `(a*)`, `(a|b)`
/// or `([ab])`, each of which the VM answered faster from 500 groups;
/// 16 groups would need 131,072 states.
const COPY_FROM: usize = 1 << 17;

/// The NFA states, summed over the states the unanchored lazy DFA makes
/// of a literal, from which a call goes to the VM (#1871,
/// [`overlap_past`]). After `j` units of a literal the lazy DFA's state
/// holds a state for each prefix that ends there (the borders of the
/// first `j` units), so a literal that overlaps itself, as `a` repeated
/// or `ab` repeated, makes states that grow with the subject. Past about
/// 1.3 to 1.8 million of them its 2 MiB cache clears on each search and
/// then gives up, and the PikeVM fallback walks every live state at each
/// position: `a` x4,000 took 47 ms (the VM, 0.9 us). `a` x1,448, `ab`
/// x1,024 and `abcdefghij` x458 pass it; a literal with no overlap of
/// any length, as 4,000 random hex digits, makes one state per unit.
/// Counted repeats, classes and caseless literals grow the same way
/// (#1880): `a{1,10000}<` on 8,000 `a`s took 354 ms, `a{4000}` and
/// `[ab]{4000}` 47 ms, `(?:ab){2000}` 24 ms and `(?i)` with 4,000 `a`s
/// 55 ms (the VM, 4 us to 37 us), so the bound counts their units'
/// overlaps too ([`push_seq`]), and so do a group, an alternation, a
/// leading optional piece and a UTF class past ASCII (#1891:
/// `(a{4000})` 86 ms, `(?:a{4000}|b)` 82 ms, `x?a{4000}` 68 ms,
/// `.{4000}` under UTF 201 ms).
const OVERLAP_FROM: usize = 1 << 20;

/// What a call may cost the linear engine (#371, design 4.4 "Limits").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cost {
    /// The whole search's worst case is within [`FREE_WORK`], or its
    /// worst case at one position is within the match limit, which counts
    /// per start position, and below [`SCAN_FROM`].
    Run,
    /// Its worst case at one position is within the match limit, from
    /// [`SCAN_FROM`]: the search runs if the subject has the required
    /// code unit, as the VM's start-of-match check would let it.
    Scan,
    /// The worst case at one position is past the match limit, or its
    /// copying of every capture slot is past [`COPY_FROM`], or the
    /// pattern's units overlap themselves past [`OVERLAP_FROM`]: the
    /// VM, whose own counts the limit bounds, runs the call.
    Vm,
    /// The PikeVM's search state would pass the heap limit: the VM runs
    /// the call, or, for a limit of 0, it trips.
    Heap,
}

/// The cost of a search of `positions` subject positions on an automaton
/// of `states` NFA states with `slots` capture slots, whose search tracks
/// `pairs` capture pairs, under `budget`. The PikeVM, which the meta
/// engine falls back to, visits at most every state at each position and
/// copies the tracked slots on each visit; its search state holds every
/// slot for every state. The lazy DFA's and the backtracker's worst cases
/// are within the same bound. Past [`COPY_FROM`], or for a pattern
/// whose units overlap themselves past [`OVERLAP_FROM`] (`overlap`), the work at a
/// position counts as unbounded ([`per_position_in`]), so a call on a
/// subject goes to the VM.
spec fn cost_spec(states: usize, pairs: usize, slots: usize, overlap: bool, positions: usize, budget: Budget) -> Cost {
    let per_position = per_position_in(states, pairs, slots, overlap);
    if heap_need(states, slots) > budget.spec_heap_limit_bytes() {
        Cost::Heap
    } else if per_position.saturating_mul(positions) <= FREE_WORK {
        Cost::Run
    } else if per_position > budget.spec_match_limit() as usize {
        Cost::Vm
    } else if per_position < SCAN_FROM {
        Cost::Run
    } else if per_position == usize::MAX {
        // No bound: on a 32-bit target `usize::MAX` ties a match limit of
        // `u32::MAX` (#1785).
        Cost::Vm
    } else {
        Cost::Scan
    }
}

/// The PikeVM's search state on `states` NFA states with `slots` capture
/// slots, in bytes.
spec fn heap_need(states: usize, slots: usize) -> usize {
    states.saturating_mul(slots.saturating_add(1)).saturating_mul(STATE_BYTES)
}

/// The worst case at one position, in state visits, of a search on
/// `states` NFA states that tracks `pairs` capture pairs.
spec fn per_position_spec(states: usize, pairs: usize) -> usize {
    states.saturating_mul((1 + pairs / PAIRS_PER_VISIT) as usize)
}

/// Whether copying every one of `slots` capture slots on `states` NFA
/// states passes [`COPY_FROM`] at one position (#1785): the meta engine's
/// PikeVM fallback copies them all, for a match-only search too.
spec fn copy_past(states: usize, slots: usize) -> bool {
    per_position_spec(states, slots / 2) > states.saturating_add(COPY_FROM)
}

/// [`per_position_spec`], or no bound (`usize::MAX`) when the slots'
/// copying is past [`COPY_FROM`] ([`copy_past`]) or the pattern's units
/// overlap themselves past [`OVERLAP_FROM`] (`overlap`, #1871, #1880).
spec fn per_position_in(states: usize, pairs: usize, slots: usize, overlap: bool) -> usize {
    if copy_past(states, slots) || overlap {
        usize::MAX
    } else {
        per_position_spec(states, pairs)
    }
}

/// [`Work`] at `per_position` state visits per position: the most
/// positions whose work is within [`FREE_WORK`] (all of them for no
/// work).
spec fn work_at(per_position: usize) -> Work {
    Work {
        per_position,
        free: if per_position == 0 {
            usize::MAX
        } else {
            (FREE_WORK / per_position) as usize
        },
    }
}

/// [`Work`] for `states` NFA states with `slots` capture slots and
/// `pairs` tracked pairs, of a pattern whose units overlap themselves
/// when `overlap` ([`per_position_in`]).
spec fn work_spec(states: usize, pairs: usize, slots: usize, overlap: bool) -> Work {
    work_at(per_position_in(states, pairs, slots, overlap))
}

/// [`work_spec`], when the automaton is built ([`shape_of_build`]).
// Spelled as `work_spec` states the division, so the ensures is the
// spec's own expression.
#[allow(clippy::manual_checked_ops)]
fn work_of(states: usize, pairs: usize, slots: usize, overlap: bool) -> (r: Work)
    ensures
        r == work_spec(states, pairs, slots, overlap),
{
    let every = states.saturating_mul(1 + slots / 2 / PAIRS_PER_VISIT);
    let per_position = if every > states.saturating_add(COPY_FROM) || overlap {
        usize::MAX
    } else {
        states.saturating_mul(1 + pairs / PAIRS_PER_VISIT)
    };
    Work {
        per_position,
        free: if per_position == 0 {
            usize::MAX
        } else {
            FREE_WORK / per_position
        },
    }
}

/// [`heap_need`], when the automaton is built ([`shape_of_build`]).
fn heap_of(states: usize, slots: usize) -> (r: usize)
    ensures
        r == heap_need(states, slots),
{
    states.saturating_mul(slots.saturating_add(1)).saturating_mul(STATE_BYTES)
}

/// `positions` positions at `w`'s rate are within [`FREE_WORK`] exactly
/// when they are within `w.free`.
proof fn lemma_free(w: Work, per_position: usize, positions: usize)
    requires
        w == work_at(per_position),
    ensures
        (w.per_position.saturating_mul(positions) <= FREE_WORK) == (positions <= w.free),
{
    assert(w.per_position == per_position);
    let p = w.per_position as int;
    let n = positions as int;
    if p > 0 {
        let q = FREE_WORK as int / p;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(FREE_WORK as int, p);
        vstd::arithmetic::div_mod::lemma_mod_bound(FREE_WORK as int, p);
        if n <= q {
            assert(p * n <= p * q) by (nonlinear_arith)
                requires
                    n <= q,
                    p > 0,
            ;
        } else {
            assert(p * n >= p * (q + 1)) by (nonlinear_arith)
                requires
                    n >= q + 1,
                    p > 0,
            ;
            assert(p * (q + 1) == p * q + p) by (nonlinear_arith);
        }
    }
}

/// The cost of a search of `positions` subject positions on the
/// automaton of `shape` that tracks one capture pair when `match_only`
/// and every pair otherwise, under `budget` ([`cost_spec`]). The parts
/// that depend on the automaton alone were computed when it was built
/// ([`Shape::inv`]), so a call compares its limits and its subject's
/// length with them.
#[inline(always)]
fn cost_in(shape: &Shape, match_only: bool, positions: usize, budget: &Budget) -> (r: Cost)
    ensures
        r == cost_spec(
            shape.states,
            if match_only {
                1
            } else {
                shape.capture_slots / 2
            },
            shape.capture_slots,
            shape.overlap,
            positions,
            *budget,
        ),
{
    proof {
        use_type_invariant(shape);
    }
    if budget.check_heap(shape.heap_bytes).is_err() {
        return Cost::Heap;
    }
    let w = if match_only {
        &shape.one
    } else {
        &shape.all
    };
    proof {
        lemma_free(*w, w.per_position, positions);
    }
    if positions <= w.free {
        Cost::Run
    } else if w.per_position > budget.match_limit() as usize {
        Cost::Vm
    } else if w.per_position < SCAN_FROM {
        Cost::Run
    } else if w.per_position == usize::MAX {
        // Past COPY_FROM or OVERLAP_FROM on a 32-bit target, at a match
        // limit of `u32::MAX` (#1785, #1871).
        Cost::Vm
    } else {
        Cost::Scan
    }
}

/// `b` is a continuation unit (`utf::is_continuation`, as a closure).
fn is_continuation_at(subject: &[u8], i: usize) -> (r: bool)
    ensures
        r ==> i < subject@.len(),
        r == cont(subject@, i as int),
{
    // (`subject.get(i).copied().is_some_and(utf::is_continuation)`.)
    match subject.get(i) {
        Some(&b) => utf::is_continuation(b),
        None => false,
    }
}

/// The search loop of [`exec`]: the leftmost match from `start`, in
/// `begin..m_end` with its groups in the slot or `op_slots`, or `Some(false)`
/// for none, or `None` when the VM answers (a match only an invalid subject
/// gives). The start-position tries ([`leftmost_tries`]) and the one-pass
/// table ([`leftmost_onepass`]) are out of line, so the search loop with the
/// automaton, which most calls take, stays as small as it was without
/// them; each leaves the leftmost match the search loop would report, each
/// position before it failing where S-le1-1 holds there ([`seam_at`]).
/// `free`: the search's worst case is free (`Cost::Run`).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn leftmost<U: CodeUnit, const N: usize>(
    linear: &Linear,
    pattern: &PatternFacts,
    built: &Built,
    meta: &Meta,
    slot: &mut Slot,
    subject: &[u8],
    start: usize,
    anchored: bool,
    match_only: bool,
    shape: &Shape,
    free: bool,
    prefilter: &LinearPrefilter<'_, U>,
    opts: u32,
    begin_out: &mut usize,
    m_end_out: &mut usize,
    op_out: &mut Option<[usize; N]>,
    paid_out: &mut bool,
) -> (r: Option<bool>)
    requires
        *meta == spec_meta(*built),
        N <= onepass::WIDE,
        slot_ok(&*old(slot), built),
        start <= subject@.len(),
        subject@.len() <= isize::MAX,
        *built == built_of(linear),
        *shape == shape_spec(linear),
        shape_holds(linear),
        shape.unit_starts == ra_unit_starts(linear),
        opts & ANCHORED != 0 ==> anchored,
        linear.spec_facts().anchored ==> anchored,
    ensures
        slot_ok(&*final(slot), built),
        r == Some(true) ==> {
            let (begin, m_end, op) = (*final(begin_out), *final(m_end_out), *final(op_out));
            let s = subject@;
            let f = linear.spec_facts();
            &&& start <= begin <= m_end <= s.len()
            &&& ra_end(linear, s, begin as int) == Some(m_end as int)
            &&& begin > start ==> !anchored
            &&& begin > start && f.utf && cont(s, begin as int) ==> begin != m_end && !ra_unit_starts(linear)
            &&& !match_only ==> last_group(final(slot), op, begin as int, m_end as int, 0) is Some
            &&& !match_only ==> forall|g: int|
                last_group(final(slot), op, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g)
            &&& forall|q: int|
                start <= q < begin && tries(s, start as int, anchored, f.utf, q) && seam_at(linear, s, q) ==> ra_end(
                    linear,
                    s,
                    q,
                ) is None
        },
        r == Some(false) ==> forall|q: int|
            start <= q <= subject@.len() && tries(subject@, start as int, anchored, linear.spec_facts().utf, q)
                && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
{
    let f = &linear.facts;
    // The start positions the VM picks, which [`find`] tries first where
    // the pattern allows it (`Linear::tries`, and no unit dots), on an
    // unanchored call whose worst case is free (each try's work per
    // position is the search's) over a rest of the subject long enough
    // (`TRIES_MIN_REST`). Not under MATCH_INVALID_UTF when the VM tries
    // only line starts and the automaton's matches need not start at one
    // (a leading `.*` stops at an invalid sequence): the tries would skip a
    // match the loop below hands to the VM, and which of the two ran would
    // follow the slot's backoff, that is earlier calls (#954). This is
    // [`start_skip_sound`], which S-op1-4's start-of-line skip requires.
    if (linear.tries || linear.tries_profiled()) && !anchored && !shape.unit_starts && free && subject.len() - start >= TRIES_MIN_REST
        && !(f.invalid_utf && linear.starts.startline && !shape.line_start) && tries_allowed(slot) {
        // A capture search asks for the one-pass table once per call.
        let table = if match_only { None } else { onepass_of(linear, built) };
        return leftmost_tries(linear, pattern, built, meta, slot, subject, start, anchored, match_only, table, shape, prefilter, opts, begin_out, m_end_out, op_out, paid_out);
    }
    // An anchored capture search runs the one-pass table when the pattern
    // has one (`onepass`, OP1).
    if !match_only && (anchored || shape.start_anchored) {
        if let Some(o) = onepass_of(linear, built) {
            if o.slots > N {
                return None;
            }
            return leftmost_onepass(o, linear, built, subject, start, anchored, match_only, shape, opts, begin_out, m_end_out, op_out);
        }
    }
    *op_out = None;
    let ghost s = subject@;
    let mut input = make_input(subject, start, anchored);
    let mut found = false;
    loop
        invariant_except_break
            !found,
        invariant
            *meta == spec_meta(*built),
            input_start(&input) <= subject@.len() + 1,
            s == subject@,
            subject@.len() <= isize::MAX,
            start <= input_start(&input),
            input_anchored(&input) == anchored,
            anchored ==> input_start(&input) == start,
            *f == linear.spec_facts(),
            *built == built_of(linear),
            slot_ok(&*slot, built),
            shape.unit_starts == ra_unit_starts(linear),
            *op_out is None,
            forall|q: int|
                start <= q < input_start(&input) && q <= s.len() && tries(s, start as int, anchored, f.utf, q)
                    ==> ra_end(linear, s, q) is None,
        ensures
            found ==> {
                &&& start <= *begin_out <= *m_end_out <= s.len()
                &&& ra_end(linear, s, *begin_out as int) == Some(*m_end_out as int)
                &&& *begin_out > start ==> !anchored
                &&& *begin_out > start && f.utf && cont(s, *begin_out as int) ==> *begin_out != *m_end_out
                    && !ra_unit_starts(linear)
                &&& forall|q: int|
                    start <= q < *begin_out && tries(s, start as int, anchored, f.utf, q) ==> ra_end(linear, s, q) is None
                &&& !match_only ==> slot_group(&*slot, 0) is Some
                &&& !match_only ==> forall|g: int| slot_group(&*slot, g) == ra_group(linear, s, *begin_out as int, g)
            },
            !found ==> forall|q: int|
                start <= q <= s.len() && tries(s, start as int, anchored, f.utf, q) ==> ra_end(linear, s, q) is None,
        decreases subject@.len() + 1 - input_start(&input),
    {
        if !search(built, meta, slot, &input, subject, match_only, begin_out, m_end_out, Ghost(linear)) {
            proof {
                assert forall|q: int|
                    start <= q <= s.len() && tries(s, start as int, anchored, f.utf, q) implies ra_end(linear, s, q) is None by {
                    if q >= input_start(&input) && anchored {
                        assert(q == start);
                    }
                }
            }
            break;
        }
        let begin = *begin_out;
        if f.utf && begin == *m_end_out && begin > start && is_continuation_at(subject, begin) {
            set_input_start(&mut input, begin.saturating_add(1));
            continue;
        }
        if begin > start && (shape.unit_starts && is_continuation_at(subject, begin) || (shape.unit_starts
            || f.invalid_utf) && pattern.startline && subject.get(begin - 1) != Some(&f.newline)) {
            return None;
        }
        found = true;
        break;
    }
    Some(found)
}

/// [`leftmost`] with the start-position tries ([`find_utf`]): an unanchored
/// call whose rest of the subject is long enough. Out of line, so the
/// search loop without them keeps its size.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn leftmost_tries<U: CodeUnit, const N: usize>(
    linear: &Linear,
    pattern: &PatternFacts,
    built: &Built,
    meta: &Meta,
    slot: &mut Slot,
    subject: &[u8],
    start: usize,
    anchored: bool,
    match_only: bool,
    table: Option<&onepass::OnePass>,
    shape: &Shape,
    prefilter: &LinearPrefilter<'_, U>,
    opts: u32,
    begin_out: &mut usize,
    m_end_out: &mut usize,
    op_out: &mut Option<[usize; N]>,
    paid_out: &mut bool,
) -> (r: Option<bool>)
    requires
        *meta == spec_meta(*built),
        N <= onepass::WIDE,
        table matches Some(t) ==> t.wf() && t.answers() && table_of(*built) == Some(*t),
        slot_ok(&*old(slot), built),
        start <= subject@.len(),
        subject@.len() <= isize::MAX,
        *built == built_of(linear),
        *shape == shape_spec(linear),
        shape_holds(linear),
        shape.unit_starts == ra_unit_starts(linear),
        opts & ANCHORED != 0 ==> anchored,
        linear.spec_facts().anchored ==> anchored,
        !anchored,
        !shape.unit_starts,
        start_skip_sound(linear),
    ensures
        slot_ok(&*final(slot), built),
        r == Some(true) ==> {
            let (begin, m_end, op) = (*final(begin_out), *final(m_end_out), *final(op_out));
            let s = subject@;
            let f = linear.spec_facts();
            &&& start <= begin <= m_end <= s.len()
            &&& ra_end(linear, s, begin as int) == Some(m_end as int)
            &&& begin > start ==> !anchored
            &&& begin > start && f.utf && cont(s, begin as int) ==> begin != m_end && !ra_unit_starts(linear)
            &&& !match_only ==> last_group(final(slot), op, begin as int, m_end as int, 0) is Some
            &&& !match_only ==> forall|g: int|
                last_group(final(slot), op, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g)
            &&& forall|q: int|
                start <= q < begin && tries(s, start as int, anchored, f.utf, q) && seam_at(linear, s, q) ==> ra_end(
                    linear,
                    s,
                    q,
                ) is None
        },
        r == Some(false) ==> forall|q: int|
            start <= q <= subject@.len() && tries(subject@, start as int, anchored, linear.spec_facts().utf, q)
                && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
{
    // A table wider than `N` is a wider pattern's ([`exec_wide`]): checked
    // here, out of line, where the table is in hand.
    if let Some(o) = table {
        if o.slots > N {
            return None;
        }
    }
    let f = &linear.facts;
    let found = find_utf(built, meta, slot, subject, start, linear, shape.line_start, prefilter, opts, match_only, table, begin_out, m_end_out, op_out, paid_out);
    if !linear.tries {
        linear.note_try(*paid_out);
    }
    if found && *begin_out > start && f.invalid_utf && pattern.startline && subject.get(*begin_out - 1) != Some(&f.newline) {
        return None;
    }
    Some(found)
}

/// [`leftmost`] with the one-pass table `o` (OP1): an anchored capture
/// search, at the start offset alone (a pattern whose every match starts at
/// the subject's start, `Shape::start_anchored`, has none later). Out of
/// line, so the search loop without it keeps its size.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn leftmost_onepass<const N: usize>(
    o: &onepass::OnePass,
    linear: &Linear,
    built: &Built,
    subject: &[u8],
    start: usize,
    anchored: bool,
    match_only: bool,
    shape: &Shape,
    opts: u32,
    begin_out: &mut usize,
    m_end_out: &mut usize,
    op_out: &mut Option<[usize; N]>,
) -> (r: Option<bool>)
    requires
        o.slots <= N <= onepass::WIDE,
        start <= subject@.len(),
        subject@.len() <= isize::MAX,
        *built == built_of(linear),
        *shape == shape_spec(linear),
        shape_holds(linear),
        shape.unit_starts == ra_unit_starts(linear),
        opts & ANCHORED != 0 ==> anchored,
        linear.spec_facts().anchored ==> anchored,
        o.wf(),
        o.answers(),
        table_of(*built) == Some(*o),
        !match_only,
        anchored || shape.start_anchored,
    ensures
        r == Some(true) ==> {
            let (begin, m_end, op) = (*final(begin_out), *final(m_end_out), *final(op_out));
            let s = subject@;
            let f = linear.spec_facts();
            &&& start <= begin <= m_end <= s.len()
            &&& ra_end(linear, s, begin as int) == Some(m_end as int)
            &&& begin > start ==> !anchored
            &&& begin > start && f.utf && cont(s, begin as int) ==> begin != m_end && !ra_unit_starts(linear)
            &&& op is Some
            &&& forall|g: int| op_group(op->Some_0, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g)
            &&& forall|q: int|
                start <= q < begin && tries(s, start as int, anchored, f.utf, q) && seam_at(linear, s, q) ==> ra_end(
                    linear,
                    s,
                    q,
                ) is None
        },
        r == Some(false) ==> forall|q: int|
            start <= q <= subject@.len() && tries(subject@, start as int, anchored, linear.spec_facts().utf, q)
                && seam_at(linear, subject@, q) ==> ra_end(linear, subject@, q) is None,
{
    let ghost s = subject@;
    let f = &linear.facts;
    let hit = if impossible(shape, subject.len(), start) {
        *op_out = None;
        false
    } else {
        search_onepass(o, built, subject, start, begin_out, m_end_out, op_out, linear)
    };
    proof {
        assert(shape_holds(linear));
        if !hit {
            assert forall|q: int|
                start <= q <= s.len() && tries(s, start as int, anchored, f.utf, q) && seam_at(linear, s, q) implies ra_end(
                linear,
                s,
                q,
            ) is None by {
                if q > start && !anchored {
                    // Every match starts at the subject's start.
                }
            }
        }
    }
    Some(hit)
}

/// [`exec`]'s report of the match `begin..m_end` (ending at `end`, before a
/// synthetic group's start): the inspected text, and the ovector as the VM
/// driver fills it. Its own function, so `exec`'s proof stays within its
/// rlimit.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn report<const N: usize>(
    linear: &Linear,
    shape: &Shape,
    slot: &mut Slot,
    op_slots: &Option<[usize; N]>,
    subject: &[u8],
    begin: usize,
    m_end: usize,
    end: usize,
    match_only: bool,
    groups: usize,
    paid: bool,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        begin <= m_end <= subject@.len(),
        subject@.len() <= isize::MAX,
        groups == linear.spec_facts().captures + 1 || groups == usize::MAX,
        vm_end(linear, subject@, begin as int) == Some(end as int),
        match_only ==> linear.spec_facts().synthetic is None,
        match_only ==> old(ovector)@.len() < 4 || linear.spec_facts().captures == 0,
        !match_only ==> last_group(&*old(slot), *op_slots, begin as int, m_end as int, 0) is Some,
        !match_only ==> forall|g: int|
            last_group(&*old(slot), *op_slots, begin as int, m_end as int, g) == ra_group(linear, subject@, begin as int, g),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Ok(o) ==> o matches Some(o) && o.status is Matched && o.startchar == begin && forall|g: int|
            0 <= g && 2 * g + 1 < final(ovector)@.len() && g <= linear.spec_facts().captures ==> final(ovector)@[2 * g]
                == vm_pair(linear, subject@, begin as int, g).0 && final(ovector)@[2 * g + 1] == vm_pair(
                linear,
                subject@,
                begin as int,
                g,
            ).1,
{
    let f = &linear.facts;
    let ghost s = subject@;
    let (leftchar, rightchar) = inspected(f, shape, subject, begin, m_end);
    // OV1: a match past the subject is refused, never written, as the VM's
    // driver refuses a slot past it. Every group below is clipped to `end`:
    // that is the engine's own rule (a tail `$` or `\Z` that consumed the
    // final newline ends the match before it), and it also keeps each group
    // inside the subject.
    if begin > subject.len() || end > subject.len() || m_end > subject.len() {
        return Err(error(codes::ERROR_INTERNAL));
    }
    // The ovector, as the VM driver fills it: pairs 0..=capture_count that
    // fit, PCRE2_UNSET for unset groups.
    if match_only {
        let ghost before = ovector@;
        write_pair(ovector, 0, [begin, end]);
        proof {
            lemma_pair_written(before, before, ovector@, 0, [begin, end]@, subject@.len() as int);
            assert forall|g: int|
                0 <= g && 2 * g + 1 < ovector@.len() && g <= f.captures implies ovector@[2 * g] == vm_pair(
                    linear,
                    s,
                    begin as int,
                    g,
                ).0 && ovector@[2 * g + 1] == vm_pair(linear, s, begin as int, g).1 by {
                assert(g == 0);
            }
        }
        if paid {
            tries_ended(slot, true);
        }
        return Ok(Some(MatchOutcome {
            status: MatchStatus::Matched,
            captures: f.captures.saturating_add(1),
            mark: None,
            startchar: begin,
            leftchar,
            rightchar,
        }));
    }
    let set = write_groups(slot, op_slots, ovector, groups, begin, end, Ghost(subject@.len() as usize));
    proof {
        assert forall|g: int|
            0 <= g && 2 * g + 1 < ovector@.len() && g <= f.captures implies ovector@[2 * g] == vm_pair(
                linear,
                s,
                begin as int,
                g,
            ).0 && ovector@[2 * g + 1] == vm_pair(linear, s, begin as int, g).1 by {
            assert(g < groups);
            assert(last_group(&*slot, *op_slots, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g));
            assert(vm_end(linear, s, begin as int) == Some(end as int));
            if g == 0 {
                assert(last_group(&*slot, *op_slots, begin as int, end as int, 0) is Some);
            } else {
                assert(last_group(&*slot, *op_slots, begin as int, end as int, g) == last_group(
                    &*slot,
                    *op_slots,
                    begin as int,
                    m_end as int,
                    g,
                ));
            }
            assert(written(slot, op_slots, g, begin, end) == vm_pair(linear, s, begin as int, g));
        }
    }
    if paid {
        tries_ended(slot, true);
    }
    Ok(Some(MatchOutcome {
        status: MatchStatus::Matched,
        captures: u32::try_from(set.saturating_add(1)).map_err(|_| error(codes::ERROR_INTERNAL))?,
        mark: None,
        startchar: begin,
        leftchar,
        rightchar,
    }))
}

/// Runs one match on the linear engine ([`exec_n`]), the one-pass table's
/// slots at the pattern's width ([`Linear::wide`]): [`onepass::SLOTS`] for
/// a pattern of at most 8 groups, so its search clears and copies no more
/// than it did, and [`onepass::WIDE`] past that.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn exec<U: CodeUnit>(
    linear: &Linear,
    pattern: &PatternFacts,
    prefilter: &LinearPrefilter<'_, U>,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    cache: &mut Cache,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Ok(Some(o)) ==> (o.status is Matched && lin_anchored(linear, options) ==> o.startchar == start),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Ok(Some(o))
            ==> agrees(linear, pattern, subject@, start as int, options, o, final(ovector)@)),
        // S-le1-1 restated (UB1, #1155): where a UCP `\b` is read as
        // ASCII's, every attempt `agrees` rests on (`seam_at`) answers, in
        // the state model over the code object's VM program, as over a
        // program with each UCP `\b` as ASCII's.
        prefilter.of_linear(linear) ==> provenance::seam_holds(linear, prefilter.spec_vm()->Some_0),
{
    crate::engine::seam_contract(prefilter, linear);
    exec_n::<U, { onepass::SLOTS }>(linear, pattern, prefilter, subject, start, options, cache, ovector)
}

/// [`exec_n`] at [`onepass::WIDE`], for a pattern whose one-pass table
/// needs it ([`Linear::wide`]), which [`exec`] declines: out of line, and
/// called where the call would go to the VM, so a pattern of at most 8
/// groups runs the code it did.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn exec_wide<U: CodeUnit>(
    linear: &Linear,
    pattern: &PatternFacts,
    prefilter: &LinearPrefilter<'_, U>,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    cache: &mut Cache,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Ok(Some(o)) ==> (o.status is Matched && lin_anchored(linear, options) ==> o.startchar == start),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Ok(Some(o))
            ==> agrees(linear, pattern, subject@, start as int, options, o, final(ovector)@)),
        // S-le1-1 restated, as [`exec`] states it.
        prefilter.of_linear(linear) ==> provenance::seam_holds(linear, prefilter.spec_vm()->Some_0),
{
    crate::engine::seam_contract(prefilter, linear);
    // The one-pass entry first, as the narrow entry ([`exec_native`]) runs
    // before [`exec`] for a smaller pattern, except for a call [`exec_n`]
    // sends to the VM ([`Linear::dollar_to_vm`], #1582), as the narrow
    // entry's kind turns it away.
    let entry = if linear.dollar_to_vm(options.options) {
        Ok(None)
    } else {
        exec_native_n::<{ onepass::WIDE }>(linear, pattern, subject, start, options, ovector, false, false)
    };
    match entry {
        Ok(None) => exec_n::<U, { onepass::WIDE }>(linear, pattern, prefilter, subject, start, options, cache, ovector),
        r => r,
    }
}

/// Whether an unanchored search the dense DFA could take walks with the
/// VM's prefilter ([`exec_n`]): one that can skip, or any one under a `$`
/// and a newline other than LF, which the meta engine hands to the VM.
/// `unchecked` is the search's (`f.utf` and `PCRE2_NO_UTF_CHECK`), or
/// `false` for whether any search could ([`dense_first`]). Asked last,
/// after the checks that need no prefilter, as the prefilter is fetched
/// (and built) here.
#[inline(always)]
fn walks_prefiltered<U: CodeUnit>(prefilter: &LinearPrefilter<'_, U>, f: &Facts, unchecked: bool) -> bool {
    walks_with(prefilter.get(), f, unchecked)
}

/// [`walks_prefiltered`]'s answer for the prefilter `pf`.
spec fn walks_spec(pf: Option<&prefilter::Prefilter>, f: Facts, unchecked: bool) -> bool {
    match pf {
        Some(p) => prefilter::skips_spec(p, unchecked) || f.dollar && f.newline != b'\n',
        None => false,
    }
}

/// [`walks_prefiltered`] once the prefilter `pf` is fetched.
#[inline(always)]
fn walks_with(pf: Option<&prefilter::Prefilter>, f: &Facts, unchecked: bool) -> (r: bool)
    ensures
        r == walks_spec(pf, *f, unchecked),
{
    match pf {
        Some(p) => p.skips(unchecked) || f.dollar && f.newline != b'\n',
        None => false,
    }
}

/// Runs one match on the linear engine, or returns `Ok(None)` without
/// touching the ovector when this call must go to the VM (decided before
/// the search, or after it for a match only an invalid subject gives,
/// #330). The arguments have passed [`Regex::match_at`]'s checks.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn exec_n<U: CodeUnit, const N: usize>(
    linear: &Linear,
    pattern: &PatternFacts,
    prefilter: &LinearPrefilter<'_, U>,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    cache: &mut Cache,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        N <= onepass::WIDE,
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        // An anchored search reports a match only at the start offset.
        r matches Ok(Some(o)) ==> (o.status is Matched && lin_anchored(linear, options) ==> o.startchar == start),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Ok(Some(o))
            ==> agrees(linear, pattern, subject@, start as int, options, o, final(ovector)@)),
{
    let opts = options.options;
    cg_pcre2_syntax::units::units_len(subject);
    let built = match linear.usable_now(options, pattern, cache.block) {
        Ok(Some(b)) => b,
        Ok(None) => return Ok(None),
        Err(()) => {
            cache.busy = true;
            return Ok(None);
        },
    };

    let f = &linear.facts;
    // Under MATCH_INVALID_UTF the subject may be invalid, and is not
    // checked ([`Facts::invalid_utf`]).
    if f.utf && !f.invalid_utf && opts & NO_UTF_CHECK == 0 {
        check_utf(subject, start, pattern.max_lookbehind)?;
    }
    // A start offset on a continuation unit (only an unchecked subject has
    // one) is where the VM lets a unit dot take it, and a unit dot entered
    // at a match start does not (`lower.rs`, `dot_entries`).
    let shape = shape_of(built, Ghost(linear));
    if shape.unit_starts && is_continuation_at(subject, start) {
        return Ok(None);
    }

    let limits = &options.limits;
    // The linear engine has no depth.
    let budget = Budget::new(
        lowest(limits.match_limit, pattern.match_limit),
        0,
        lowest(limits.heap_limit, pattern.heap_limit),
    );
    // One call per position, as upstream counts per start position (design
    // 7); `accepts` sent a limit of 0 to the VM.
    // No fallback: the subject is at most `isize::MAX` units
    // (`units::units_len`), so neither the cast nor the `+ 1` can wrap.
    cache.steps = (subject.len() - start) as u64 + 1;
    let no_match = Ok(Some(MatchOutcome {
        status: MatchStatus::NoMatch,
        captures: 0,
        mark: None,
        startchar: 0,
        leftchar: 0,
        rightchar: 0,
    }));

    // (`usize::try_from(f.captures)`: a `u32` always fits.)
    let groups = (f.captures as usize).saturating_add(1);
    // Only group 0 is wanted: the ovector has one pair, or the pattern no
    // groups. When every group is set in every match the capture count is
    // known, so the match-only search (the lazy DFA, forward and reverse)
    // gives everything and the capture engine is skipped. A synthetic
    // group needs the capture engine for its start.
    let match_only = shape.every_group_set && f.synthetic.is_none() && (ovector.len() < 4 || groups == 1);
    // The search's worst case answers to the limits before it runs (#371):
    // its time to the match limit, per position as upstream counts, and
    // the PikeVM's search state to the heap limit, from the states counted
    // when the automaton was built. What depends on the automaton
    // alone was computed then too ([`cost_in`]).
    // At most `isize::MAX + 1` (`units::units_len`): no saturation needed.
    let positions = subject.len() - start + 1;
    let cost = cost_in(shape, match_only, positions, &budget);
    match cost {
        Cost::Run => {},
        Cost::Vm => return Ok(None),
        // The VM's heap accounting, upstream's frames, decides: what the
        // cache already holds is not this call's (earlier calls on the
        // match data fill it), so it would make the result depend on them
        // (#676). A limit of 0 never gets here: every lowering counts at
        // least 1 KiB, so [`Linear::lower_fits`] sent the call to the VM,
        // which trips it as upstream does (#2070, #2406).
        Cost::Heap => return Ok(None),
        // A large automaton searches only a subject that has the required
        // unit, as the VM's start-of-match check would let it.
        Cost::Scan => {
            if lacks_required(linear, Ghost(pattern), subject, start, Ghost(options)) {
                return no_match;
            }
        },
    }

    // A small pattern's search that needs only group 0 runs its dense DFA,
    // which needs no search state (DN1): a match-only search, or one whose
    // only group is the synthetic one, whose start the DFA knows. It runs an
    // anchored search, or an unanchored one whose start the DFA skips with
    // `memchr` (`Dense::scans_fast`) or the VM's prefilter skips
    // (`Prefilter::skips`); with neither the meta engine is faster than a
    // walk a unit at a time. A prefilter that cannot skip (no prefix, and a
    // required literal at an unbounded distance, as `\w+@\w+\.com`'s
    // `.com`) would leave the walk a unit at a time up to the literal,
    // where the meta engine searches back from it (its reverse suffix and
    // inner strategies). Under a `$` and a newline other than LF the dense
    // DFA keeps such a search, which the meta engine would hand to the VM
    // (below).
    // A search that needs groups does not take it, even on a one-pass
    // pattern whose table could give them at the DFA's match start: the
    // meta engine with the table (OP1) is cheaper: the dense find and then
    // the table took 30% and 25% more instructions on the PHP markdown and
    // template workloads (`capture_workloads`).
    // The wide search (`exec_wide`) never takes it: it runs only for a
    // capture search the narrow one declined, and one call site keeps
    // `exec_dense` inlined into the narrow search.
    if N == onepass::SLOTS && !f.ascii_only {
        let group0 = (match_only || f.captures == 0) && (ovector.len() < 4 || groups == 1);
        let unanchored = !(f.anchored || opts & ANCHORED != 0 || shape.start_anchored);
        // An open dense route builds the whole DFA, which it walks on a
        // short rest; until the window decides, such a pattern builds none.
        // A long rest the route's DFA is not walked on ([`LONG_OFF`])
        // skips the DFA's tests.
        let route = linear.dense_route();
        let rest = subject.len() - start;
        // A search whose cache bound passes the heap limit does not wait:
        // the meta engine would hand it to the VM below, under the
        // caller's limits, where the DFA built without the window answers,
        // so waiting would make the answer depend on the call count (#2497).
        // (Asked last: `dense_waits` counts the searches that wait.)
        if group0 && !(unanchored && (linear.dense_declines(rest) || shape.bound <= budget.heap_limit_bytes()
            && linear.dense_waits())) {
            match dense_now(linear, built, f, unanchored && !route, prefilter, cache.block) {
                Ok(Some(d)) => {
                    if !unanchored || d.always_anchored || d.scans_fast() || route && rest <= DENSE_SHORT_REST
                        || walks_prefiltered(prefilter, f, f.utf && opts & NO_UTF_CHECK != 0) {
                        return exec_dense(linear, built, pattern, prefilter.get(), d, subject, start, options, shape, ovector);
                    }
                    if route {
                        linear.long_off();
                    }
                },
                Ok(None) => {},
                // Another thread is building it (#1258).
                Err(()) => {
                    cache.busy = true;
                    return Ok(None);
                },
            }
        }
    }
    // regex-automata's reverse DFA, which finds an unanchored match's start,
    // takes a `\n` after the match for a line end whatever the line
    // terminator (`determinize::set_lookbehind_from_start`, `Start::LineLF`).
    // Under another newline a multiline `$` can give it a start before the
    // VM's: `x*cb$|cb` on `xxcb\n` under `PCRE2_NEWLINE_CR` starts at 0, where
    // the VM's match starts at 2. Such a search runs on the VM, unless the
    // dense DFA, whose reverse start follows the newline, took it above.
    if linear.dollar_to_vm(opts) {
        return Ok(None);
    }
    // A cache whose bound could pass the heap limit sends the call to the
    // VM before the search, whose heap accounting, upstream's frames,
    // decides: what the cache holds depends on what earlier calls on the
    // match data searched, so a check of it would make the answer depend
    // on them (#676, #954).
    if shape.bound > budget.heap_limit_bytes() {
        return Ok(None);
    }
    let meta = match meta_now(linear, built, cache.block) {
        Ok(Some(m)) => m,
        Ok(None) => return Ok(None),
        Err(()) => {
            cache.busy = true;
            return Ok(None);
        },
    };
    let mut pooled = no_pooled();
    let slot = take_slot(built, meta, cache, linear, &mut pooled);
    let anchored = f.anchored || opts & ANCHORED != 0;
    // In UTF mode the VM tries the start offset and then every position
    // that is not a continuation unit (design 4.3), so an empty match on a
    // continuation unit past the start is one it never finds: the search
    // goes on from the next unit. regex-automata's own rule (`utf8_empty`)
    // instead drops any match that ends on a continuation unit, which a
    // non-empty match does before an invalid sequence in an unchecked
    // subject, and an empty match at a start offset on one (#298). On a
    // valid subject the two rules agree. Each round starts one unit later.
    // A non-empty match there is one only a dot that may take a stray
    // continuation unit first finds (#330), on an invalid subject: the VM,
    // which never tries that position, answers instead. So it does for a
    // match away from a line start when the VM tries only line starts (a
    // leading `.*`): on a valid subject the line start matches first, and
    // on an invalid one the VM skips a line that starts with a
    // continuation unit. Under MATCH_INVALID_UTF a `.*` stops at an
    // invalid sequence, so a match can start after one, away from a line
    // start, where the VM never tries.
    // (`let found = loop { .. break found }`, with guarded arms; the match
    // is `begin..m_end`, which `search` writes.)
    let mut begin: usize = 0;
    let mut m_end: usize = 0;
    let mut paid = false;
    let mut op_slots: Option<[usize; N]> = None;
    let ghost s = subject@;
    let found = match leftmost(
        linear,
        pattern,
        built,
        meta,
        slot,
        subject,
        start,
        anchored,
        match_only,
        shape,
        cost == Cost::Run,
        prefilter,
        opts,
        &mut begin,
        &mut m_end,
        &mut op_slots,
        &mut paid,
    ) {
        Some(found) => found,
        None => return Ok(None),
    };
    // A UCP `\b` was decided as ASCII's ([`Facts::ascii_only`]): as the first
    // item at each position from the start offset to the match's start;
    // elsewhere up to where the search's paths stopped ([`Facts::ascii_reach`]),
    // or to the end without a match.
    let to = if !found {
        subject.len()
    } else if f.ascii_reach.is_some() {
        m_end
    } else {
        begin
    };
    if f.ascii_only {
        let reached = match (&f.ascii_reach, found) {
            (Some(reach), true) => reach_ascii(subject, m_end, reach, reach_limit(start, m_end)),
            _ => true,
        };
        if !read_ascii(subject, start, to) || !reached {
            return Ok(None);
        }
    }
    proof {
        if f.ascii_only && !found {
            if let Some(reach) = f.ascii_reach {
                assert(reach_stop(reach, s, to as int, to as int));
            }
        }
        lemma_seams(linear, s, start as int, to as int);
        assert forall|q: int|
            start <= q <= s.len() && (found ==> q < begin) && tries(s, start as int, anchored, f.utf, q) implies ra_end(
            linear,
            s,
            q,
        ) is None by {
            assert(seam_at(linear, s, q));
        }
    }
    // The bound is within the limit (checked before the search, #954), so
    // this passes without measuring the cache; it stays as the exact check
    // ([`check_cache_heap`]) should that route change (#676).
    proof {
        use_type_invariant(shape);
    }
    if check_cache_heap(&budget, built, shape.bound, slot).is_err() {
        return Ok(None);
    }
    if !found {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, None, false);
            }
        }
        return no_match;
    }
    // A tail `$` or `\Z` consumed the final newline: the match ends before
    // it.
    // (`f.synthetic.and_then(|g| caps.get_group(usize::try_from(g).ok()?))
    // .map_or(m.end(), |s| s.start)`.)
    let end = match f.synthetic {
        Some(g) => synthetic_end(slot, &op_slots, g, begin, m_end),
        None => m_end,
    };
    proof {
        assert(vm_end(linear, s, begin as int) == Some(end as int));
    }
    // The start-position limits of the VM's bumpalong loop (design 4.3):
    // the leftmost match is the first attempt that would succeed.
    if limits.offset_limit != UNSET && begin > limits.offset_limit {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), false);
            }
        }
        return no_match;
    }
    if f.firstline && !anchored && past_first_line(subject, start, f.newline, begin) {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), false);
            }
        }
        return no_match;
    }
    // The CRLF advance skips the LF of a CRLF: the VM decides.
    if crlf_skipped(f, subject, start, begin) {
        return Ok(None);
    }
    proof {
        if agreement_premises(linear, pattern, s, start as int, options) {
            lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), true);
        }
    }

    report(linear, shape, slot, &op_slots, subject, begin, m_end, end, match_only, groups, paid, ovector)
}

/// The text a match `begin..m_end` inspected (`allusedtext`): the match,
/// the newline a tail `$` read, and the character a look at either end
/// read (ABI-013), as `leftchar` and `rightchar`. Under MATCH_INVALID_UTF a
/// look reads no invalid sequence, as the VM's and upstream's stop at a
/// fragment's edge: `\bab` on `x\xffab` inspects from 2, and `a\b` on
/// `a\xff` up to 1, but on `a\xc3\xa9\x80` up to 3 (the `é`, not the stray
/// unit after it).
#[inline(always)]
fn inspected(f: &Facts, shape: &Shape, subject: &[u8], begin: usize, m_end: usize) -> (r: (usize, usize))
    requires
        begin <= m_end <= subject@.len(),
        subject@.len() <= isize::MAX,
{
    let leftchar = if shape.peeks_back && begin > 0 {
        if f.utf {
            let before = utf::back_chars(subject, begin, 1);
            if f.invalid_utf && begin <= subject.len() && !utf::is_valid(vstd::slice::slice_subrange(subject, before, begin)) {
                begin
            } else {
                before
            }
        } else {
            begin - 1
        }
    } else {
        begin
    };
    let mut rightchar = m_end;
    if shape.peeks_ahead && rightchar < subject.len() {
        if f.invalid_utf {
            if let Some((utf::Decoded::Char(_), n)) = utf::decode(subject, rightchar) {
                rightchar += n;
            }
        } else {
            rightchar += 1;
            if f.utf {
                rightchar = char_end(subject, rightchar);
            }
        }
    }
    (leftchar, rightchar)
}

/// CAP's state for `built`'s pattern ([`Cap`]), if it has one.
///
/// Trusted (S-cap-2): `Built` is opaque; the state lives in the allocation
/// behind `Built::alive`.
#[verifier::external_body]
#[inline(always)]
fn cap_state(built: &Built) -> Option<&Cap> {
    built.alive.as_ref().as_ref()
}

/// What a match-only search on the meta engine (the lazy DFA, forward and
/// reverse) costs a call: [`META_CALL`] instructions and [`META_UNIT`] a
/// unit it searched (arm64 Mac: 2.3K to 3.3K a call, a find-all over
/// keep-md.php's document on its stages). The rent [`cap_pre`] pays
/// before it builds the dense DFA.
const META_CALL: u64 = 2400;
const META_UNIT: u64 = 2;

/// What building the dense DFA costs a state of the forward NFA
/// ([`Shape::states`]): 52K instructions, the median of nine CAP patterns
/// (19K to 93K, arm64 Mac).
const BUILD_STATE: u64 = 52_000;

const CAP_DENSE: u8 = 1;
const CAP_DENSE_ALWAYS: u8 = 2;
const CAP_TABLE: u8 = 4;
/// [`Cap::route`] holds [`cap_settle`]'s facts (0 while in the window).
const CAP_SETTLED: u8 = 8;
/// [`walks_prefiltered`]'s answer on a checked subject, kept with
/// [`CAP_DENSE`] and [`CAP_TABLE`] ([`cap_settle`]).
const CAP_WALKS: u8 = 16;
/// [`walks_prefiltered`]'s answer on an unchecked one.
const CAP_WALKS_UNCHECKED: u8 = 32;
/// A pattern whose searches all run the one-pass table as any capture
/// search: its [`CapFlag`] is cleared.
const CAP_DECLINED: u8 = CAP_SETTLED | CAP_TABLE;

/// The bit of [`Cap::route`] that keeps [`walks_prefiltered`]'s answer
/// for `unchecked`.
#[inline(always)]
fn walks_bit(unchecked: bool) -> (r: u8)
    ensures
        r == if unchecked { CAP_WALKS_UNCHECKED } else { CAP_WALKS },
{
    if unchecked { CAP_WALKS_UNCHECKED } else { CAP_WALKS }
}

/// Whether `settled`'s walk bits ([`walks_bit`]) keep what
/// [`walks_prefiltered`] answers with the prefilter `pf`, for a checked
/// subject and an unchecked one.
spec fn walks_kept(settled: u8, pf: Option<&prefilter::Prefilter>, f: Facts) -> bool {
    &&& (settled & CAP_WALKS != 0) == walks_spec(pf, f, false)
    &&& (settled & CAP_WALKS_UNCHECKED != 0) == walks_spec(pf, f, true)
}

/// Whether a search of `linear`'s pattern with an ovector of `pairs`
/// units, when its [`CapFlag`] is set, runs as a search for group 0 alone
/// whose groups [`cap_done`] then writes from the span (and marks `cache`
/// so); else it runs as any capture search. `rest` is the units from the
/// start offset to the subject's end. A group-0 search runs the dense DFA
/// or the meta engine's match-only search as [`exec`] decides for any,
/// with the DFA held back by the window ([`dense_first`]).
///
/// Until the meta engine's match-only searches have cost what the dense
/// DFA would cost to build ([`cap_charge`], the rent; [`BUILD_STATE`] for
/// each NFA state, the price), nothing is built: the group-0 search,
/// unless the pattern already has a one-pass table. That is rent-or-buy:
/// a pattern never pays more than twice what the better choice in
/// hindsight costs, and one matched a few times (PHP's compile churn)
/// never builds the DFA. After it, the facts [`cap_settle`] found once: a
/// pattern with a one-pass table runs it, unless the dense DFA takes the
/// search (the test [`exec`] makes before it runs one, with `prefilter`
/// for the VM's prefilter); every other runs as a group-0 search. A
/// declined pattern ([`CAP_DECLINED`]) has its flag cleared, so the
/// engine no longer comes here.
///
/// Cold and out of line: the engine's path for every other pattern keeps
/// its code as it is without CAP.
#[cold]
#[inline(never)]
pub(crate) fn cap_pre<U: CodeUnit>(
    linear: &Linear,
    prefilter: &LinearPrefilter<'_, U>,
    options: &MatchOptions,
    cache: &mut Cache,
    pairs: usize,
    rest: usize,
) -> (r: bool)
    ensures
        r ==> pairs >= 4,
{
    if pairs < 4 {
        return false;
    }
    let span = cap_route(linear, prefilter, options, rest);
    cache.cap_pending = span;
    span
}

/// [`cap_pre`]'s answer.
fn cap_route<U: CodeUnit>(linear: &Linear, prefilter: &LinearPrefilter<'_, U>, options: &MatchOptions, rest: usize) -> bool {
    let built = match linear.built() {
        Some(b) => b,
        None => return false,
    };
    let cap = match cap_state(built) {
        Some(c) => c,
        None => return false,
    };
    let shape = shape_of(built, Ghost(linear));
    let f = &linear.facts;
    let mut settled = cap.route.load(Ordering::Relaxed);
    if settled == 0 {
        if !cap_paid(cap, shape) {
            cap_charge(cap, (rest as u64).saturating_mul(META_UNIT));
            return onepass_built(built).is_none();
        }
        let unanchored = !(f.anchored || options.options & ANCHORED != 0 || shape.start_anchored);
        settled = cap_settle(linear, built, shape, unanchored, prefilter);
        cap.route.store(settled, Ordering::Relaxed);
        if settled == CAP_DECLINED {
            linear.cap.on.store(0, Ordering::Relaxed);
            return false;
        }
    }
    if settled & CAP_TABLE == 0 {
        return true;
    }
    let anchored = f.anchored || options.options & ANCHORED != 0 || shape.start_anchored;
    settled & CAP_DENSE != 0 && (anchored || settled & walks_bit(f.utf && options.options & NO_UTF_CHECK != 0) != 0)
}

/// Whether the rent [`cap_charge`] counted has reached the dense DFA's
/// price, [`BUILD_STATE`] for each state of the forward NFA (in tests, the
/// thread's own answer, [`affine_tests`]).
#[inline(always)]
fn cap_paid(cap: &Cap, shape: &Shape) -> bool {
    #[cfg(test)]
    if let Some(w) = affine_tests::window() {
        return w == 0;
    }
    cap.rent.load(Ordering::Relaxed) >= (shape.states as u64).saturating_mul(BUILD_STATE)
}

/// Whether CAP's window holds the dense DFA back for this search
/// ([`dense_first`]): the route is not settled and the rent is not paid,
/// so the search pays [`META_CALL`] toward it and runs on the meta engine.
fn cap_holds(cap: &Cap, shape: &Shape) -> bool {
    if cap.route.load(Ordering::Relaxed) == 0 && !cap_paid(cap, shape) {
        cap_charge(cap, META_CALL);
        return true;
    }
    false
}

/// Counts `rent` toward the dense DFA ([`cap_paid`]). A search before it
/// pays [`META_UNIT`] for each unit from the start to the subject's end,
/// the most it can read ([`cap_route`]; a long subject's first matches so
/// pay more than they read, and the DFA comes sooner), and [`META_CALL`]
/// when its group-0 search asks for the DFA ([`dense_first`]).
#[inline(always)]
fn cap_charge(cap: &Cap, rent: u64) {
    cap.rent.fetch_add(rent, Ordering::Relaxed);
}

/// [`cap_route`]'s facts past the window ([`CAP_SETTLED`]): the pattern
/// has a dense DFA ([`CAP_DENSE`]), which takes even an unanchored search
/// without a prefilter ([`CAP_DENSE_ALWAYS`]), and a one-pass table
/// ([`CAP_TABLE`]). Building the table answers the [`ENTRY_WINDOW`] asks
/// at once. Two threads may both settle a pattern: the DFA and the table
/// are each built once, so both find the same facts.
///
/// With a table, the dense DFA serves only a pattern whose matches all
/// start at a line start, as the native entry decides ([`exec_native`]):
/// there its walk to the next line costs less than a try per line
/// (bench.php's markdown headings, 25% to 33% less), and elsewhere the
/// table's one forward pass per try costs less than the dense DFA's two
/// walks (bench.php's tokenize, 5% more as a whole). A pattern left with
/// only its table is [`CAP_DECLINED`].
///
/// A pattern left with both also keeps [`walks_prefiltered`]'s answer for
/// a checked and an unchecked subject ([`CAP_WALKS`],
/// [`CAP_WALKS_UNCHECKED`]), which `cap_route` would otherwise ask on
/// every search (about 9 instructions, md's 0.45%): the prefilter is the
/// code object's, built once, so the answer is the pattern's.
fn cap_settle<U: CodeUnit>(
    linear: &Linear,
    built: &Built,
    shape: &Shape,
    unanchored: bool,
    prefilter: &LinearPrefilter<'_, U>,
) -> (r: u8)
    requires
        *built == built_of(linear),
    ensures
        r & CAP_DENSE != 0 && r & CAP_TABLE != 0 ==> exists|pf: Option<&prefilter::Prefilter>| walks_kept(r, pf, linear.facts),
{
    let f = &linear.facts;
    let mut s = CAP_SETTLED;
    if !f.ascii_only {
        if let Some(d) = dense_of(linear, built, f, unanchored, prefilter) {
            s |= CAP_DENSE;
            if d.always_anchored || d.scans_fast() {
                s |= CAP_DENSE_ALWAYS;
            }
        }
    }
    if s & CAP_DENSE_ALWAYS == 0 {
        if let Some(Some(_)) = built_table(linear, built, true) {
            s |= CAP_TABLE;
        }
    }
    if s & CAP_TABLE != 0 && !shape.line_start {
        s &= !CAP_DENSE;
    }
    if s & CAP_TABLE != 0 && s & CAP_DENSE != 0 {
        let pf = prefilter.get();
        let checked = walks_with(pf, f, false);
        let unchecked = walks_with(pf, f, true);
        // The facts above are the low four bits, so the walk bits start clear.
        assert(s & 0xf0 == 0) by {
            assert(forall|a: u8, b: u8| a & 0xf0 == 0 && b & 0xf0 == 0 ==> #[trigger] (a | b) & 0xf0 == 0) by (bit_vector);
            assert(forall|a: u8| a & 0xf0 == 0 ==> #[trigger] (a & 0xfe) & 0xf0 == 0) by (bit_vector);
            assert(!1u8 == 0xfe && 8u8 & 0xf0 == 0 && 1u8 & 0xf0 == 0 && 2u8 & 0xf0 == 0 && 4u8 & 0xf0 == 0) by (bit_vector);
        }
        if checked {
            s |= CAP_WALKS;
        }
        if unchecked {
            s |= CAP_WALKS_UNCHECKED;
        }
        assert(forall|a: u8| #![auto] a & 0xf0 == 0 ==> a & 16 == 0 && a & 32 == 0 && (a | 16) & 32 == 0 && (a | 16) & 16 != 0
            && (a | 32) & 16 == 0 && (a | 32) & 32 != 0 && (a | 16 | 32) & 16 != 0 && (a | 16 | 32) & 32 != 0) by (bit_vector);
        assert(walks_kept(s, pf, *f));
    }
    s
}

/// After a call [`cap_pre`] routed: clears `cache`'s mark, and for a
/// match writes its groups `1..` into `ovector` from its span (pair 0,
/// which the group-0 search wrote) and its separators in `subject`,
/// where CAP's state places them ([`affine::marks_at`],
/// [`affine::fill`]): within the subject. Given S-cap-1 they are the
/// capture path's ([`lemma_cap_pairs`]).
pub(crate) fn cap_done(
    linear: &Linear,
    cache: &mut Cache,
    matched: bool,
    ovector: &mut [usize],
    subject: &[u8],
) -> (r: Result<(), MatchError>)
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    cache.cap_pending = false;
    if !matched {
        return Ok(());
    }
    let len = subject.len();
    let cap = match linear.built() {
        Some(b) => match cap_state(b) {
            Some(c) => c,
            None => return Err(error(codes::ERROR_INTERNAL)),
        },
        None => return Err(error(codes::ERROR_INTERNAL)),
    };
    // Pair 0 is the match the group-0 search wrote, inside the subject
    // (its `ov_within`); the C API's record of the call does not carry
    // that, so it is read again here.
    if ovector.len() < 2 || ovector[0] > ovector[1] || ovector[1] > len {
        return Err(error(codes::ERROR_INTERNAL));
    }
    let ghost before = ovector@;
    affine::marks_at(&cap.marks, subject, ovector[0], ovector[1], &mut cache.marks);
    let ghost mk = affine::ints(cache.marks@);
    affine::fill(&cap.edges, cache.marks.as_slice(), ovector);
    proof {
        assert forall|i: int| 0 <= i < ovector@.len() && #[trigger] ovector@[i] != before[i] implies crate::driver::pair_within(
            ovector@,
            i / 2,
            len as int,
        ) by {
            let g = i / 2;
            assert(2 <= i && g <= cap.edges@.len() && 2 * g + 1 < ovector@.len());
            assert(ovector@[2 * g] != before[2 * g] || ovector@[2 * g + 1] != before[2 * g + 1] || true);
            assert(ovector@[2 * g] == affine::edge_pos(cap.edges@[g - 1][0], before[0] as int, before[1] as int, mk));
            assert(ovector@[2 * g + 1] == affine::edge_pos(cap.edges@[g - 1][1], before[0] as int, before[1] as int, mk));
        }
    }
    Ok(())
}

impl Cache {
    /// Whether the last call ran as a group-0 search whose groups CAP
    /// writes from the span ([`cap_done`]).
    #[inline(always)]
    pub(crate) fn cap_pending(&self) -> bool {
        self.cap_pending
    }

    /// Clears [`Cache::cap_pending`]: the call went on to the VM.
    #[inline(always)]
    pub(crate) fn cap_clear(&mut self) {
        self.cap_pending = false;
    }

    /// Whether the last search found another thread building its
    /// pattern ([`Cache::busy`]), clearing it.
    pub(crate) fn take_busy(&mut self) -> bool {
        let b = self.busy;
        self.busy = false;
        b
    }

    /// Makes the searches wait for another thread's build (`on`) or leave
    /// it to that thread ([`Cache::block`]).
    pub(crate) fn set_block(&mut self, on: bool) {
        self.block = on;
    }
}

/// S-cap-1: every match of `linear`'s automaton places group `g` at
/// `edges[g - 1]`'s offsets ([`affine::edge_pos`]) from its span and the
/// offsets of `marks` in it ([`affine::mark_offsets`]), inside it.
/// `edges` and `marks` are what [`affine::analyse`] gave for the `Hir`
/// the automaton was built from; the claim is the analysis's, taken on
/// trust, with the differential tests (`affine_tests`) as its evidence.
pub(crate) open spec fn cap_places(linear: &Linear, edges: Seq<[affine::Edge; 2]>, marks: Seq<affine::Mark>) -> bool {
    &&& linear.spec_facts().synthetic is None
    &&& edges.len() == linear.spec_facts().captures
    &&& forall|s: Seq<u8>, p: int, g: int|
        ra_end(linear, s, p) is Some && 1 <= g <= edges.len() ==> #[trigger] ra_group(linear, s, p, g) == Some(
            (
                affine::edge_pos(
                    edges[g - 1][0],
                    p,
                    ra_end(linear, s, p).unwrap(),
                    affine::mark_offsets(marks, s, p, ra_end(linear, s, p).unwrap()),
                ),
                affine::edge_pos(
                    edges[g - 1][1],
                    p,
                    ra_end(linear, s, p).unwrap(),
                    affine::mark_offsets(marks, s, p, ra_end(linear, s, p).unwrap()),
                ),
            ),
        )
}

/// CAP1: given S-cap-1 ([`cap_places`]), the groups [`affine::fill`]
/// writes from the span of the automaton's match at `p` of `s`, with the
/// offsets [`affine::marks_at`] found in it, are the capture path's,
/// [`vm_pair`]: what [`report`] writes from the capture engine's slots
/// for the same match.
pub(crate) proof fn lemma_cap_pairs(
    linear: &Linear,
    s: Seq<u8>,
    p: int,
    edges: Seq<[affine::Edge; 2]>,
    marks: Seq<affine::Mark>,
    mk: Seq<int>,
    old_ov: Seq<usize>,
    new_ov: Seq<usize>,
)
    requires
        cap_places(linear, edges, marks),
        ra_end(linear, s, p) is Some,
        old_ov.len() >= 2,
        old_ov[0] <= old_ov[1],
        old_ov[0] == vm_pair(linear, s, p, 0).0,
        old_ov[1] == vm_pair(linear, s, p, 0).1,
        mk == affine::mark_offsets(marks, s, old_ov[0] as int, old_ov[1] as int),
        affine::filled(edges, mk, old_ov, new_ov),
    ensures
        forall|g: int|
            0 <= g <= linear.spec_facts().captures && 2 * g + 1 < new_ov.len() ==> #[trigger] new_ov[2 * g]
                == vm_pair(linear, s, p, g).0 && new_ov[2 * g + 1] == vm_pair(linear, s, p, g).1,
{
    let e = ra_end(linear, s, p).unwrap();
    assert(vm_end(linear, s, p) == Some(e));
    assert forall|g: int|
        0 <= g <= linear.spec_facts().captures && 2 * g + 1 < new_ov.len() implies #[trigger] new_ov[2 * g]
            == vm_pair(linear, s, p, g).0 && new_ov[2 * g + 1] == vm_pair(linear, s, p, g).1 by {
        if g == 0 {
            assert(new_ov[0] == old_ov[0]);
            assert(new_ov[1] == old_ov[1]);
        } else {
            let a = affine::edge_pos(edges[g - 1][0], p, e, mk);
            let b = affine::edge_pos(edges[g - 1][1], p, e, mk);
            assert(old_ov[0] == p && old_ov[1] == e);
            assert(ra_group(linear, s, p, g) == Some((a, b)));
            assert(a <= e && b <= e);
            assert(vm_pair(linear, s, p, g) == (a, b));
            assert(1 <= g <= edges.len() && 2 * g + 1 < new_ov.len());
            assert(new_ov[2 * g] == affine::edge_pos(edges[g - 1][0], old_ov[0] as int, old_ov[1] as int, mk));
            assert(new_ov[2 * g + 1] == affine::edge_pos(edges[g - 1][1], old_ov[0] as int, old_ov[1] as int, mk));
        }
    }
}

/// The dense DFA [`dense::build_for`] made for `built`'s pattern, if it
/// has one.
uninterp spec fn dense_tab(built: Built) -> Option<dense::Dense>;

/// `built`'s dense DFA for a search that needs only group 0, built on the
/// pattern's first such search from its newline and synthetic group (`f`),
/// or `None` when it has none ([`dense::build_for`]). A first search that
/// can walk it only from a run start (`unanchored`, and no search of the
/// pattern walks with `prefilter`, [`walks_prefiltered`]) has the build
/// give up as soon as a start is not one (DN1 statement 5): the meta
/// engine answers such a search either way. The prefilter is asked only
/// in that first build, which std's `OnceLock` runs out of line.
///
/// Trusted (S-dn1-2): `Built` is opaque, and its cell is std's `OnceLock`.
/// What it gives is what [`dense::build_for`] ensured: two checked tables,
/// built from the `Hir` lowered again from `linear`, whose automaton
/// `built` is.
#[verifier::external_body]
#[inline(always)]
fn dense_of<'b, U: CodeUnit>(
    linear: &Linear,
    built: &'b Built,
    f: &Facts,
    unanchored: bool,
    prefilter: &LinearPrefilter<'_, U>,
) -> (r: Option<&'b dense::Dense>)
    requires
        *built == built_of(linear),
    ensures
        r matches Some(d) ==> d.wf() && dense_tab(*built) == Some(*d),
{
    match built.dense.get() {
        Some(d) => d.as_ref(),
        None => dense_first(linear, built, f, unanchored, prefilter),
    }
}

/// [`dense_of`] for a search that needs only group 0: `Err` while another
/// thread holds the build claim ([`Linear::claim_builds`]) and the DFA is
/// not built, unless the search waits for it (`block`, #1258).
#[inline(always)]
fn dense_now<'b, U: CodeUnit>(
    linear: &Linear,
    built: &'b Built,
    f: &Facts,
    unanchored: bool,
    prefilter: &LinearPrefilter<'_, U>,
    block: bool,
) -> (r: Result<Option<&'b dense::Dense>, ()>)
    requires
        *built == built_of(linear),
    ensures
        r matches Ok(Some(d)) ==> d.wf() && dense_tab(*built) == Some(*d),
{
    if block || dense_set(built) {
        return Ok(dense_of(linear, built, f, unanchored, prefilter));
    }
    if !linear.claim_builds() {
        return Err(());
    }
    let d = dense_of(linear, built, f, unanchored, prefilter);
    linear.release_builds();
    Ok(d)
}

/// Whether `built`'s dense DFA cell is set, so [`dense_of`] only reads it.
///
/// Trusted (S-dn1-2): `Built` is opaque, and its cell is std's `OnceLock`.
#[verifier::external_body]
#[inline(always)]
fn dense_set(built: &Built) -> bool {
    built.dense.get().is_some()
}

/// `built`'s dense DFA if its cell is set, building nothing: one read of
/// the cell where [`dense_set`] and then [`dense_of`] make two.
///
/// Trusted (S-dn1-2): `Built` is opaque, and its cell is std's `OnceLock`.
#[verifier::external_body]
#[inline(always)]
fn dense_built(built: &Built) -> (r: Option<&dense::Dense>)
    ensures
        r matches Some(d) ==> d.wf() && dense_tab(*built) == Some(*d),
{
    match built.dense.get() {
        Some(d) => d.as_ref(),
        None => None,
    }
}

/// [`dense_of`] before the DFA is built: builds it, unless CAP's window
/// holds it back ([`cap_pre`]): a pattern CAP serves builds it once the
/// meta engine's searches have cost what it would ([`cap_paid`]), and a
/// search that wants only group 0 pays [`META_CALL`] toward that too.
/// Until then such a search runs on the meta engine. The build is
/// [`dense::build_for`]'s, gated as [`dense_of`] says (DN1 statement 5).
///
/// Trusted (S-cap-3): `Built` is opaque, and its cell is std's `OnceLock`,
/// as for [`dense_of`]; the build lowers the `Hir` again from `linear`,
/// whose automaton `built` is.
#[verifier::external_body]
#[cold]
#[inline(never)]
fn dense_first<'b, U: CodeUnit>(linear: &Linear, built: &'b Built, f: &Facts, unanchored: bool, prefilter: &LinearPrefilter<'_, U>) -> Option<&'b dense::Dense>
    requires
        *built == built_of(linear),
{
    if cap_state(built).is_some_and(|cap| cap_holds(cap, &built.shape)) {
        return None;
    }
    crate::lazy::get_or_init(&built.dense, || dense::build_for(&linear.hir_again()?, f.newline, f.synthetic, unanchored && !walks_prefiltered(prefilter, f, false), built.shape.wide_lead))
        .as_ref()
}

/// The dense DFA's leftmost-first search from `from`, anchored or not
/// ([`dense::Dense::find`]). A match `Match(b, e, tail)` is the
/// automaton's, from `b` to `e`, with the VM's end `e - 1` when `tail`
/// (the final newline a tail `$` or `\Z` took, [`vm_end`]). `Restart(p)`
/// (at a position from `restart_from` on): no match starts before `p`, where the walk came
/// back to the start state of a fresh search. `Unknown`: the tables gave no
/// start for an end.
///
/// Trusted (S-dn1-3): the tables are regex-automata's determinization of
/// the NFAs the meta engine builds from the same `Hir` (S-dn1-1), the
/// reverse one built shrunk (regex-automata's `shrink`, which the meta
/// engine does not use for it), with the threads that pass the synthetic
/// group tagged, so their walks find the
/// end and the start of the automaton's leftmost-first match, and whether
/// that match set the synthetic group (S-le1-1); a walk back in a fresh
/// search's start state with no match has passed only positions where no
/// match starts. With native code for the forward table (after
/// `pcre2_jit_compile`, made once the walk has read enough units for it to
/// pay: `native::dense_walked`), a search with no restart whose walk starts
/// in the entry the code was lowered from (a search from 0's) runs that
/// code instead: the `Encoded` code for the table's lowered program
/// (S-jit-3 and S-jit-4, `exec.rs`), called through `Entry`, which answers
/// as the program (JS3, `Encoded`'s invariant `program_code`, JIT1
/// statement 10), which answers as the walk (JS4, `lower_dense`, `refine::lemma_dense_search`).
///
/// Which searches run the code is `native::dense_runs`'s (verified), and
/// what they count `native::dense_count`'s (verified). It reaches
/// `native::dense_walked` (verified): the unit count's atomic,
/// the tier decision (`native::tier`) and the mapper's `map` (mmap and
/// mprotect in the C API). What this contract takes from it is that
/// `built.code.dense_native[k]` is written only there, with
/// `mapper.map` of `native::dense_code` of this table `d`, unanchored
/// (`k` 0) or anchored (`k` 1), or with none.
#[verifier::external_body]
#[inline(always)]
fn run_dense(
    built: &Built,
    d: &dense::Dense,
    subject: &[u8],
    from: usize,
    anchored: bool,
    restart_from: usize,
    Ghost(linear): Ghost<&Linear>,
) -> (r: dense::Found)
    requires
        d.wf(),
        from <= subject@.len(),
        subject@.len() <= isize::MAX,
        dense_tab(built_of(linear)) == Some(*d),
        *built == built_of(linear),
    ensures
        r matches dense::Found::Match(b, e, tail) ==> {
            &&& from <= b <= e <= subject@.len()
            &&& ra_end(linear, subject@, b as int) == Some(e as int)
            &&& vm_end(linear, subject@, b as int) == Some(if tail && e > b { e - 1 } else { e as int })
            &&& anchored ==> b == from
            &&& forall|q: int| from <= q < b ==> ra_end(linear, subject@, q) is None
        },
        r is NoMatch ==> forall|q: int|
            from <= q <= subject@.len() && (anchored ==> q == from) ==> ra_end(linear, subject@, q) is None,
        r matches dense::Found::Restart(p) ==> !anchored && from < p <= subject@.len() && forall|q: int|
            from <= q < p ==> ra_end(linear, subject@, q) is None,
{
    // A search with no restart whose walk starts in the entry the forward
    // table's native code was lowered from (`Dense::lowered`: a search from
    // 0's) runs that code once it is made: an `Encoded`'s code, which
    // answers as the lowered program (JS3, `Encoded`'s invariant), which
    // answers as the walk from any start in that entry (`lower_dense`'s
    // JS4, `refine::lemma_dense_search`). That is every search from 0, and
    // every unanchored one of a table whose unanchored starts are one
    // entry (#1337). Until then such a search walks, and counts the units
    // it read towards making it.
    let mut stop = from;
    if (anchored || restart_from == usize::MAX) && native::dense_runs(built, d, subject, from, anchored) {
        if let Some(Some(n)) = built.code.dense_native[usize::from(anchored)].get() {
            let mut out = [UNSET; native::SLOTS];
            return d.finish(subject, from, anchored, dense::Walk::of_native(n.search(subject, from, &mut out), out[0]));
        }
        let r = d.find(subject, from, anchored, restart_from, &mut stop);
        native::dense_count(built, d, anchored, stop - from);
        return r;
    }
    d.find(subject, from, anchored, restart_from, &mut stop)
}

/// [`leftmost`]'s search loop on the dense DFA: no search state, so no
/// slot. The VM's end is in `end_out`. With a prefilter (`pf`, the VM's,
/// which an unanchored search only), the search starts at its first
/// candidate and goes on from the next one wherever the walk comes back to
/// a fresh start state, as the meta engine's lazy DFA does with its own.
/// `None` when the VM answers.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn leftmost_dense(
    linear: &Linear,
    pattern: &PatternFacts,
    built: &Built,
    d: &dense::Dense,
    pf: Option<&prefilter::Prefilter>,
    unchecked: bool,
    subject: &[u8],
    start: usize,
    anchored: bool,
    shape: &Shape,
    begin_out: &mut usize,
    m_end_out: &mut usize,
    end_out: &mut usize,
) -> (r: Option<bool>)
    requires
        d.wf(),
        dense_tab(built_of(linear)) == Some(*d),
        *built == built_of(linear),
        start <= subject@.len(),
        subject@.len() <= isize::MAX,
        shape.unit_starts == ra_unit_starts(linear),
        !linear.spec_facts().ascii_only,
    ensures
        r == Some(true) ==> {
            let (begin, m_end) = (*final(begin_out), *final(m_end_out));
            let s = subject@;
            let f = linear.spec_facts();
            &&& start <= begin <= *final(end_out) <= m_end <= s.len()
            &&& ra_end(linear, s, begin as int) == Some(m_end as int)
            &&& vm_end(linear, s, begin as int) == Some(*final(end_out) as int)
            &&& begin > start ==> !anchored
            &&& begin > start && f.utf && cont(s, begin as int) ==> begin != m_end && !ra_unit_starts(linear)
            &&& forall|q: int|
                start <= q < begin && tries(s, start as int, anchored, f.utf, q) ==> ra_end(linear, s, q) is None
        },
        r == Some(false) ==> forall|q: int|
            start <= q <= subject@.len() && tries(subject@, start as int, anchored, linear.spec_facts().utf, q)
                ==> ra_end(linear, subject@, q) is None,
{
    let f = &linear.facts;
    let ghost s = subject@;
    let len = subject.len();
    let pf = dense_prefilter(pf, anchored, d);
    let mut memory = prefilter::Memory::empty();
    let mut from = start;
    let mut found = false;
    loop
        invariant_except_break
            !found,
        invariant
            from <= subject@.len() + 1,
            s == subject@,
            len == s.len(),
            subject@.len() <= isize::MAX,
            start <= from,
            anchored ==> from == start,
            anchored ==> pf is None,
            *f == linear.spec_facts(),
            !f.ascii_only,
            *built == built_of(linear),
            d.wf(),
            dense_tab(built_of(linear)) == Some(*d),
            shape.unit_starts == ra_unit_starts(linear),
            prefilter::memory_within(memory, len as int),
            forall|q: int|
                start <= q < from && q <= s.len() && tries(s, start as int, anchored, f.utf, q) ==> ra_end(linear, s, q) is None,
        ensures
            found ==> {
                &&& start <= *begin_out <= *end_out <= *m_end_out <= s.len()
                &&& ra_end(linear, s, *begin_out as int) == Some(*m_end_out as int)
                &&& vm_end(linear, s, *begin_out as int) == Some(*end_out as int)
                &&& *begin_out > start ==> !anchored
                &&& *begin_out > start && f.utf && cont(s, *begin_out as int) ==> *begin_out != *m_end_out
                    && !ra_unit_starts(linear)
                &&& forall|q: int|
                    start <= q < *begin_out && tries(s, start as int, anchored, f.utf, q) ==> ra_end(linear, s, q) is None
            },
            !found ==> forall|q: int|
                start <= q <= s.len() && tries(s, start as int, anchored, f.utf, q) ==> ra_end(linear, s, q) is None,
        decreases subject@.len() + 1 - from,
    {
        if from > len {
            break;
        }
        if let Some(pf) = pf {
            match candidate_from(pf, subject, from, unchecked, &mut memory, Ghost(linear)) {
                Some(c) => {
                    proof {
                        assert forall|q: int|
                            start <= q < c && q <= s.len() && tries(s, start as int, anchored, f.utf, q) implies ra_end(linear, s, q) is None by {
                            if q >= from {
                                assert(seam_at(linear, s, q));
                            }
                        }
                    }
                    from = c;
                },
                None => {
                    proof {
                        assert forall|q: int|
                            start <= q <= s.len() && tries(s, start as int, anchored, f.utf, q) implies ra_end(linear, s, q) is None by {
                            if q >= from {
                                assert(seam_at(linear, s, q));
                            }
                        }
                    }
                    break;
                },
            }
        }
        let restart_from = match pf {
            Some(pf) => pf.restart_from(&memory, unchecked),
            None => usize::MAX,
        };
        let (begin, m_end, tail) = match run_dense(built, d, subject, from, anchored, restart_from, Ghost(linear)) {
            dense::Found::Unknown => return None,
            dense::Found::NoMatch => {
                proof {
                    assert forall|q: int|
                        start <= q <= s.len() && tries(s, start as int, anchored, f.utf, q) implies ra_end(linear, s, q) is None by {
                        if q >= from && anchored {
                            assert(q == start);
                        }
                    }
                }
                break;
            },
            dense::Found::Restart(p) => {
                from = p;
                continue;
            },
            dense::Found::Match(b, e, t) => (b, e, t),
        };
        *begin_out = begin;
        *m_end_out = m_end;
        *end_out = if tail && m_end > begin {
            m_end - 1
        } else {
            m_end
        };
        if f.utf && begin == m_end && begin > start && is_continuation_at(subject, begin) {
            from = begin + 1;
            continue;
        }
        if begin > start && (shape.unit_starts && is_continuation_at(subject, begin) || (shape.unit_starts
            || f.invalid_utf) && pattern.startline && subject.get(begin - 1) != Some(&f.newline)) {
            return None;
        }
        found = true;
        break;
    }
    Some(found)
}

/// The prefilter [`leftmost_dense`]'s walk restarts from: none for an
/// anchored search or an always-anchored pattern, which try only the
/// start. A start that is a run is skipped with `memchr` inside the walk,
/// which costs less than a restart and a prefilter call at each exit,
/// unless every prefix is at least two units
/// ([`prefilter::Prefilter::long_prefixes`]): `timed out|refused|...`
/// exits on `t`, `r` and `u`, which Teddy skips (#1278).
#[inline(always)]
// (`match` for `?`: the verified code is written in the forms Verus specifies.)
#[allow(clippy::question_mark)]
fn dense_prefilter<'p>(pf: Option<&'p prefilter::Prefilter>, anchored: bool, d: &dense::Dense) -> (r: Option<
    &'p prefilter::Prefilter,
>)
    ensures
        anchored ==> r is None,
        r is None || r == pf,
{
    // No prefilter needs no test (the dense route's short rests).
    let long = match pf {
        Some(p) => p.long_prefixes(),
        None => return None,
    };
    if anchored || d.always_anchored || d.scans_fast() && !long {
        None
    } else {
        pf
    }
}

/// [`exec`] for a search the dense DFA runs: the search
/// ([`leftmost_dense`]), then what `exec` does after it, with no search
/// state to measure for the heap check (the tables were built with the
/// automaton, and a search allocates nothing). Only group 0 is
/// written: `exec` takes it for a call that needs no other group.
#[verifier::spinoff_prover]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn exec_dense(
    linear: &Linear,
    built: &Built,
    pattern: &PatternFacts,
    pf: Option<&prefilter::Prefilter>,
    d: &dense::Dense,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    shape: &Shape,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        start <= subject@.len(),
        d.wf(),
        dense_tab(built_of(linear)) == Some(*d),
        shape.unit_starts == ra_unit_starts(linear),
        runs_with(options.options, linear.spec_facts(), pattern.notempty || pattern.notempty_atstart),
        !linear.spec_facts().ascii_only,
        *built == built_of(linear),
        old(ovector)@.len() < 4 || linear.spec_facts().captures == 0,
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Ok(Some(o)) ==> (o.status is Matched && lin_anchored(linear, options) ==> o.startchar == start),
        r matches Ok(Some(o)) ==> o.startchar <= subject@.len() && !(o.status is Partial),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Ok(Some(o))
            ==> agrees(linear, pattern, subject@, start as int, options, o, final(ovector)@)),
{
    let opts = options.options;
    cg_pcre2_syntax::units::units_len(subject);
    let f = &linear.facts;
    let limits = &options.limits;
    let no_match = Ok(Some(MatchOutcome {
        status: MatchStatus::NoMatch,
        captures: 0,
        mark: None,
        startchar: 0,
        leftchar: 0,
        rightchar: 0,
    }));
    let anchored = f.anchored || opts & ANCHORED != 0;
    let mut begin: usize = 0;
    let mut m_end: usize = 0;
    let mut end: usize = 0;
    let ghost s = subject@;
    let unchecked = f.utf && opts & NO_UTF_CHECK != 0;
    let found = match leftmost_dense(linear, pattern, built, d, pf, unchecked, subject, start, anchored, shape, &mut begin, &mut m_end, &mut end) {
        Some(found) => found,
        None => return Ok(None),
    };
    if !found {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, None, false);
            }
        }
        return no_match;
    }
    let (leftchar, rightchar) = inspected(f, shape, subject, begin, m_end);
    if limits.offset_limit != UNSET && begin > limits.offset_limit {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), false);
            }
        }
        return no_match;
    }
    if f.firstline && !anchored && past_first_line(subject, start, f.newline, begin) {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), false);
            }
        }
        return no_match;
    }
    // The CRLF advance skips the LF of a CRLF: the VM decides.
    if crlf_skipped(f, subject, start, begin) {
        return Ok(None);
    }
    proof {
        if agreement_premises(linear, pattern, s, start as int, options) {
            lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), true);
        }
    }
    let ghost before = ovector@;
    write_pair(ovector, 0, [begin, end]);
    proof {
        lemma_pair_written(before, before, ovector@, 0, [begin, end]@, subject@.len() as int);
        assert forall|g: int|
            0 <= g && 2 * g + 1 < ovector@.len() && g <= f.captures implies ovector@[2 * g] == vm_pair(
                linear,
                s,
                begin as int,
                g,
            ).0 && ovector@[2 * g + 1] == vm_pair(linear, s, begin as int, g).1 by {
            assert(g == 0);
        }
    }
    Ok(Some(MatchOutcome {
        status: MatchStatus::Matched,
        captures: f.captures.saturating_add(1),
        mark: None,
        startchar: begin,
        leftchar,
        rightchar,
    }))
}


/// What the unanchored search's native code (JF1) answers.
#[derive(Clone, Copy)]
#[verifier::allow(autoderive_clone_without_spec)]
enum FindR {
    /// The leftmost match.
    Hit(usize, usize),
    /// No match from the start.
    Miss,
    /// The code gave the search back, or there is none.
    Gave,
}

/// A find program's answer as its code gives it
/// ([`native::NativeFind::find_ends`]): the end it returns and path slot 0
/// after it. All ones twice is no match, all ones then a position a search
/// given back, and anything else the match from the slot to the end.
fn raw_found(end: usize, start: usize) -> (r: FindR)
    ensures
        r is Miss <==> end == usize::MAX && start == usize::MAX,
        r is Gave <==> end == usize::MAX && start != usize::MAX,
        end != usize::MAX ==> r == FindR::Hit(start, end),
{
    if end != usize::MAX {
        FindR::Hit(start, end)
    } else if start == usize::MAX {
        FindR::Miss
    } else {
        FindR::Gave
    }
}

/// The unanchored search's native code (JF1) from `at`, once it was made
/// after `pcre2_jit_compile` (`native::native_of`): `Gave` until then.
///
/// Trusted (S-op1-3): the table is regex-automata's one-pass construction
/// over the NFA the meta engine builds from the same `Hir` (S-op1-1), so
/// its anchored leftmost-first match at each position is the automaton's
/// (S-le1-1). The code, made from the program `lower` made of that table
/// (JS4: the program answers as the table at each position), or from its
/// `scan_ordered` renaming (which answers as the program), is an
/// `EncodedFind`'s (`native::find_code`): memory safe and linear (JS1,
/// JS2), and answering as `ir_find` (JS3, `fsim::lemma_native_find`),
/// which finds the first position whose anchored search matches
/// (`spec::lemma_find_leftmost`). The code is the C API's `exec::Code`,
/// whose `find_at` (verified) calls it through `pages_call` with the
/// `Pages` token its type invariant holds (S-jit-3); this function calls
/// it through the trait object, [`native::NativeFind::find_ends`] at
/// [`native::SLOTS`] slots (the fast route's search, its answer in
/// registers) and [`native::NativeFind::find_wide`] at [`native::WIDE`].
#[verifier::external_body]
#[inline(always)]
fn run_find<const N: usize>(built: &Built, subject: &[u8], at: usize, slots: &mut [usize; N], Ghost(linear): Ghost<&Linear>) -> (r: FindR)
    requires
        at <= subject@.len(),
        forall|k: int| 0 <= k < N ==> #[trigger] old(slots)[k] == UNSET,
        *built == built_of(linear),
    ensures
        r matches FindR::Hit(b, e) ==> at <= b <= e <= subject@.len() && ra_end(linear, subject@, b as int) == Some(e as int)
            && (forall|g: int| op_group(*final(slots), b as int, e as int, g) == ra_group(linear, subject@, b as int, g))
            && forall|q: int| at <= q < b ==> ra_end(linear, subject@, q) is None,
        r is Miss ==> forall|q: int| at <= q <= subject@.len() ==> ra_end(linear, subject@, q) is None,
{
    let Some(n) = built.code.native_find.get().and_then(|n| n.as_deref()) else {
        return FindR::Gave;
    };
    // The slot arrays are the table's width's (`N` is a constant, so the
    // choice costs nothing).
    if let Ok(o) = <&mut [usize; native::SLOTS]>::try_from(&mut slots[..]) {
        let (end, start) = n.find_ends(subject, at, o);
        raw_found(end, start)
    } else if let Ok(o) = <&mut [usize; native::WIDE]>::try_from(&mut slots[..]) {
        match n.find_wide(subject, at, o) {
            native::Found::Hit { start, end } => FindR::Hit(start, end),
            native::Found::Miss => FindR::Miss,
            native::Found::Resume(_) => FindR::Gave,
        }
    } else {
        FindR::Gave
    }
}

/// [`leftmost_onepass`] for a search whose matches need not start at the
/// start offset: the unanchored search's native code (JF1), which tries
/// every position (no UTF, where a continuation unit is not tried).
/// `None` when it gives the search back or there is none.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[inline(always)]
fn leftmost_find<const N: usize>(
    linear: &Linear,
    built: &Built,
    subject: &[u8],
    start: usize,
    begin_out: &mut usize,
    m_end_out: &mut usize,
    slots: &mut [usize; N],
) -> (r: Option<bool>)
    requires
        start <= subject@.len(),
        N <= onepass::WIDE,
        *built == built_of(linear),
        forall|k: int| 0 <= k < N ==> #[trigger] old(slots)[k] == UNSET,
    ensures
        r == Some(true) ==> {
            let (begin, m_end, op) = (*final(begin_out), *final(m_end_out), *final(slots));
            let s = subject@;
            let f = linear.spec_facts();
            &&& start <= begin <= m_end <= s.len()
            &&& ra_end(linear, s, begin as int) == Some(m_end as int)
            &&& !f.utf
            &&& forall|g: int| op_group(op, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g)
            &&& forall|q: int| start <= q < begin ==> ra_end(linear, s, q) is None
        },
        r == Some(false) ==> forall|q: int| start <= q <= subject@.len() ==> ra_end(linear, subject@, q) is None,
{
    if linear.facts.utf {
        return None;
    }
    match run_find(built, subject, start, slots, Ghost(linear)) {
        FindR::Hit(b, e) => {
            *begin_out = b;
            *m_end_out = e;
            Some(true)
        },
        FindR::Miss => Some(false),
        FindR::Gave => table_tries(linear, built, subject, start, begin_out, m_end_out, slots),
    }
}

/// [`leftmost_find`] where the unanchored search's native code gives the
/// search back or there is none: the table run anchored at each position
/// from `start`, the first that matches holding the leftmost match (the
/// leftmost-first match from `start` is the anchored match at the first
/// position that has one, as `ra_end` is read). Only on a rest of at most
/// [`crate::engine::WAIT_REST`] units, so the work is bounded, and only
/// with the table built; `None` otherwise, for the meta engine.
#[allow(clippy::question_mark)] // Verus takes `match`, not `?`.
#[inline(never)]
fn table_tries<const N: usize>(
    linear: &Linear,
    built: &Built,
    subject: &[u8],
    start: usize,
    begin_out: &mut usize,
    m_end_out: &mut usize,
    slots: &mut [usize; N],
) -> (r: Option<bool>)
    requires
        start <= subject@.len(),
        *built == built_of(linear),
        !linear.spec_facts().utf,
        N <= onepass::WIDE,
    ensures
        r == Some(true) ==> {
            let (begin, m_end, op) = (*final(begin_out), *final(m_end_out), *final(slots));
            let s = subject@;
            &&& start <= begin <= m_end <= s.len()
            &&& ra_end(linear, s, begin as int) == Some(m_end as int)
            &&& forall|g: int| op_group(op, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g)
            &&& forall|q: int| start <= q < begin ==> ra_end(linear, s, q) is None
        },
        r == Some(false) ==> forall|q: int| start <= q <= subject@.len() ==> ra_end(linear, subject@, q) is None,
{
    cg_pcre2_syntax::units::units_len(subject);
    if subject.len() - start > crate::engine::WAIT_REST {
        return None;
    }
    let o = match onepass_built(built) {
        Some(o) => o,
        None => return None,
    };
    if o.slots > N {
        return None;
    }
    let mut p = start;
    while p <= subject.len()
        invariant
            start <= p <= subject@.len() + 1,
            subject@.len() <= isize::MAX,
            o.slots <= N <= onepass::WIDE,
            o.wf(),
            o.answers(),
            table_of(built_of(linear)) == Some(*o),
            *built == built_of(linear),
            forall|q: int| start <= q < p ==> ra_end(linear, subject@, q) is None,
        decreases subject@.len() + 1 - p,
    {
        let mut tried = [UNSET; N];
        if let Some(e) = run_table(o, built, subject, p, &mut tried, linear) {
            *slots = tried;
            *begin_out = p;
            *m_end_out = e;
            return Some(true);
        }
        p += 1;
    }
    Some(false)
}


/// [`exec`] for a one-pass capture search anchored at the start offset
/// (`anchored`, or every match starts at the subject's start and the tries
/// are off): the table alone, with no search state ([`exec`]'s comment
/// says why the limits answer the same). Out of line, as [`exec`]'s proof
/// is at its resource limit without it.
// `pattern` is read only by the proof, which a plain build erases.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn exec_onepass<const N: usize>(
    linear: &Linear,
    pattern: &PatternFacts,
    built: &Built,
    o: &onepass::OnePass,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    shape: &Shape,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        o.slots <= N <= onepass::WIDE,
        start <= subject@.len(),
        subject@.len() <= isize::MAX,
        *built == built_of(linear),
        *shape == shape_spec(linear),
        shape_holds(linear),
        shape.unit_starts == ra_unit_starts(linear),
        o.wf(),
        o.answers(),
        table_of(*built) == Some(*o),
        runs_with(options.options, linear.spec_facts(), pattern.notempty || pattern.notempty_atstart),
        !linear.spec_facts().ascii_only,
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Ok(Some(o)) ==> (o.status is Matched && lin_anchored(linear, options) ==> o.startchar == start),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Ok(Some(o))
            ==> agrees(linear, pattern, subject@, start as int, options, o, final(ovector)@)),
{
    let f = &linear.facts;
    let opts = options.options;
    let limits = &options.limits;
    let anchored = f.anchored || opts & ANCHORED != 0;
    let groups = (f.captures as usize).saturating_add(1);
    let no_match = Ok(Some(MatchOutcome {
        status: MatchStatus::NoMatch,
        captures: 0,
        mark: None,
        startchar: 0,
        leftchar: 0,
        rightchar: 0,
    }));
    let mut begin: usize = 0;
    let mut m_end: usize = 0;
    // The table's groups, which the unanchored search's native code writes
    // in place (no copy on the entry's calls) and the table's search
    // gives with its match.
    let mut op = [UNSET; N];
    let ghost s = subject@;
    // A search whose matches all start at the start offset runs the table
    // there; any other runs the unanchored search's native code (JF1).
    let r = if anchored || shape.start_anchored {
        let mut op_slots: Option<[usize; N]> = None;
        let r = leftmost_onepass(o, linear, built, subject, start, anchored, false, shape, opts, &mut begin, &mut m_end, &mut op_slots);
        match op_slots {
            Some(found) => op = found,
            None => if r == Some(true) {
                return Err(error(codes::ERROR_INTERNAL));
            },
        }
        r
    } else {
        leftmost_find(linear, built, subject, start, &mut begin, &mut m_end, &mut op)
    };
    let found = match r {
        Some(found) => found,
        None => return Ok(None),
    };
    let ghost to = if !found {
        subject@.len() as usize
    } else if f.ascii_reach is Some {
        m_end
    } else {
        begin
    };
    proof {
        if f.ascii_only && !found {
            if let Some(reach) = f.ascii_reach {
                assert(reach_stop(reach, s, to as int, to as int));
            }
        }
        lemma_seams(linear, s, start as int, to as int);
        assert forall|q: int|
            start <= q <= s.len() && (found ==> q < begin) && tries(s, start as int, anchored, f.utf, q) implies ra_end(
            linear,
            s,
            q,
        ) is None by {
            assert(seam_at(linear, s, q));
        }
    }
    if !found {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, None, false);
            }
        }
        return no_match;
    }
    // A tail `$` or `\Z` consumed the final newline: the match ends before
    // it ([`synthetic_end`]'s rule, over the table's groups).
    let end = match f.synthetic {
        Some(g) => match group_op(&op, g as usize, begin, m_end) {
            Some((s, _)) => s,
            None => m_end,
        },
        None => m_end,
    };
    proof {
        assert(vm_end(linear, s, begin as int) == Some(end as int));
    }
    let (leftchar, rightchar) = inspected(f, shape, subject, begin, m_end);
    // The start-position limits of the VM's bumpalong loop (design 4.3):
    // the leftmost match is the first attempt that would succeed.
    if limits.offset_limit != UNSET && begin > limits.offset_limit {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), false);
            }
        }
        return no_match;
    }
    if f.firstline && !anchored && past_first_line(subject, start, f.newline, begin) {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), false);
            }
        }
        return no_match;
    }
    // The CRLF advance skips the LF of a CRLF: the VM decides.
    if crlf_skipped(f, subject, start, begin) {
        return Ok(None);
    }
    proof {
        if agreement_premises(linear, pattern, s, start as int, options) {
            lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), true);
        }
    }

    // OV1: a match past the subject is refused, never written, as the VM's
    // driver refuses a slot past it. Every group below is clipped to `end`:
    // that is the engine's own rule (a tail `$` or `\Z` that consumed the
    // final newline ends the match before it), and it also keeps each group
    // inside the subject.
    if begin > subject.len() || end > subject.len() || m_end > subject.len() {
        return Err(error(codes::ERROR_INTERNAL));
    }
    // The ovector, as the VM driver fills it: pairs 0..=capture_count that
    // fit, PCRE2_UNSET for unset groups.
    let set = write_groups_op(&op, ovector, groups, begin, end, Ghost(subject@.len() as usize));
    let ov_len = ovector.len();
    proof {
        assert forall|g: int|
            0 <= g && 2 * g + 1 < ovector@.len() && g <= f.captures implies ovector@[2 * g] == vm_pair(
                linear,
                s,
                begin as int,
                g,
            ).0 && ovector@[2 * g + 1] == vm_pair(linear, s, begin as int, g).1 by {
            assert(g < groups) by {
                assert(2 * g + 1 < ovector@.len() == ov_len);
            }
            assert(op_group(op, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g));
            assert(vm_end(linear, s, begin as int) == Some(end as int));
            assert(written_op(op, g, begin, end) == vm_pair(linear, s, begin as int, g));
        }
    }
    Ok(Some(MatchOutcome {
        status: MatchStatus::Matched,
        captures: u32::try_from(set.saturating_add(1)).map_err(|_| error(codes::ERROR_INTERNAL))?,
        mark: None,
        startchar: begin,
        leftchar,
        rightchar,
    }))
}

/// A one-pass capture search answered by the table alone, or by its native
/// code once that was made after `pcre2_jit_compile` (the JIT's entry,
/// and `pcre2_match`'s):
/// [`exec`]'s checks before the search, in its order, then the table's
/// search with no search state ([`exec_onepass`]). `Ok(None)` when the call
/// is not one this entry takes; the caller then runs the call as [`exec`]
/// does (it never means the VM here). Taken when the search is a capture
/// search (not match-only), the pattern is anchored or every match starts
/// at the subject's start, it is not `ascii_only`, and the automaton's
/// search state bound is within the heap limit: on such a call [`exec`]'s `check_cache_heap` passes without
/// measuring, so skipping the search state answers the limits as [`exec`]
/// does; `Cost::Vm` and `Cost::Heap` leave it to [`exec`], and `Cost::Scan`
/// answers here as there.
/// With `check_required`, a search whose worst case is free (`Cost::Run`)
/// first checks the required unit ([`lacks_required`]) when the rest of the
/// subject is shorter than the anchored `REQ_CU_MAX` bound.
/// [`exec_native_n`] with `route` (the table route, [`table_route`]) also
/// takes an unanchored search without the unanchored search's native code, and one
/// whose cost is `Cost::Scan`.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn exec_native(
    linear: &Linear,
    pattern: &PatternFacts,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
    check_required: bool,
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Ok(Some(o)) ==> (o.status is Matched && lin_anchored(linear, options) ==> o.startchar == start),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Ok(Some(o))
            ==> agrees(linear, pattern, subject@, start as int, options, o, final(ovector)@)),
{
    exec_native_n::<{ onepass::SLOTS }>(linear, pattern, subject, start, options, ovector, check_required, false)
}

/// [`exec_native`] for a one-pass table of at most `N` slots: a wider
/// table's call is not one it takes. The JIT's entry runs it at
/// [`onepass::SLOTS`]; a wider pattern's calls reach it through [`exec`]
/// ([`exec_wide`]), so the narrow entry's code is as it was.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn exec_native_n<const N: usize>(
    linear: &Linear,
    pattern: &PatternFacts,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
    check_required: bool,
    route: bool,
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        N <= onepass::WIDE,
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Ok(Some(o)) ==> (o.status is Matched && lin_anchored(linear, options) ==> o.startchar == start),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Ok(Some(o))
            ==> agrees(linear, pattern, subject@, start as int, options, o, final(ovector)@)),
{
    let opts = options.options;
    cg_pcre2_syntax::units::units_len(subject);
    // (`let Some(built) = linear.usable(options, pattern, false) else`.)
    let built = match linear.usable(options, pattern, false) {
        Some(b) => b,
        None => return Ok(None),
    };
    let f = &linear.facts;
    let shape = shape_of(built, Ghost(linear));
    // The entry takes only a search whose matches all start at the start
    // offset, or one the unanchored search's native code answers (JF1), on
    // a pattern that is not ASCII-only. Those are facts of the
    // pattern and the call, so any other call goes to `exec` here, before
    // the checks below that `exec` would repeat: on an unanchored
    // pattern's misses, as GNU grep makes one per line, they cost a call
    // about 100 instructions. A search that wants group 0 alone is the
    // match-only search's (below), which the entry does not take either.
    let anchored = f.anchored || opts & ANCHORED != 0;
    // (`usize::try_from(f.captures)`: a `u32` always fits.)
    let groups = (f.captures as usize).saturating_add(1);
    // Only group 0 is wanted: the ovector has one pair, or the pattern no
    // groups. When every group is set in every match the capture count is
    // known, so the match-only search (the lazy DFA, forward and reverse)
    // gives everything and the capture engine is skipped. A synthetic
    // group needs the capture engine for its start.
    let match_only = shape.every_group_set && f.synthetic.is_none() && (ovector.len() < 4 || groups == 1);
    let finds = !(anchored || shape.start_anchored);
    // The table route ([`table_route`]) also takes an unanchored search
    // without that code: [`leftmost_find`] then tries the table at each
    // position of a short rest. No call [`exec_n`] sends to the VM
    // ([`Linear::dollar_to_vm`]) gets here: the entry's kind
    // ([`Linear::entry_kind`]) and the route ([`table_route`]) turn it
    // away, and [`exec_wide`] asks before it calls this (#1582).
    if f.ascii_only || (finds && !route && !linear.entry_finds()) || match_only {
        return Ok(None);
    }
    // Under MATCH_INVALID_UTF the subject may be invalid, and is not
    // checked ([`Facts::invalid_utf`]).
    if f.utf && !f.invalid_utf && opts & NO_UTF_CHECK == 0 {
        check_utf(subject, start, pattern.max_lookbehind)?;
    }
    // A start offset on a continuation unit (only an unchecked subject has
    // one) is where the VM lets a unit dot take it, and a unit dot entered
    // at a match start does not (`lower.rs`, `dot_entries`).
    if shape.unit_starts && is_continuation_at(subject, start) {
        return Ok(None);
    }

    let limits = &options.limits;
    // The linear engine has no depth.
    let budget = Budget::new(
        lowest(limits.match_limit, pattern.match_limit),
        0,
        lowest(limits.heap_limit, pattern.heap_limit),
    );
    let no_match = Ok(Some(MatchOutcome {
        status: MatchStatus::NoMatch,
        captures: 0,
        mark: None,
        startchar: 0,
        leftchar: 0,
        rightchar: 0,
    }));

    // The search's worst case answers to the limits before it runs (#371):
    // its time to the match limit, per position as upstream counts, and
    // the PikeVM's search state to the heap limit, from the states counted
    // when the automaton was built. What depends on the automaton
    // alone was computed then too ([`cost_in`]).
    // At most `isize::MAX + 1` (`units::units_len`): no saturation needed.
    let positions = subject.len() - start + 1;
    let cost = cost_in(shape, match_only, positions, &budget);
    // The unanchored search runs where its worst case is free, as the
    // start-position tries do (`leftmost`).
    if finds && !matches!(cost, Cost::Run) && !(route && matches!(cost, Cost::Scan)) {
        return Ok(None);
    }

    match cost {
        // The required unit's check, where the profile of `pcre2_match`'s
        // calls kept it (`check_required`, `engine::exec_in`), on a rest
        // shorter than the anchored `REQ_CU_MAX` bound, as
        // `Gate::check_required` makes it: past that, the walk, which
        // stops where the subject stops extending a match, costs less than
        // a scan of the whole rest.
        Cost::Run => {
            if check_required && subject.len() - start < crate::driver::req_cu_max::<u8>() && lacks_required(
                linear,
                Ghost(pattern),
                subject,
                start,
                Ghost(options),
            ) {
                return no_match;
            }
        },
        Cost::Vm => return Ok(None),
        // The search state a search starts with already past the limit is
        // the error the check after the search gives (and upstream's,
        // which checks the heap first); otherwise the VM's heap
        // accounting, upstream's frames, decides.
        Cost::Heap => return Ok(None),
        // A large automaton searches only a subject that has the required
        // unit, as the VM's start-of-match check would let it.
        Cost::Scan => {
            if lacks_required(linear, Ghost(pattern), subject, start, Ghost(options)) {
                return no_match;
            }
        },
    }

    if match_only || shape.bound > budget.heap_limit_bytes() {
        return Ok(None);
    }
    match onepass_built(built) {
        // A table wider than `N` is a wider pattern's: [`exec`] runs its
        // entry ([`exec_wide`]).
        Some(o) => if o.slots <= N {
            exec_onepass::<N>(linear, pattern, built, o, subject, start, options, shape, ovector)
        } else {
            Ok(None)
        },
        None => Ok(None),
    }
}


/// [`Linear::route`]: the table route is off for the pattern.
const ROUTE_OFF: u32 = 1 << 31;

/// [`Linear::route`]: the table route is on for the pattern.
const ROUTE_ON: u32 = 1 << 30;

/// The route's answers (the low 16 bits) and declines (the next 14) that
/// decide it: off once 8 or more calls were turned away and they are more
/// than half the answers. Counting stops at [`ROUTE_SETTLED`] answers.
const ROUTE_DECLINES: u32 = 8;

/// The route's answers after which it stays on ([`ROUTE_DECLINES`]).
const ROUTE_SETTLED: u32 = 4096;

/// [`Linear::route`]'s answers, its low 16 bits.
const ROUTE_ANSWERS: u32 = 0xffff;

/// One decline in [`Linear::route`] (its declines are bits 16 to 29).
const ROUTE_DECLINE: u32 = 1 << 16;

/// The positions an unanchored answer of the route may try before it
/// counts as turned away ([`table_route`]): past them the table's tries
/// cost more than the meta engine's search.
const ROUTE_TRIES: usize = 32;

/// The table route's entry ([`table_route`]), for a capture search whose
/// pattern has the route open ([`Linear::flags`]): `None` when the
/// route does not answer, and the call then runs as [`exec`] runs it. Out
/// of line, so the plain entry inlines only the open test.
#[inline(never)]
#[allow(clippy::question_mark)] // Verus takes `match`, not `?`.
pub(crate) fn exec_route(
    linear: &Linear,
    pattern: &PatternFacts,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
) -> (r: Option<Result<Option<MatchOutcome>, MatchError>>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    // Another thread building it (#1258): the search below finds it so
    // too, and its caller answers as with no other thread.
    let built = match linear.usable_now(options, pattern, false) {
        Ok(Some(b)) => b,
        _ => return None,
    };
    table_route(linear, pattern, built, subject, start, options, ovector)
}

/// The table route: a capture search (an ovector of two pairs or more, or
/// an anchored one of one pair when a group may be unset) of
/// a one-pass pattern with groups, without UTF, runs the table, anchored
/// or tried at each start of a short rest ([`exec_native_n`] with
/// `route`), and takes no search state, so the pattern's meta engine is
/// not built for it ([`Built::meta`]). `None` when the route does not answer
/// the call: [`exec_n`] then runs it.
///
/// The route is decided per pattern, in [`Linear::route`]: on its first
/// call, on for a pattern with groups, without UTF, whose table builds;
/// then off once its calls are mostly turned away (a turned-away call pays
/// for the route and then for the search), as [`ROUTE_DECLINES`] counts.
/// Out of line, so the plain entry inlines only [`exec_n`]'s test of the
/// word.
#[inline(never)]
fn table_route(
    linear: &Linear,
    pattern: &PatternFacts,
    built: &Built,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
) -> (r: Option<Result<Option<MatchOutcome>, MatchError>>)
    requires
        start <= subject@.len(),
        *built == built_of(linear),
        runs_with(options.options, linear.spec_facts(), pattern.notempty || pattern.notempty_atstart),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Some(Ok(Some(o))) ==> (o.status is Matched && lin_anchored(linear, options) ==> o.startchar == start),
        r matches Some(rr) ==> (agreement_premises(linear, pattern, subject@, start as int, options) ==> (rr matches Ok(Some(o))
            ==> agrees(linear, pattern, subject@, start as int, options, o, final(ovector)@))),
{
    // A one-pair search takes the route only anchored, and not when its
    // groups are all set in every match, which the match-only search
    // answers ([`exec_n`]); one it leaves is not counted.
    let shape = shape_of(built, Ghost(linear));
    let anchored = linear.facts.anchored || options.options & ANCHORED != 0 || shape.start_anchored;
    if ovector.len() < 4 && (!anchored || shape.every_group_set && linear.facts.synthetic.is_none()) {
        return None;
    }
    if linear.route_word() & ROUTE_ON == 0 {
        let f = &linear.facts;
        // A pattern whose unanchored calls go to the VM
        // ([`Linear::dollar_to_vm`]) leaves them there: the route is off
        // for it.
        // A pattern whose groups come from the match's span (`brackets`,
        // CAP) answers its capture searches with the match-only search,
        // cheaper than the table's: the route leaves it there, and its
        // table waits for the window as before.
        let on = !f.utf && f.captures > 0 && !linear.dollar_to_vm(0)
            && !shape_of(built, Ghost(linear)).span_groups && matches!(built_table(linear, built, true), Some(Some(_)));
        linear.route_decide(on);
        if !on {
            return None;
        }
    }
    let r = exec_native_n::<{ onepass::SLOTS }>(linear, pattern, subject, start, options, ovector, false, true);
    match r {
        Ok(None) => {
            linear.route_note(false);
            None
        },
        r => {
            // An answer whose tries ran over [`ROUTE_TRIES`] positions or
            // more cost more than the meta engine's search would have: it
            // counts as turned away. A miss tried every position of the
            // rest only when unanchored and not answered by the required
            // unit's check, which [`exec_native_n`] makes under
            // `Cost::Scan` before any try; an anchored one tried the start
            // alone.
            let tried = match &r {
                Ok(Some(o)) => if matches!(o.status, MatchStatus::Matched) {
                    o.startchar
                } else if linear.facts.anchored || options.options & ANCHORED != 0 || shape_of(
                    built,
                    Ghost(linear),
                ).start_anchored || scan_miss(linear, pattern, built, subject, start, options) {
                    start
                } else {
                    subject.len()
                },
                _ => start,
            };
            linear.route_note(tried.saturating_sub(start) < ROUTE_TRIES);
            Some(r)
        },
    }
}

/// Whether [`exec_native_n`]'s miss on the route was the required unit's
/// check, made before any try: the search's cost is `Cost::Scan` (the
/// route's searches are capture searches, never match-only) and the rest
/// lacks the unit. Called on a miss only, so the check's scan is paid
/// again only where the route's search paid it.
fn scan_miss(
    linear: &Linear,
    pattern: &PatternFacts,
    built: &Built,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
) -> (r: bool)
    requires
        start <= subject@.len(),
        *built == built_of(linear),
        runs_with(options.options, linear.spec_facts(), pattern.notempty || pattern.notempty_atstart),
{
    cg_pcre2_syntax::units::units_len(subject);
    let limits = &options.limits;
    let budget = Budget::new(
        lowest(limits.match_limit, pattern.match_limit),
        0,
        lowest(limits.heap_limit, pattern.heap_limit),
    );
    // (`matches!` takes no `Ghost` argument: Verus does not rewrite it.)
    // At most `isize::MAX + 1` positions (`units::units_len`).
    let cost = cost_in(shape_of(built, Ghost(linear)), false, subject.len() - start + 1, &budget);
    matches!(cost, Cost::Scan) && lacks_required(linear, Ghost(pattern), subject, start, Ghost(options))
}

/// (`ERROR_NOMATCH`, or the pairs set, 0 when they do not all fit), the
/// match's start and the inspected span.
pub(crate) open spec fn fast_outcome(fo: FastOut) -> MatchOutcome {
    MatchOutcome {
        status: if fo.rc == codes::ERROR_NOMATCH { MatchStatus::NoMatch } else { MatchStatus::Matched },
        captures: 0,
        mark: None,
        startchar: fo.start,
        leftchar: fo.left,
        rightchar: fo.right,
    }
}

/// [`exec_native`] for a call the fast route takes (`Linear::native_entry`
/// 5, its word with [`FAST`]): a pattern whose unanchored search's
/// native code (JF1) answers it, with only the checks that depend on the
/// call, in [`exec_native`]'s order, and the ovector written as the C API
/// records it. The call has no option but `PCRE2_NO_UTF_CHECK` and no
/// offset limit, and the pattern is not anchored, FIRSTLINE, UTF or
/// ASCII-only and has no synthetic group (the kind's facts, checked again
/// here), so of [`exec_onepass`]'s steps only the unanchored search and the
/// group writes arise. The required unit's check, which [`exec_native`]
/// makes on a short rest, and a cost other than `Cost::Run` send that call
/// to the full path and leave the route on, as [`fast_anchored`] does: they
/// are the call's (its context's limits, its subject), not the pattern's.
/// A search the native code gives back turns the route off for the pattern
/// ([`Linear::fast_off`]): that call has paid a native run. A pattern with
/// no groups (kind 7) takes [`fast_dense`] instead.
// (`match` for `?`: the verified code is written in the forms Verus specifies.)
#[allow(clippy::question_mark)]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn fast_find<U: CodeUnit>(
    linear: &Linear,
    pattern: &PatternFacts,
    prefilter: &LinearPrefilter<'_, U>,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
    check_required: bool,
) -> (r: Option<FastOut>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Some(fo) ==> fo.rc == codes::ERROR_NOMATCH || fo.rc >= 0,
        r matches Some(fo) ==> fo.start <= subject@.len(),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Some(fo) ==> agrees(
            linear,
            pattern,
            subject@,
            start as int,
            options,
            fast_outcome(fo),
            final(ovector)@,
        )),
{
    let opts = options.options;
    let limits = &options.limits;
    cg_pcre2_syntax::units::units_len(subject);
    if opts & !NO_UTF_CHECK != 0 || limits.offset_limit != UNSET {
        return None;
    }
    let built = match linear.usable(options, pattern, false) {
        Some(b) => b,
        None => return None,
    };
    let f = &linear.facts;
    let shape = shape_of(built, Ghost(linear));
    let groups = (f.captures as usize).saturating_add(1);
    let match_only = shape.every_group_set && f.synthetic.is_none() && (ovector.len() < 4 || groups == 1);
    if f.ascii_only || f.utf || f.firstline || shape.unit_starts {
        return None;
    }
    if match_only {
        return fast_dense(linear, pattern, prefilter, built, shape, subject, start, options, ovector);
    }
    let budget = Budget::new(
        lowest(limits.match_limit, pattern.match_limit),
        0,
        lowest(limits.heap_limit, pattern.heap_limit),
    );
    let rest = subject.len() - start;
    if f.anchored || shape.start_anchored {
        return fast_anchored(linear, pattern, built, shape, subject, start, options, ovector, check_required, &budget);
    }
    if f.synthetic.is_some() || !linear.entry_finds() {
        return None;
    }
    let cost = cost_in(shape, false, rest.saturating_add(1), &budget);
    if !matches!(cost, Cost::Run) || (check_required && rest < crate::driver::req_cu_max::<u8>()) {
        return None;
    }
    if shape.bound > budget.heap_limit_bytes() {
        return None;
    }
    proof {
        assert(NO_UTF_CHECK == 0x4000_0000u32 && ANCHORED == 0x8000_0000u32);
        assert(opts & 0x8000_0000u32 == 0) by (bit_vector)
            requires
                opts & !0x4000_0000u32 == 0;
        assert(!lin_anchored(linear, options));
    }
    let mut begin: usize = 0;
    let mut m_end: usize = 0;
    let mut op = [UNSET; onepass::SLOTS];
    let ghost s = subject@;
    let found = match leftmost_find(linear, built, subject, start, &mut begin, &mut m_end, &mut op) {
        Some(found) => found,
        None => {
            // The native code gave the search back.
            linear.fast_off();
            return None;
        },
    };
    proof {
        let to = if found { begin as int } else { s.len() as int };
        lemma_seams(linear, s, start as int, to);
        assert forall|q: int|
            start <= q <= s.len() && (found ==> q < begin) && tries(s, start as int, false, f.utf, q) implies ra_end(
            linear,
            s,
            q,
        ) is None by {
            assert(seam_at(linear, s, q));
        }
    }
    if !found {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, None, false);
            }
        }
        return Some(FastOut { rc: codes::ERROR_NOMATCH, start: 0, left: 0, right: 0 });
    }
    // The CRLF advance skips the LF of a CRLF: the VM decides.
    if crlf_skipped(f, subject, start, begin) {
        return None;
    }
    proof {
        assert(vm_end(linear, s, begin as int) == Some(m_end as int));
        if agreement_premises(linear, pattern, s, start as int, options) {
            lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), true);
        }
    }
    let (left, right) = inspected(f, shape, subject, begin, m_end);
    // The ovector, as the VM driver fills it: pairs 0..=capture_count that
    // fit, PCRE2_UNSET for unset groups; with the C API's return code, the
    // pairs up to the highest set, 0 when they do not all fit.
    let set = write_groups_op(&op, ovector, groups, begin, m_end, Ghost(subject@.len() as usize));
    let ov_len = ovector.len();
    proof {
        assert forall|g: int|
            0 <= g && 2 * g + 1 < ovector@.len() && g <= f.captures implies ovector@[2 * g] == vm_pair(
                linear,
                s,
                begin as int,
                g,
            ).0 && ovector@[2 * g + 1] == vm_pair(linear, s, begin as int, g).1 by {
            assert(g < groups) by {
                assert(2 * g + 1 < ovector@.len() == ov_len);
            }
            assert(op_group(op, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g));
            assert(written_op(op, g, begin, m_end) == vm_pair(linear, s, begin as int, g));
        }
    }
    let pairs = set.saturating_add(1);
    let rc = if pairs > ov_len / 2 || pairs > i32::MAX as usize {
        0
    } else {
        // At most i32::MAX, checked just above.
        #[allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]
        let rc = pairs as i32;
        rc
    };
    Some(FastOut { rc, start: begin, left, right })
}

/// [`fast_find`] for a pattern with no groups (`Linear::native_entry` 7,
/// #1256): [`exec`]'s dense DFA search as its group-0 search takes it
/// (`exec_n`), with the ovector written as the C API records it. The
/// pattern is not ASCII-only, UTF or FIRSTLINE, and the call has no option
/// but `PCRE2_NO_UTF_CHECK` and no offset limit ([`fast_find`]'s checks).
/// A cost other than `Cost::Run`, a search `exec_n` would not walk, and a
/// DFA not built yet go to the full path; a DFA the build refused turns
/// the route off ([`Linear::fast_off`]).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn fast_dense<U: CodeUnit>(
    linear: &Linear,
    pattern: &PatternFacts,
    prefilter: &LinearPrefilter<'_, U>,
    built: &Built,
    shape: &Shape,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
) -> (r: Option<FastOut>)
    requires
        start <= subject@.len(),
        *built == built_of(linear),
        *shape == shape_spec(linear),
        shape.unit_starts == ra_unit_starts(linear),
        runs_with(options.options, linear.spec_facts(), pattern.notempty || pattern.notempty_atstart),
        !linear.spec_facts().ascii_only,
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Some(fo) ==> fo.rc == codes::ERROR_NOMATCH || fo.rc >= 0,
        r matches Some(fo) ==> fo.start <= subject@.len(),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Some(fo) ==> agrees(
            linear,
            pattern,
            subject@,
            start as int,
            options,
            fast_outcome(fo),
            final(ovector)@,
        )),
{
    let f = &linear.facts;
    let limits = &options.limits;
    cg_pcre2_syntax::units::units_len(subject);
    if f.captures != 0 || ovector.len() < 2 || !linear.dense_route() {
        return None;
    }
    let budget = Budget::new(
        lowest(limits.match_limit, pattern.match_limit),
        0,
        lowest(limits.heap_limit, pattern.heap_limit),
    );
    let rest = subject.len() - start;
    if !matches!(cost_in(shape, true, rest + 1, &budget), Cost::Run) {
        return None;
    }
    let unanchored = !(f.anchored || shape.start_anchored);
    // Another thread building the DFA (#1258) sends the call to the full
    // path, which waits or answers without it.
    let d = match dense_now(linear, built, f, false, prefilter, false) {
        Ok(Some(d)) => d,
        Ok(None) => {
            linear.fast_off();
            return None;
        },
        Err(()) => return None,
    };
    // A short rest walks without the prefilter, which the walk would only
    // restart at.
    let short = rest <= DENSE_SHORT_REST;
    if unanchored && !(short || d.always_anchored || d.scans_fast() || walks_prefiltered(prefilter, f, false)) {
        linear.long_off();
        return None;
    }
    let pf = if short {
        None
    } else {
        prefilter.get()
    };
    match exec_dense(linear, built, pattern, pf, d, subject, start, options, shape, ovector) {
        Ok(Some(o)) => match o.status {
            MatchStatus::Matched => Some(FastOut { rc: 1, start: o.startchar, left: o.leftchar, right: o.rightchar }),
            MatchStatus::NoMatch => Some(FastOut { rc: codes::ERROR_NOMATCH, start: 0, left: 0, right: 0 }),
            MatchStatus::Partial => None,
        },
        _ => None,
    }
}

/// The facts of a program the lean routes read ([`lean_dense`],
/// [`lean_find`]), decided when the program is made
/// (`engine::Program::fast`, whose type invariant is [`fast_spec`]), so a
/// call tests them in one word rather than its pattern's facts one by one
/// (#1337).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct FastFacts {
    /// The options a call a lean route takes has none of: every option but
    /// `PCRE2_NO_UTF_CHECK`, and the facts' refused ones.
    pub(crate) refuses: u32,
    /// [`lean_dense`] may take the pattern's calls: its facts are
    /// [`plain_lean_facts`], and it has no group.
    pub(crate) dense: bool,
    /// [`lean_find`] may take the pattern's calls: its facts are
    /// [`plain_lean_facts`], it is not anchored, it has no synthetic group,
    /// and its table has [`onepass::SLOTS`] slots.
    pub(crate) find: bool,
}

/// A pattern of facts `f` that is not ASCII-only, UTF or FIRSTLINE
/// ([`fast_find`]'s facts), and not under `PCRE2_MATCH_INVALID_UTF`.
pub(crate) open spec fn plain_lean_facts(f: Facts) -> bool {
    !f.ascii_only && !f.utf && !f.firstline && !f.invalid_utf
}

/// Whether a pattern of facts `p` and linear facts `f` runs any call with
/// no option but `PCRE2_NO_UTF_CHECK` ([`Linear::takes`]) under the call's
/// own limits: it sets no match or heap limit of its own, and when it can
/// match empty it has no `(*NOTEMPTY)` item.
pub(crate) open spec fn lean_pattern(f: Facts, p: PatternFacts) -> bool {
    !(f.nullable && (p.notempty || p.notempty_atstart)) && p.match_limit is None && p.heap_limit is None
}

/// The [`FastFacts`] of a program with the linear engine `l` (none
/// without one), whose pattern has the facts `p`.
pub(crate) closed spec fn fast_spec(l: Option<Linear>, p: PatternFacts) -> FastFacts {
    match l {
        Some(l) => {
            let f = l.facts;
            let plain = plain_lean_facts(f) && lean_pattern(f, p);
            FastFacts {
                refuses: !NO_UTF_CHECK | refused(f),
                dense: plain && f.captures == 0 && f.synthetic is None,
                find: plain && f.synthetic is None && !l.wide && !f.anchored,
            }
        },
        None => FastFacts { refuses: 0, dense: false, find: false },
    }
}

/// [`fast_spec`] of a program with no linear engine.
pub(crate) fn fast_none() -> (r: FastFacts)
    ensures
        forall|p: PatternFacts| r == fast_spec(None, p),
{
    FastFacts { refuses: 0, dense: false, find: false }
}

/// [`fast_spec`] of `linear` and the pattern's facts `p`, when the
/// program is made.
pub(crate) fn fast_facts(linear: &Linear, p: &PatternFacts) -> (r: FastFacts)
    ensures
        r == fast_spec(Some(*linear), *p),
{
    proof {
        use_type_invariant(linear);
    }
    let f = &linear.facts;
    let lean = !(f.nullable && (p.notempty || p.notempty_atstart)) && p.match_limit.is_none() && p.heap_limit.is_none();
    let plain = !f.ascii_only && !f.utf && !f.firstline && !f.invalid_utf && lean;
    FastFacts {
        refuses: !NO_UTF_CHECK | linear.refuses,
        dense: plain && f.captures == 0 && f.synthetic.is_none(),
        find: plain && f.synthetic.is_none() && !linear.wide && !f.anchored,
    }
}

/// Whether a call's depth limit, or the pattern's `(*LIMIT_DEPTH=)`, is 0
/// or 1: the VM's first attempt trips it before the pattern's first item,
/// as upstream's does, so the call is the VM's ([`Linear::takes`],
/// [`lean_dense`], [`lean_find`]; #1775).
#[inline(always)]
pub(crate) fn depth_trips(options: &MatchOptions, pattern: &PatternFacts) -> bool {
    options.limits.depth_limit <= 1 || match pattern.depth_limit {
        Some(d) => d <= 1,
        None => false,
    }
}

/// [`fast_dense`] for a call on a short rest of a pattern whose program
/// decided its facts ([`FastFacts`]): the call's options, offset limit and
/// limits are tested, then the automaton and its dense DFA are read, both
/// built, and the walk runs once from the start offset, with no prefilter
/// (a rest of at most [`DENSE_SHORT_REST`] units walks without it, as in
/// [`fast_dense`]). It answers as [`fast_dense`] does; `None` sends the
/// call to [`fast_find`], which answers every call this does not: a long
/// rest, a cost other than `Cost::Run`, a DFA not built yet, a start in a
/// run of units the walk gives back ([`dense::Found::Restart`]), and a
/// match the CRLF advance skips.
// (`match` for `?`: the verified code is written in the forms Verus specifies.)
#[allow(clippy::question_mark)]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn lean_dense(
    linear: &Linear,
    pattern: &PatternFacts,
    fast: FastFacts,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
) -> (r: Option<FastOut>)
    requires
        start <= subject@.len(),
        fast == fast_spec(Some(*linear), *pattern),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Some(fo) ==> fo.rc == codes::ERROR_NOMATCH || fo.rc >= 0,
        r matches Some(fo) ==> fo.start <= subject@.len(),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Some(fo) ==> agrees(
            linear,
            pattern,
            subject@,
            start as int,
            options,
            fast_outcome(fo),
            final(ovector)@,
        )),
{
    let opts = options.options;
    let limits = &options.limits;
    cg_pcre2_syntax::units::units_len(subject);
    let rest = subject.len() - start;
    if !fast.dense || opts & fast.refuses != 0 || limits.offset_limit != UNSET || limits.match_limit == 0
        || depth_trips(options, pattern) || rest > DENSE_SHORT_REST || ovector.len() < 2 {
        return None;
    }
    proof {
        use_type_invariant(linear);
        lemma_or_clear(opts, !NO_UTF_CHECK, refused(linear.facts));
        lemma_runs_with(opts, linear.facts, pattern.notempty || pattern.notempty_atstart);
        assert(NO_UTF_CHECK == 0x4000_0000u32 && ANCHORED == 0x8000_0000u32);
        assert(opts & 0x8000_0000u32 == 0) by (bit_vector)
            requires
                opts & !0x4000_0000u32 == 0;
    }
    let built = match linear.built() {
        Some(b) => b,
        None => return None,
    };
    let shape = shape_of(built, Ghost(linear));
    if shape.unit_starts || !shape.every_group_set {
        return None;
    }
    // A heap limit below the lowering's `Hir` sends the call to the VM, as
    // [`Linear::takes`] does, built or not (#2070): every test above sends
    // the call on too, so testing it here, next to the cost's use of the
    // limit, answers the same (#2235). `fast.dense` rules out a
    // `(*LIMIT_HEAP=)` of the pattern's.
    if limits.heap_limit < linear.lower_kib {
        return None;
    }
    let budget = Budget::new(limits.match_limit, 0, limits.heap_limit);
    if !matches!(cost_in(shape, true, rest + 1, &budget), Cost::Run) {
        return None;
    }
    // Only a DFA already built: the build is [`fast_dense`]'s.
    let f = &linear.facts;
    let d = match dense_built(built) {
        Some(d) => d,
        None => return None,
    };
    let anchored = f.anchored;
    let ghost s = subject@;
    let (begin, m_end, tail) = match run_dense(built, d, subject, start, anchored, usize::MAX, Ghost(linear)) {
        dense::Found::Match(b, e, t) => (b, e, t),
        dense::Found::NoMatch => {
            proof {
                if agreement_premises(linear, pattern, s, start as int, options) {
                    assert forall|q: int|
                        start <= q <= s.len() && lin_tries(linear, s, start as int, options, q) implies ra_end(
                        linear,
                        s,
                        q,
                    ) is None by {
                        if anchored {
                            assert(q == start);
                        }
                    }
                    lemma_agree(linear, pattern, s, start as int, options, None, false);
                }
            }
            return Some(FastOut { rc: codes::ERROR_NOMATCH, start: 0, left: 0, right: 0 });
        },
        _ => return None,
    };
    let end = if tail && m_end > begin {
        m_end - 1
    } else {
        m_end
    };
    // The CRLF advance skips the LF of a CRLF: the VM decides.
    if crlf_skipped(f, subject, start, begin) {
        return None;
    }
    proof {
        if agreement_premises(linear, pattern, s, start as int, options) {
            lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), true);
        }
    }
    // [`inspected`] for a pattern that is not UTF.
    let left = if shape.peeks_back && begin > 0 {
        begin - 1
    } else {
        begin
    };
    let right = if shape.peeks_ahead && m_end < subject.len() {
        m_end + 1
    } else {
        m_end
    };
    let ghost before = ovector@;
    write_pair(ovector, 0, [begin, end]);
    proof {
        lemma_pair_written(before, before, ovector@, 0, [begin, end]@, subject@.len() as int);
        assert forall|g: int|
            0 <= g && 2 * g + 1 < ovector@.len() && g <= f.captures implies ovector@[2 * g] == vm_pair(
                linear,
                s,
                begin as int,
                g,
            ).0 && ovector@[2 * g + 1] == vm_pair(linear, s, begin as int, g).1 by {
            assert(g == 0);
        }
    }
    Some(FastOut { rc: 1, start: begin, left, right })
}

/// [`fast_find`]'s unanchored search (kind 5) for a call of a pattern whose
/// program decided its facts ([`FastFacts::find`]): the call's options,
/// offset limit and limits are tested, then the automaton's shape, and the
/// unanchored search's native code (JF1) runs, as in [`fast_find`], whose
/// answer this is. `None` sends the call to [`fast_find`], which answers
/// every call this does not: a match-only search, one whose matches all
/// start at the start offset, a cost other than `Cost::Run`, a search the
/// native code gives back, and a match the CRLF advance skips.
// (`match` for `?`: the verified code is written in the forms Verus specifies.)
#[allow(clippy::question_mark)]
#[inline(always)]
pub(crate) fn lean_find(
    linear: &Linear,
    pattern: &PatternFacts,
    fast: FastFacts,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
) -> (r: Option<FastOut>)
    requires
        start <= subject@.len(),
        fast == fast_spec(Some(*linear), *pattern),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Some(fo) ==> fo.rc == codes::ERROR_NOMATCH || fo.rc >= 0,
        r matches Some(fo) ==> fo.start <= subject@.len(),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Some(fo) ==> agrees(
            linear,
            pattern,
            subject@,
            start as int,
            options,
            fast_outcome(fo),
            final(ovector)@,
        )),
{
    let opts = options.options;
    let limits = &options.limits;
    cg_pcre2_syntax::units::units_len(subject);
    if !fast.find || opts & fast.refuses != 0 || limits.offset_limit != UNSET || limits.match_limit == 0
        || depth_trips(options, pattern) {
        return None;
    }
    proof {
        use_type_invariant(linear);
        lemma_or_clear(opts, !NO_UTF_CHECK, refused(linear.facts));
        lemma_runs_with(opts, linear.facts, pattern.notempty || pattern.notempty_atstart);
        assert(NO_UTF_CHECK == 0x4000_0000u32 && ANCHORED == 0x8000_0000u32);
        assert(opts & 0x8000_0000u32 == 0) by (bit_vector)
            requires
                opts & !0x4000_0000u32 == 0;
    }
    let built = match linear.built() {
        Some(b) => b,
        None => return None,
    };
    let f = &linear.facts;
    let shape = shape_of(built, Ghost(linear));
    let groups = (f.captures as usize).saturating_add(1);
    // A match-only search is [`lean_dense`]'s, or [`fast_find`]'s.
    if shape.unit_starts || shape.every_group_set && f.synthetic.is_none() && (ovector.len() < 4 || groups == 1) {
        return None;
    }
    // A heap limit below the lowering's `Hir`: as in [`lean_dense`] (#2070,
    // #2235).
    if limits.heap_limit < linear.lower_kib {
        return None;
    }
    let budget = Budget::new(limits.match_limit, 0, limits.heap_limit);
    if f.anchored || shape.start_anchored {
        return None;
    }
    proof {
        assert(!lin_anchored(linear, options));
    }
    let rest = subject.len() - start;
    if !matches!(cost_in(shape, false, rest + 1, &budget), Cost::Run) || shape.bound > budget.heap_limit_bytes() {
        return None;
    }
    let mut begin: usize = 0;
    let mut m_end: usize = 0;
    let mut op = [UNSET; onepass::SLOTS];
    let ghost s = subject@;
    let found = match leftmost_find(linear, built, subject, start, &mut begin, &mut m_end, &mut op) {
        Some(found) => found,
        None => return None,
    };
    proof {
        let to = if found { begin as int } else { s.len() as int };
        lemma_seams(linear, s, start as int, to);
        assert forall|q: int|
            start <= q <= s.len() && (found ==> q < begin) && tries(s, start as int, false, f.utf, q) implies ra_end(
            linear,
            s,
            q,
        ) is None by {
            assert(seam_at(linear, s, q));
        }
    }
    if !found {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, None, false);
            }
        }
        return Some(FastOut { rc: codes::ERROR_NOMATCH, start: 0, left: 0, right: 0 });
    }
    // The CRLF advance skips the LF of a CRLF: the VM decides.
    if crlf_skipped(f, subject, start, begin) {
        return None;
    }
    proof {
        assert(vm_end(linear, s, begin as int) == Some(m_end as int));
        if agreement_premises(linear, pattern, s, start as int, options) {
            lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), true);
        }
    }
    // [`inspected`] for a pattern that is not UTF.
    let left = if shape.peeks_back && begin > 0 {
        begin - 1
    } else {
        begin
    };
    let right = if shape.peeks_ahead && m_end < subject.len() {
        m_end + 1
    } else {
        m_end
    };
    let set = write_groups_op(&op, ovector, groups, begin, m_end, Ghost(subject@.len() as usize));
    let ov_len = ovector.len();
    proof {
        assert forall|g: int|
            0 <= g && 2 * g + 1 < ovector@.len() && g <= f.captures implies ovector@[2 * g] == vm_pair(
                linear,
                s,
                begin as int,
                g,
            ).0 && ovector@[2 * g + 1] == vm_pair(linear, s, begin as int, g).1 by {
            assert(g < groups) by {
                assert(2 * g + 1 < ovector@.len() == ov_len);
            }
            assert(op_group(op, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g));
            assert(written_op(op, g, begin, m_end) == vm_pair(linear, s, begin as int, g));
        }
    }
    let pairs = set.saturating_add(1);
    let rc = if pairs > ov_len / 2 || pairs > i32::MAX as usize {
        0
    } else {
        // At most i32::MAX, checked just above.
        #[allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]
        let rc = pairs as i32;
        rc
    };
    Some(FastOut { rc, start: begin, left, right })
}

/// [`fast_find`] for a pattern whose matches all start at the start offset
/// (`Linear::native_entry` 6): [`exec_native`]'s checks that depend on the
/// call, in its order, then [`exec_onepass`]'s steps for a call with no
/// option but `PCRE2_NO_UTF_CHECK` and no offset limit, on a pattern that is
/// not FIRSTLINE: the table's search at the start offset
/// ([`leftmost_onepass`]), a synthetic group's end, and the group writes,
/// with the C API's return code. A cost of `Cost::Vm` or `Cost::Heap`
/// goes to the full path, which answers it, and leaves the route on: the
/// cost is the subject's, not the pattern's.
// `pattern` is read only by the proof and the ghost arguments, which a
// plain build erases.
// (`match` for `?`: the verified code is written in the forms Verus specifies.)
#[allow(clippy::question_mark)]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn fast_anchored(
    linear: &Linear,
    pattern: &PatternFacts,
    built: &Built,
    shape: &Shape,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
    ovector: &mut [usize],
    check_required: bool,
    budget: &Budget,
) -> (r: Option<FastOut>)
    requires
        start <= subject@.len(),
        subject@.len() <= isize::MAX,
        *built == built_of(linear),
        *shape == shape_spec(linear),
        shape_holds(linear),
        shape.unit_starts == ra_unit_starts(linear),
        runs_with(options.options, linear.spec_facts(), pattern.notempty || pattern.notempty_atstart),
        !linear.spec_facts().ascii_only,
        !linear.spec_facts().firstline,
        linear.spec_facts().anchored || shape.start_anchored,
        options.options & !NO_UTF_CHECK == 0,
        options.limits.offset_limit == UNSET,
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Some(fo) ==> fo.rc == codes::ERROR_NOMATCH || fo.rc >= 0,
        r matches Some(fo) ==> fo.start <= subject@.len(),
        agreement_premises(linear, pattern, subject@, start as int, options) ==> (r matches Some(fo) ==> agrees(
            linear,
            pattern,
            subject@,
            start as int,
            options,
            fast_outcome(fo),
            final(ovector)@,
        )),
{
    let no_match = Some(FastOut { rc: codes::ERROR_NOMATCH, start: 0, left: 0, right: 0 });
    let rest = subject.len() - start;
    match cost_in(shape, false, rest.saturating_add(1), budget) {
        Cost::Run => {
            if check_required && rest < crate::driver::req_cu_max::<u8>() && lacks_required(
                linear,
                Ghost(pattern),
                subject,
                start,
                Ghost(options),
            ) {
                return no_match;
            }
        },
        Cost::Scan => {
            if lacks_required(linear, Ghost(pattern), subject, start, Ghost(options)) {
                return no_match;
            }
        },
        Cost::Vm | Cost::Heap => return None,
    }
    if shape.bound > budget.heap_limit_bytes() {
        return None;
    }
    let o = match onepass_built(built) {
        Some(o) => o,
        None => return None,
    };
    if o.slots > onepass::SLOTS {
        return None;
    }
    let f = &linear.facts;
    let opts = options.options;
    let anchored = f.anchored;
    proof {
        assert(NO_UTF_CHECK == 0x4000_0000u32 && ANCHORED == 0x8000_0000u32);
        assert(opts & 0x8000_0000u32 == 0) by (bit_vector)
            requires
                opts & !0x4000_0000u32 == 0;
    }
    let mut begin: usize = 0;
    let mut m_end: usize = 0;
    let mut op_slots: Option<[usize; onepass::SLOTS]> = None;
    let ghost s = subject@;
    let found = match leftmost_onepass(o, linear, built, subject, start, anchored, false, shape, opts, &mut begin, &mut m_end, &mut op_slots) {
        Some(found) => found,
        None => return None,
    };
    let ghost to = if !found {
        subject@.len() as usize
    } else {
        begin
    };
    proof {
        lemma_seams(linear, s, start as int, to as int);
        assert forall|q: int|
            start <= q <= s.len() && (found ==> q < begin) && tries(s, start as int, anchored, f.utf, q) implies ra_end(
            linear,
            s,
            q,
        ) is None by {
            assert(seam_at(linear, s, q));
        }
    }
    if !found {
        proof {
            if agreement_premises(linear, pattern, s, start as int, options) {
                lemma_agree(linear, pattern, s, start as int, options, None, false);
            }
        }
        return no_match;
    }
    let op = match op_slots {
        Some(op) => op,
        None => return None,
    };
    // A tail `$` or `\Z` consumed the final newline: the match ends before
    // it ([`synthetic_end`]'s rule, over the table's groups).
    let end = match f.synthetic {
        Some(g) => match group_op(&op, g as usize, begin, m_end) {
            Some((s, _)) => s,
            None => m_end,
        },
        None => m_end,
    };
    // The CRLF advance skips the LF of a CRLF: the VM decides.
    if crlf_skipped(f, subject, start, begin) {
        return None;
    }
    proof {
        assert(vm_end(linear, s, begin as int) == Some(end as int));
        if agreement_premises(linear, pattern, s, start as int, options) {
            lemma_agree(linear, pattern, s, start as int, options, Some(begin as int), true);
        }
    }
    if end > subject.len() {
        return None;
    }
    let (left, right) = inspected(f, shape, subject, begin, m_end);
    let groups = (f.captures as usize).saturating_add(1);
    let set = write_groups_op(&op, ovector, groups, begin, end, Ghost(subject@.len() as usize));
    let ov_len = ovector.len();
    proof {
        assert forall|g: int|
            0 <= g && 2 * g + 1 < ovector@.len() && g <= f.captures implies ovector@[2 * g] == vm_pair(
                linear,
                s,
                begin as int,
                g,
            ).0 && ovector@[2 * g + 1] == vm_pair(linear, s, begin as int, g).1 by {
            assert(g < groups) by {
                assert(2 * g + 1 < ovector@.len() == ov_len);
            }
            assert(op_group(op, begin as int, m_end as int, g) == ra_group(linear, s, begin as int, g));
            assert(vm_end(linear, s, begin as int) == Some(end as int));
            assert(written_op(op, g, begin, end) == vm_pair(linear, s, begin as int, g));
        }
    }
    let pairs = set.saturating_add(1);
    let rc = if pairs > ov_len / 2 || pairs > i32::MAX as usize {
        0
    } else {
        // At most i32::MAX, checked just above.
        #[allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]
        let rc = pairs as i32;
        rc
    };
    Some(FastOut { rc, start: begin, left, right })
}

/// `find_either(rest, a, b).is_none()`: neither `a` nor `b` is in `rest`.
/// (`find_either`'s 8-bit path, whose `memchr` contracts, S-s3-6, say
/// where the units are not.)
#[inline(always)]
fn absent(rest: &[u8], a: u8, b: u8) -> (r: bool)
    ensures
        r ==> forall|k: int| 0 <= k < rest@.len() ==> rest@[k] != a && rest@[k] != b,
{
    if a == b {
        crate::driver::memchr1(a, rest).is_none()
    } else {
        crate::driver::memchr2(a, b, rest).is_none()
    }
}

/// Neither the required unit nor its other case is in the subject from
/// `start`: no attempt from there matches (the unit is on every path of
/// the VM's program, which `req_check` confirmed), so the VM's search
/// reports no match, as its own required-unit check finds before its first
/// attempt. [`exec`] and [`exec_native`] then report
/// that without searching, after the checks that send a call elsewhere,
/// so the call reports what the search would have.
#[inline(always)]
fn lacks_required(
    linear: &Linear,
    Ghost(pattern): Ghost<&PatternFacts>,
    subject: &[u8],
    start: usize,
    Ghost(options): Ghost<&MatchOptions>,
) -> (r: bool)
    requires
        start <= subject@.len(),
        runs_with(options.options, linear.spec_facts(), pattern.notempty || pattern.notempty_atstart),
    ensures
        r ==> required_absent(linear, subject@, start as int),
        r && agreement_premises(linear, pattern, subject@, start as int, options) ==> vm_fails(
            linear,
            pattern,
            subject@,
            start as int,
            options,
        ),
{
    let (a, b) = match linear.required {
        Some(pair) => pair,
        None => return false,
    };
    let rest = match suffix(subject, start) {
        Some(r) => r,
        None => &[],
    };
    let lacks = absent(rest, a, b);
    proof {
        if lacks {
            assert(required_absent(linear, subject@, start as int)) by {
                assert forall|k: int| start <= k < subject@.len() implies #[trigger] subject@[k] != a && subject@[k] != b by {
                    assert(rest@[k - start] == subject@[k]);
                }
            }
            if agreement_premises(linear, pattern, subject@, start as int, options) {
                use_type_invariant(linear);
                assert forall|q: int| start <= q <= subject@.len() implies ra_end(linear, subject@, q) is None by {
                    if ra_end(linear, subject@, q) is Some {
                        let m = linear.spec_req_path()->Some_0;
                        let e = vm_end(linear, subject@, q)->Some_0;
                        assert(on_path(m, subject@, q, e));
                        let k = choose|k: int| q <= k < e && k < subject@.len() && (subject@[k] == a || subject@[k] == b);
                        assert(rest@[k - start] == subject@[k]);
                    }
                }
                lemma_agree(linear, pattern, subject@, start as int, options, None, false);
            }
        }
    }
    lacks
}

/// [`lacks_required`] for a call the C API asks before the one-pass entry
/// or the fast route (`engine::gate_rejects`), where they would make it:
/// `None` when the check does not apply (no unit, a UTF pattern, options
/// or a pattern the engine refuses, a heap limit below the default, or a
/// rest of upstream's anchored `REQ_CU_MAX` bound or more), else whether
/// the rest lacks the unit, which is then no match.
pub(crate) fn required_lacks(
    linear: &Linear,
    pattern: &PatternFacts,
    subject: &[u8],
    start: usize,
    options: &MatchOptions,
) -> (r: Option<bool>)
    requires
        start <= subject@.len(),
    ensures
        r == Some(true) ==> required_absent(linear, subject@, start as int),
        r == Some(true) && agreement_premises(linear, pattern, subject@, start as int, options) ==> vm_fails(
            linear,
            pattern,
            subject@,
            start as int,
            options,
        ),
{
    if linear.required.is_none() || linear.facts.utf || options.limits.heap_limit < defaults::HEAP_LIMIT
        || subject.len() - start >= crate::driver::req_cu_max::<u8>() || !linear.takes(options, pattern) {
        return None;
    }
    Some(lacks_required(linear, Ghost(pattern), subject, start, Ghost(options)))
}

/// Where the match ends when a tail `$` or `\Z` consumed the final
/// newline: the start of synthetic group `g`, or `m_end` when it is unset.
#[inline(never)]
fn synthetic_end<const N: usize>(slot: &Slot, op: &Option<[usize; N]>, g: u32, begin: usize, m_end: usize) -> (r: usize)
    ensures
        r as int == match last_group(slot, *op, begin as int, m_end as int, g as int) {
            Some(span) => span.0,
            None => m_end as int,
        },
{
    // (`usize::try_from(g)`: a `u32` always fits.)
    match group_of(slot, op, g as usize, begin, m_end) {
        Some((s, _)) => s,
        None => m_end,
    }
}

/// The end of the character whose first unit is before `at`: the first
/// position at or after `at` that is not a continuation unit. Out of line,
/// as the two paths below: they run only for some patterns, and inlined
/// they cost the search path registers.
#[inline(never)]
fn char_end(subject: &[u8], at: usize) -> (r: usize)
    requires
        at <= subject@.len(),
        subject@.len() <= isize::MAX,
    ensures
        at <= r <= subject@.len(),
{
    let mut i = at;
    while is_continuation_at(subject, i)
        invariant
            at <= i <= subject@.len(),
            subject@.len() <= isize::MAX,
        decreases subject@.len() - i,
    {
        i += 1;
    }
    i
}

/// `PCRE2_FIRSTLINE`: a match starting at `begin` starts past the first
/// newline at or after `start`.
#[inline(never)]
fn past_first_line(subject: &[u8], start: usize, newline: u8, begin: usize) -> (r: bool)
    requires
        start <= subject@.len(),
    ensures
        r == newline_between(subject@, start as int, begin as int, newline),
{
    let rest = match suffix(subject, start) {
        Some(r) => r,
        None => &[],
    };
    // (A let chain over `rest.iter().position(|&b| b == newline)`.)
    let mut nl: usize = 0;
    while nl < rest.len() && rest[nl] != newline
        invariant
            rest@ == subject@.subrange(start as int, subject@.len() as int),
            nl <= rest@.len(),
            forall|j: int| 0 <= j < nl ==> rest@[j] != newline,
        decreases rest@.len() - nl,
    {
        nl += 1;
    }
    proof {
        if nl < rest@.len() {
            assert(subject@[start + nl] == newline);
            if begin > start + nl {
                assert(newline_between(subject@, start as int, begin as int, newline));
            } else {
                assert forall|k: int| start <= k < begin && k < subject@.len() implies subject@[k] != newline by {
                    assert(rest@[k - start] == subject@[k]);
                }
            }
        } else {
            assert forall|k: int| start <= k < begin && k < subject@.len() implies subject@[k] != newline by {
                assert(rest@[k - start] == subject@[k]);
            }
        }
    }
    nl < rest.len() && begin > start.saturating_add(nl)
}

/// The pair [`write_groups`] writes for group `g` of the slot's last capture
/// search: the match for group 0, a span clipped to `end`, or unset.
spec fn written<const N: usize>(slot: &Slot, op: &Option<[usize; N]>, g: int, begin: usize, end: usize) -> (int, int) {
    match last_group(slot, *op, begin as int, end as int, g) {
        None => (UNSET as int, UNSET as int),
        Some(span) => if g == 0 {
            (begin as int, end as int)
        } else {
            (
                if span.0 < end {
                    span.0
                } else {
                    end as int
                },
                if span.1 < end {
                    span.1
                } else {
                    end as int
                },
            )
        },
    }
}

/// The ovector after a capture search, as the VM driver fills it: pair 0
/// is the match (`begin`, `end`), every other group its span clipped to
/// `end` or `PCRE2_UNSET` twice, for each of the `groups` pairs that fits.
/// Returns the highest group that is set.
#[inline(never)]
fn write_groups<const N: usize>(slot: &Slot, op: &Option<[usize; N]>, ovector: &mut [usize], groups: usize, begin: usize, end: usize, Ghost(len): Ghost<usize>) -> (r:
    usize)
    requires
        begin <= len,
        end <= len,
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, len as int),
        final(ovector)@.len() <= usize::MAX,
        final(ovector)@.len() == old(ovector)@.len(),
        forall|h: int|
            0 <= h < groups && 2 * h + 1 < final(ovector)@.len() ==> final(ovector)@[2 * h] == written(slot, op, h, begin, end).0
                && final(ovector)@[2 * h + 1] == written(slot, op, h, begin, end).1,
{
    // The one-pass table's groups are written as the one-pass entry writes
    // them (`exec_onepass`), by the same function.
    // Read for the proof: no pair at or past `usize::MAX / 2` fits.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    let fits = ovector.len();
    if let Some(s) = op {
        let set = write_groups_op(s, ovector, groups, begin, end, Ghost(len));
        proof {
            assert(ovector@.len() == fits);
            assert forall|h: int|
                0 <= h < groups && 2 * h + 1 < ovector@.len() implies ovector@[2 * h] == written(slot, op, h, begin, end).0
                    && ovector@[2 * h + 1] == written(slot, op, h, begin, end).1 by {
                assert(written(slot, op, h, begin, end) == written_op(*s, h, begin, end));
            }
        }
        return set;
    }
    let mut set = 0usize;
    // (A `for g in 0..groups` loop.)
    let mut g: usize = 0;
    while g < groups
        invariant
            begin <= len,
            end <= len,
            crate::driver::ov_within(old(ovector)@, ovector@, len as int),
            ovector@.len() == old(ovector)@.len(),
            g <= groups,
            fits == ovector@.len(),
            forall|h: int|
                0 <= h < g && 2 * h + 1 < ovector@.len() ==> ovector@[2 * h] == written(slot, op, h, begin, end).0
                    && ovector@[2 * h + 1] == written(slot, op, h, begin, end).1,
        ensures
            forall|h: int|
                0 <= h < groups && 2 * h + 1 < ovector@.len() ==> ovector@[2 * h] == written(slot, op, h, begin, end).0
                    && ovector@[2 * h + 1] == written(slot, op, h, begin, end).1,
        decreases groups - g,
    {
        let pair = match group_of(slot, op, g, begin, end) {
            Some(_) if g == 0 => [begin, end],
            Some((s, e)) => {
                set = g;
                [s.min(end), e.min(end)]
            },
            None => [UNSET, UNSET],
        };
        let ghost before = ovector@;
        // Past `usize::MAX / 2` no pair fits, so none is written.
        let at = match g.checked_mul(2) {
            Some(a) => a,
            None => {
                proof {
                    assert forall|h: int|
                        0 <= h < groups && 2 * h + 1 < ovector@.len() implies ovector@[2 * h] == written(slot, op, h, begin, end).0
                            && ovector@[2 * h + 1] == written(slot, op, h, begin, end).1 by {
                        if h >= g {
                            assert(2 * h + 1 > usize::MAX);
                        }
                    }
                }
                break
            },
        };
        write_pair(ovector, at, pair);
        proof {
            lemma_pair_written(old(ovector)@, before, ovector@, at as int, pair@, len as int);
            assert(pair[0] as int == written(slot, op, g as int, begin, end).0 && pair[1] as int == written(slot, op, g as int, begin, end).1);
            assert forall|h: int| 0 <= h <= g && 2 * h + 1 < ovector@.len() implies ovector@[2 * h] == written(slot, op, h, begin, end).0
                && ovector@[2 * h + 1] == written(slot, op, h, begin, end).1 by {
                if h < g {
                    assert(ovector@[2 * h] == before[2 * h] && ovector@[2 * h + 1] == before[2 * h + 1]);
                }
            }
        }
        g += 1;
    }
    set
}

/// [`written`] for the one-pass table's `slots`: group `g`'s pair, clipped
/// to `end`.
spec fn written_op<const N: usize>(slots: [usize; N], g: int, begin: usize, end: usize) -> (int, int) {
    match op_group(slots, begin as int, end as int, g) {
        None => (UNSET as int, UNSET as int),
        Some(span) => if g == 0 {
            (begin as int, end as int)
        } else {
            (
                if span.0 < end {
                    span.0
                } else {
                    end as int
                },
                if span.1 < end {
                    span.1
                } else {
                    end as int
                },
            )
        },
    }
}

/// Group `g`'s span in the one-pass table's `slots` for the match
/// `begin..end` ([`op_group`]).
#[inline(always)]
fn group_op<const N: usize>(slots: &[usize; N], g: usize, begin: usize, end: usize) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some(span) ==> op_group(*slots, begin as int, end as int, g as int) == Some((span.0 as int, span.1 as int)),
        r is None ==> op_group(*slots, begin as int, end as int, g as int) is None,
{
    if g == 0 {
        return Some((begin, end));
    }
    if g > N / 2 {
        return None;
    }
    let (a, b) = (slots[2 * (g - 1)], slots[2 * (g - 1) + 1]);
    if a == UNSET || b == UNSET {
        None
    } else {
        Some((a, b))
    }
}

/// [`write_groups`] from the one-pass table's `slots`, with no search
/// state: the ovector as the VM driver fills it for the match `begin..end`.
/// Returns the highest group that is set. On a prover of its own: the
/// module's context took its loop past the rlimit (#1276).
#[verifier::spinoff_prover]
#[inline(never)]
fn write_groups_op<const N: usize>(slots: &[usize; N], ovector: &mut [usize], groups: usize, begin: usize, end: usize, Ghost(len): Ghost<usize>) -> (r: usize)
    requires
        begin <= len,
        end <= len,
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, len as int),
        final(ovector)@.len() == old(ovector)@.len(),
        forall|h: int|
            0 <= h < groups && 2 * h + 1 < final(ovector)@.len() ==> final(ovector)@[2 * h] == written_op(*slots, h, begin, end).0
                && final(ovector)@[2 * h + 1] == written_op(*slots, h, begin, end).1,
{
    let mut set = 0usize;
    // Read for the proof: no pair at or past `usize::MAX / 2` fits.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    let fits = ovector.len();
    let mut g: usize = 0;
    while g < groups
        invariant
            begin <= len,
            end <= len,
            fits == ovector@.len(),
            crate::driver::ov_within(old(ovector)@, ovector@, len as int),
            ovector@.len() == old(ovector)@.len(),
            g <= groups,
            forall|h: int|
                0 <= h < g && 2 * h + 1 < ovector@.len() ==> ovector@[2 * h] == written_op(*slots, h, begin, end).0
                    && ovector@[2 * h + 1] == written_op(*slots, h, begin, end).1,
        ensures
            forall|h: int|
                0 <= h < groups && 2 * h + 1 < ovector@.len() ==> ovector@[2 * h] == written_op(*slots, h, begin, end).0
                    && ovector@[2 * h + 1] == written_op(*slots, h, begin, end).1,
        decreases groups - g,
    {
        let pair = match group_op(slots, g, begin, end) {
            Some(_) if g == 0 => [begin, end],
            Some((s, e)) => {
                set = g;
                [s.min(end), e.min(end)]
            },
            None => [UNSET, UNSET],
        };
        let ghost before = ovector@;
        // Past `usize::MAX / 2` no pair fits, so none is written.
        let at = match g.checked_mul(2) {
            Some(a) => a,
            None => {
                proof {
                    assert forall|h: int|
                        0 <= h < groups && 2 * h + 1 < ovector@.len() implies ovector@[2 * h] == written_op(*slots, h, begin, end).0
                            && ovector@[2 * h + 1] == written_op(*slots, h, begin, end).1 by {
                        if h >= g {
                            assert(2 * h + 1 > usize::MAX);
                        }
                    }
                }
                break
            },
        };
        write_pair(ovector, at, pair);
        proof {
            lemma_pair_written(old(ovector)@, before, ovector@, at as int, pair@, len as int);
            assert(pair[0] as int == written_op(*slots, g as int, begin, end).0 && pair[1] as int == written_op(*slots, g as int, begin, end).1);
            if 2 * g + 1 < ovector@.len() {
                assert(ovector@[2 * g as int] == pair[0] && ovector@[2 * g + 1] == pair[1]);
            }
            assert forall|h: int| 0 <= h <= g && 2 * h + 1 < ovector@.len() implies ovector@[2 * h] == written_op(*slots, h, begin, end).0
                && ovector@[2 * h + 1] == written_op(*slots, h, begin, end).1 by {
                if h < g {
                    assert(ovector@[2 * h] == before[2 * h] && ovector@[2 * h + 1] == before[2 * h + 1]);
                }
            }
        }
        g += 1;
    }
    set
}

/// Whether `re` was compiled for the linear engine (design 4.4): it is
/// eligible, and `CG_PCRE2_EXTRA_NO_LINEAR` was not set. Never for a 16- or
/// 32-bit pattern: the linear engine is 8-bit only (design 4.9 rule 6).
/// A fast-tier pattern tiers up first: this is its full compile's answer.
pub fn is_linear<U: crate::vm::CodeUnit>(re: &Regex<U>) -> bool {
    re.tier_up_for_tests();
    re.program().linear().is_some()
}

/// Whether a match of `re` with `options` runs on the linear engine
/// before the per-call checks of `exec` (the search's worst case, #371).
/// A fast-tier pattern tiers up first.
pub fn runs_linear<U: crate::vm::CodeUnit>(re: &Regex<U>, options: &MatchOptions) -> bool {
    re.tier_up_for_tests();
    let program = re.program();
    match program.linear() {
        Some(l) => l.accepts(options, program.facts()),
        None => false,
    }
}

/// [`take_slot`] when the match data's own states change or are searched:
/// for a pattern run twice in a row or its first search (`twice`), a new
/// state of its own (giving up the one used longest ago past
/// [`OWN_SLOTS`]); otherwise the one it keeps
/// for the pattern brought last, or `None` (the pool's). Out of line, so
/// the calls that run one pattern, or none twice, stay small.
#[cold]
#[inline(never)]
fn own_slot<'a>(built: &Built, meta: &Meta, own: &'a mut Vec<(u64, Box<Slot>)>, twice: bool, id: u64) -> Option<&'a mut Slot>
    requires
        *meta == spec_meta(*built),
{
    if twice {
        if own.len() >= OWN_SLOTS {
            own.remove(0);
        }
        own.push((id, local::new_slot(built, meta)));
    } else {
        let n = own.len();
        let mut i: usize = 0;
        while i < n && own[i].0 != id
            invariant
                i <= n == own@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if i == n {
            return None;
        }
        // The most recently used goes last.
        let e = own.remove(i);
        own.push(e);
    }
    last_slot(own)
}

/// The last of the match data's own states.
fn last_slot(own: &mut [(u64, Box<Slot>)]) -> Option<&mut Slot> {
    let n = own.len();
    if n == 0 {
        None
    } else {
        Some(&mut own[n - 1].1)
    }
}

} // verus!

/// Whether `re` is eligible for the linear engine but its PikeVM search
/// state passes [`PIKEVM_CAP`], so no automaton is built and the VM runs
/// it (#1688). A fast-tier pattern tiers up first.
#[cfg(any(test, feature = "test-util"))]
#[doc(hidden)]
pub fn pikevm_capped<U: crate::vm::CodeUnit>(re: &Regex<U>) -> bool {
    re.tier_up_for_tests();
    let Some(lin) = re.program().linear() else {
        return false;
    };
    lower::lower(&lin.ir, &lin.tables)
        .and_then(|l| nfa_counts(&l.hir))
        .is_some_and(|c| bound_terms(c.slots, c)[1] > PIKEVM_CAP)
}

#[cfg(any(test, feature = "test-util"))]
std::thread_local! {
    /// Set by [`tier_off_for_tests`]: this thread's calls never wait on
    /// the VM ([`Linear::waits`]).
    static NO_WAIT: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    /// The calls [`lean_dense`] and [`lean_find`] answered on this thread
    /// ([`note_lean`]).
    static LEAN: core::cell::Cell<[u64; 2]> = const { core::cell::Cell::new([0, 0]) };
    /// The reuse score and starts in a test build ([`window_skipped`]): per
    /// thread, so a test's windows do not follow other tests' patterns.
    static REUSE: [AtomicU32; 2] = const { [AtomicU32::new(0), AtomicU32::new(0)] };
}

/// The NFA a one-pass table is built from ([`onepass::build`]).
#[cfg(test)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TableNfa {
    /// The NFA read from the VM's program ([`vm_nodes::nodes_of`], OP1
    /// item 8).
    Program,
    /// The meta engine's NFA (`onepass::nfa_of`, S-op1-1).
    Meta,
}

#[cfg(test)]
impl Linear {
    /// The one-pass matcher's NFA read from the VM's program, as the
    /// table's build reads it ([`Linear::read_vm`]).
    pub(crate) fn vm_nfa(&self) -> Option<onepass::Read> {
        self.read_vm()
    }

    /// The NFA the one-pass table the searches built came from, as
    /// [`onepass::build`] chooses: the program's read when there is one and
    /// [`onepass::build_from`] makes a table of it, the meta engine's
    /// otherwise; `None` when the searches built no table.
    pub(crate) fn table_nfa(&self) -> Option<TableNfa> {
        self.onepass_built_slots()?;
        let from_read = self
            .vm_nfa()
            .as_ref()
            .is_some_and(|(nodes, start, classes, slots)| {
                onepass::build_from(nodes, *start, *classes, *slots, self.facts.newline).is_some()
            });
        Some(if from_read {
            TableNfa::Program
        } else {
            TableNfa::Meta
        })
    }
}

/// Turns TIER's wait off for the calling thread, for tests of what the
/// linear engine builds on a pattern's first calls.
#[cfg(any(test, feature = "test-util"))]
#[doc(hidden)]
pub fn tier_off_for_tests() {
    NO_WAIT.with(|c| c.set(true));
}

/// The calls [`lean_dense`] and [`lean_find`] answered on the calling
/// thread since the last call of this, which clears them.
#[cfg(any(test, feature = "test-util"))]
#[doc(hidden)]
pub fn lean_answers_for_tests() -> [u64; 2] {
    LEAN.with(|c| c.replace([0, 0]))
}

/// What the check counted for `re`'s lowering, in KiB
/// ([`Linear::lower_kib`]), or `None` without a linear program (#2070).
#[cfg(any(test, feature = "test-util"))]
#[doc(hidden)]
pub fn lower_kib_for_tests<U: crate::vm::CodeUnit>(re: &Regex<U>) -> Option<u32> {
    re.tier_up_for_tests();
    re.program().linear().map(|l| l.lower_kib)
}

/// `re`'s lowering with its `Hir`, as the automaton's first build makes
/// it ([`lower::lower`]), held until the result is dropped, so a test can
/// measure what it keeps (#2070).
#[cfg(any(test, feature = "test-util"))]
#[doc(hidden)]
pub fn lower_now_for_tests<U: crate::vm::CodeUnit>(re: &Regex<U>) -> Option<impl Sized> {
    re.tier_up_for_tests();
    let l = re.program().linear()?;
    lower::lower(&l.ir, &l.tables)
}

/// Sets the calling thread's reuse score and start count ([`window_skipped`]),
/// for tests under Miri, where outliving enough windows to raise the score
/// is too slow to interpret.
#[cfg(any(test, feature = "test-util"))]
#[doc(hidden)]
pub fn reuse_for_tests(score: u32, starts: u32) {
    REUSE.with(|c| {
        c[0].store(score, Ordering::Relaxed);
        c[1].store(starts, Ordering::Relaxed);
    });
}

#[cfg(any(test, feature = "test-util"))]
std::thread_local! {
    /// Set by [`cap_off_for_tests`]: the automata this thread builds have
    /// no CAP state ([`cap_new`]), so their searches take their groups
    /// from the capture path.
    static CAP_OFF_HERE: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Turns CAP off for the patterns the calling thread builds from here
/// on, for tests of the capture path's native code on patterns whose
/// groups come from the span.
#[cfg(any(test, feature = "test-util"))]
#[doc(hidden)]
pub fn cap_off_for_tests() {
    CAP_OFF_HERE.with(|c| c.set(true));
}

#[cfg(any(test, feature = "test-util"))]
impl Cache {
    /// Sets [`Cache::cap_pending`] as a call that a panic ended before its
    /// caller wrote the groups would leave it.
    pub(crate) fn cap_mark_for_tests(&mut self) {
        self.cap_pending = true;
    }
}

#[cfg(any(test, feature = "test-util"))]
fn cap_off_here() -> bool {
    CAP_OFF_HERE.with(core::cell::Cell::get)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::options::{CompileOptions, MULTILINE};
    use crate::regex::MatchState;

    fn compile(pattern: &[u8], options: u32) -> Regex {
        Regex::new_tiered_up(pattern, &CompileOptions::with_options(options)).unwrap()
    }

    /// `pattern` with no linear program: the VM answers every call.
    fn compile_vm(pattern: &[u8]) -> Regex {
        Regex::new_tiered_up(
            pattern,
            &CompileOptions {
                extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
                ..CompileOptions::default()
            },
        )
        .unwrap()
    }

    #[test]
    fn unrolled_large_classes_are_not_read() {
        // `((?:[...]{64}){64})x` under UTF: 4096 copies of one class. The
        // read builds the class's UTF-8 automaton per copy, so a class of
        // more than `MAX_CLASS_RANGES` ranges is refused at its first copy
        // and meta's NFA answers. Measured (instructions retired for one
        // compile, tests/linear.rs `compile_unrolled_range_class`): 15000
        // ranges 19.9G before the refusal, 96M after (99M without the read);
        // 64 ranges, the most read, 110M (34M without the read).
        let class = |n: u32, repeat: &str| {
            let mut p = String::from("((?:[");
            for k in 0..n {
                p.push_str(&format!("\\x{{{:x}}}", 0x800 + 2 * k));
            }
            p.push(']');
            p.push_str(repeat);
            p.push_str(")x");
            compile(p.as_bytes(), crate::options::UTF)
        };
        // The class alone, then unrolled.
        for (n, repeat, read) in [
            (64, ")", true),
            (65, ")", false),
            (64, "{64}){64}", true),
            (65, "{64}){64}", false),
        ] {
            let re = class(n, repeat);
            let lin = re.program().linear().unwrap();
            assert_eq!(
                lin.vm_nfa().is_some(),
                read,
                "{n} ranges, {repeat}: read: got = {}, wanted = {read}",
                !read
            );
        }
        // 15000 ranges unrolled 4096 times count about 1 GB with the NFA's
        // copies (#2406), above [`LOWER_KIB_CAP`]: no linear program.
        assert!(class(15000, "{64}){64}").program().linear().is_none());
    }

    #[test]
    fn reach_limit_is_relative_to_the_search() {
        // Twice what the search read, plus the slack, capped.
        assert_eq!(reach_limit(10, 10), REACH_SLACK);
        assert_eq!(reach_limit(10, 13), 6 + REACH_SLACK);
        assert_eq!(reach_limit(0, 5003), REACH_MAX);
        assert_eq!(reach_limit(7, 3), REACH_SLACK);
    }

    fn run(
        re: &Regex,
        subject: &[u8],
        start: usize,
        options: &MatchOptions,
    ) -> Result<Vec<usize>, i32> {
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
        match re.match_at(subject, start, options, &mut st, &mut ov) {
            Ok(o) if o.status == MatchStatus::Matched => Ok(ov),
            Ok(_) => Ok(vec![]),
            Err(e) => Err(e.code),
        }
    }

    /// The profile's decision at the window's round: the tries stay when at
    /// least 5 of the 8 rounds found the match, and stop at 4 or fewer (a
    /// rule set that hits 1 round in 8 stops); no decision before the
    /// window's round.
    #[test]
    fn the_try_profile_keeps_tries_only_when_most_rounds_pay() {
        for fails in 0..=ENTRY_WINDOW {
            let p = ENTRY_WINDOW | fails << 8;
            let want = if fails <= 3 { TRY_ON } else { TRY_OFF };
            assert_eq!(
                try_decision(p),
                want,
                "{fails} of {ENTRY_WINDOW} rounds failed: got = {:#x}, wanted = {want:#x}",
                try_decision(p)
            );
        }
        for rounds in 0..ENTRY_WINDOW {
            assert_eq!(
                try_decision(rounds),
                0,
                "round {rounds}: got = a decision, wanted = none"
            );
        }
    }

    /// A pattern too large for [`TRIES_MAX_SIZE`] tries start positions on
    /// its profile: a pattern whose line starts start its matches keeps the
    /// tries after the window; a keyword alternation over text without its
    /// keywords drops them. Every call answers as the VM.
    #[test]
    fn the_try_profile_keeps_tries_that_find_matches() {
        let d = MatchOptions::default();
        let vm_of = |p: &[u8], o: u32| {
            Regex::new_tiered_up(
                p,
                &CompileOptions {
                    extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
                    ..CompileOptions::with_options(o)
                },
            )
            .unwrap()
        };
        let lines: Vec<u8> = (0..40)
            .flat_map(|i| format!("{:04X};NAME {i};Lu;0;L;;;;;N;;;;\n", 0x20 + i).into_bytes())
            .collect();
        let pl = br"^([0-9A-F]+);([^;]+);([^;]+);([^;]+);([^;]+);([^;]*);([^;]*);([^;]*);([^;]*);([^;]*);([^;]*);([^;]*);([^;]*);([^;]*)$";
        // Words that end in one of 30 rare suffixes: every word start is a
        // start position, and none starts a match.
        let words: Vec<String> = (0..30).map(|i| format!("Q{i}z")).collect();
        let kw = format!(r"\b[a-z]+(?:{})\b", words.join("|"));
        let text: Vec<u8> = b"Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 \n"
            .repeat(4);
        for (p, o, s, keeps) in [
            (&pl[..], MULTILINE, &lines[..], true),
            (kw.as_bytes(), 0, &text[..], false),
        ] {
            let re = compile(p, o);
            let vm = vm_of(p, o);
            let lin = re.program().linear().unwrap();
            let name = String::from_utf8_lossy(&p[..20]);
            assert!(
                run(&re, s, 0, &d).is_ok_and(|v| !v.is_empty()) == keeps,
                "{name}: a match at 0"
            );
            assert!(
                lin.tries_big,
                "{name}: too large for the size rule: got = false, wanted = true"
            );
            // A failed round makes the slot's backoff skip the tries for
            // 1, 3, 7, ... searches, so the window's rounds take a few hundred.
            for k in 0..600 {
                let start = k % 7;
                assert_eq!(
                    run(&re, s, start, &d),
                    run(&vm, s, start, &d),
                    "{name}: call {k} at {start}"
                );
            }
            let p = lin.try_profile.load();
            assert_eq!(
                p & TRY_ON != 0,
                keeps,
                "{name}: keeps the tries: profile {p:#x}"
            );
            assert_eq!(
                p & TRY_OFF != 0,
                !keeps,
                "{name}: drops the tries: profile {p:#x}"
            );
            assert_eq!(
                lin.tries_profiled(),
                keeps,
                "{name}: searches try start positions after the window"
            );
        }
    }

    /// TIER: a pattern's first [`ENTRY_WINDOW`] calls run on the VM and
    /// build no automaton; the window'th call after them builds it; every
    /// call answers as the VM does, before and after.
    #[test]
    fn the_window_builds_the_automaton_after_its_calls() {
        let d = MatchOptions::default();
        for (p, s) in [
            (
                &br"(?:item|entry)-7-(\d+)(?:-[a-z]+)?"[..],
                &b"see item-7-42-x here"[..],
            ),
            (br"^(?:item|entry)-7-(\d+)(?:-[a-z]+)?$", b"item-7-42-x"),
            (br"\*\*(.+?)\*\*", b"Some **bold 7** and *em* text"),
            (br"\w+@\w+\.com", b"mail me: a@b.com"),
        ] {
            let re = compile(p, 0);
            let vm = compile_vm(p);
            let name = String::from_utf8_lossy(p);
            let lin = re.program().linear().unwrap();
            for k in 0..ENTRY_WINDOW {
                assert_eq!(run(&re, s, 0, &d), run(&vm, s, 0, &d), "{name}: call {k}");
                assert!(
                    lin.built_none(),
                    "{name}: built after call {k}: got = true, wanted = false"
                );
            }
            assert_eq!(
                run(&re, s, 0, &d),
                run(&vm, s, 0, &d),
                "{name}: the window's call"
            );
            assert!(
                !lin.built_none(),
                "{name}: built after the window: got = false, wanted = true"
            );
            assert_eq!(
                run(&re, s, 0, &d),
                run(&vm, s, 0, &d),
                "{name}: after the window"
            );
        }
    }

    /// #2070: the lowering answers to the heap limit. `\w` x 1,000 under
    /// UTF and UCP (some 14 MiB counted, under [`LOWER_KIB_CAP`]) with a
    /// 1 KiB limit, from the options or from `(*LIMIT_HEAP=1)`, answers
    /// as libpcre2 10.49 does (rc 1, ovector [0, 1000]) on the VM, and
    /// its automaton is never built, through the window and past it; with
    /// the default limit, a small UCP pattern takes the linear engine.
    #[test]
    fn a_heap_limit_below_the_lowering_builds_nothing() {
        let utf = crate::options::UTF | crate::options::UCP;
        let pat = br"\w".repeat(1_000);
        let subject = vec![b'a'; 30_000];
        let mut low = MatchOptions::default();
        low.limits.heap_limit = 1;
        let mut inline = b"(*LIMIT_HEAP=1)".to_vec();
        inline.extend_from_slice(&pat);
        for (name, p, opts) in [
            ("options", &pat, low),
            ("(*LIMIT_HEAP=1)", &inline, MatchOptions::default()),
        ] {
            let re = compile(p, utf);
            let lin = re.program().linear().unwrap();
            assert!(
                lin.lower_kib > 8 * 1024 && lin.lower_kib <= LOWER_KIB_CAP,
                "{name}: estimate {} KiB, wanted above 8 MiB and within the cap",
                lin.lower_kib
            );
            assert!(
                !super::runs_linear(&re, &opts),
                "{name}: runs linear: got = true, wanted = false"
            );
            for k in 0..2 * ENTRY_WINDOW {
                let s = if k == 0 {
                    &subject[..]
                } else {
                    &subject[..1_000 + k as usize]
                };
                assert_eq!(
                    run(&re, s, 0, &opts),
                    Ok(vec![0, 1_000]),
                    "{name}: call {k}"
                );
                assert!(
                    lin.built_none(),
                    "{name}: built after call {k}: got = true, wanted = false"
                );
            }
        }
        // After `pcre2_jit_compile`, the asks for native code (the C API's
        // `pcre2_jit_match`) build nothing either: `^(a)` before the items
        // gives a pattern whose window decides a build.
        struct NoMap;
        impl crate::linear::native::Mapper for NoMap {
            fn map(&self, _: &native::Encoded) -> Option<native::NativeCode> {
                None
            }
            fn map_find(&self, _: &native::EncodedFind) -> Option<native::NativeFindCode> {
                None
            }
        }
        static NO_MAP: NoMap = NoMap;
        let mut grouped = b"^(a)".to_vec();
        grouped.extend_from_slice(&pat);
        let re = compile(&grouped, utf);
        re.jit_compile(&NO_MAP);
        let lin = re.program().linear().unwrap();
        for k in 0..4 * ENTRY_WINDOW {
            re.native_ask(&subject, 0, &low);
            assert_eq!(
                run(&re, &subject, 0, &low),
                Ok(vec![0, 1_001, 0, 1]),
                "jit: call {k}"
            );
            assert!(
                lin.built_none(),
                "jit: built after call {k}: got = true, wanted = false"
            );
        }
        // The default limit: the lowering fits, and the call builds.
        tier_off_for_tests();
        let d = MatchOptions::default();
        let re = compile(&br"\w".repeat(4), utf);
        let lin = re.program().linear().unwrap();
        assert!(lin.lower_kib >= 1, "estimate {} KiB", lin.lower_kib);
        assert!(lin.lower_fits(&d, re.program().facts()));
        assert!(
            super::runs_linear(&re, &d),
            "default limit: got = the VM, wanted = linear"
        );
        assert_eq!(run(&re, b"..abcd", 0, &d), Ok(vec![2, 6]));
        assert!(
            !lin.built_none(),
            "default limit: built: got = false, wanted = true"
        );
        // A limit just at the estimate fits; one below does not.
        let mut at = MatchOptions::default();
        at.limits.heap_limit = lin.lower_kib;
        assert!(lin.lower_fits(&at, re.program().facts()));
        at.limits.heap_limit = lin.lower_kib - 1;
        assert!(!lin.lower_fits(&at, re.program().facts()));
    }

    /// #2233: a lowering above [`LOWER_KIB_CAP`] gets no linear program,
    /// so the default heap limit builds nothing for it. `\w` x 20,000
    /// under UTF and UCP (296,876 KiB counted; lowering it grew the C
    /// library's process by about 180 MiB before #2070) answers on the VM
    /// as libpcre2 10.49 does (rc 1, ovector [0, 20000]). `\w` x 2,000
    /// (within the cap) keeps its linear program, and so does the same
    /// 20,000 without UCP, where `\w` is one ASCII class.
    #[test]
    fn a_lowering_above_the_cap_has_no_linear_program() {
        let utf = crate::options::UTF | crate::options::UCP;
        let big = br"\w".repeat(20_000);
        let re = compile(&big, utf);
        assert!(
            re.program().linear().is_none(),
            "above the cap: got a linear program"
        );
        let d = MatchOptions::default();
        assert_eq!(run(&re, &vec![b'a'; 30_000], 0, &d), Ok(vec![0, 20_000]));
        let lin = compile(&br"\w".repeat(2_000), utf);
        let lin = lin.program().linear().map(|l| l.lower_kib);
        assert!(
            lin.is_some_and(|k| k <= LOWER_KIB_CAP),
            "within the cap: {lin:?}"
        );
        let ascii = compile(&big, 0);
        let k = ascii.program().linear().map(|l| l.lower_kib);
        assert!(k.is_some_and(|k| k <= LOWER_KIB_CAP), "without UCP: {k:?}");
    }

    /// #2233, #2406: the patterns with the largest estimates among
    /// upstream's testinput files and the real-world corpora (10,718
    /// patterns, each as written and under UTF and UCP) keep their linear
    /// program, with room: testinput1's `X?(R||){3335}` (3,662 KiB),
    /// testinput17's run of `b*` (2,848 KiB) and rebar's `\p{L}{256}`
    /// (2,781 KiB). A change to the counting that took one of them near
    /// [`LOWER_KIB_CAP`] would move corpus patterns to the VM unseen.
    #[test]
    fn the_largest_corpus_estimates_keep_the_linear_engine() {
        let utf = crate::options::UTF | crate::options::UCP;
        let run = b"b*".repeat(9_000);
        for p in [&br"X?(R||){3335}"[..], &run, br"\p{L}{256}"] {
            for options in [0, utf] {
                let k = compile(p, options).program().linear().map(|l| l.lower_kib);
                assert!(
                    k.is_some_and(|k| k <= LOWER_KIB_CAP / 4),
                    "{:?} under {options:#x}: {k:?} KiB",
                    String::from_utf8_lossy(&p[..p.len().min(20)])
                );
            }
        }
    }

    /// #2406: the estimate counts the copies of a repeat's child that the
    /// NFA compiles, not only the `Hir`'s one. `\w{2000}` under UTF and
    /// UCP counts at least what `\w` x 2,000 does less the concatenation's
    /// own node, so a heap limit below it sends the call to the VM;
    /// nested repeats multiply, and `\w{20000}` (one class in the `Hir`)
    /// is above [`LOWER_KIB_CAP`] and answers on the VM as libpcre2 10.49
    /// does (rc 1, ovector [0, 20000]). A `*` and a `{0}` count one copy.
    #[test]
    fn the_estimate_counts_a_repeat_s_nfa_copies() {
        let utf = crate::options::UTF | crate::options::UCP;
        let kib = |p: &[u8]| compile(p, utf).program().linear().map(|l| l.lower_kib);
        let (one, star, zero) = (kib(br"\w"), kib(br"\w*"), kib(br"(?:\w){0}x"));
        let (rep, cat) = (kib(br"\w{2000}"), kib(&br"\w".repeat(2_000)));
        let (nested, upto, from) = (
            kib(br"(?:\w{20}){100}"),
            kib(br"\w{0,2000}"),
            kib(br"\w{2000,}"),
        );
        let (Some(one), Some(star), Some(rep), Some(cat), Some(nested)) =
            (one, star, rep, cat, nested)
        else {
            panic!("no linear program: {one:?} {star:?} {rep:?} {cat:?} {nested:?}");
        };
        assert!(
            upto.is_some_and(|k| k + 1 >= cat),
            "\\w{{0,2000}} {upto:?} KiB"
        );
        assert!(
            from.is_some_and(|k| k + 1 >= cat),
            "\\w{{2000,}} {from:?} KiB"
        );
        assert!(star <= one + 1, "\\w* {star} KiB, \\w {one} KiB");
        assert!(zero.is_some_and(|z| z <= one + 1), "{{0}} {zero:?} KiB");
        assert!(
            rep + 1 >= cat && rep <= LOWER_KIB_CAP,
            "\\w{{2000}} {rep} KiB, \\w x 2000 {cat} KiB"
        );
        assert!(nested + 1 >= rep, "(?:\\w{{20}}){{100}} {nested} KiB");
        let re = compile(br"\w{2000}", utf);
        let (lin, facts) = (re.program().linear().expect("linear"), re.program().facts());
        let mut at = MatchOptions::default();
        at.limits.heap_limit = rep - 1;
        assert!(!lin.lower_fits(&at, facts));
        let big = compile(br"\w{20000}", utf);
        assert!(
            big.program().linear().is_none(),
            "above the cap: got a linear program"
        );
        let d = MatchOptions::default();
        assert_eq!(run(&big, &vec![b'a'; 30_000], 0, &d), Ok(vec![0, 20_000]));
    }

    /// TIER: a window call runs on the VM without the prefilter and does
    /// not build it; a VM call after the window builds it. Answers do not
    /// show this (the prefilter only picks where attempts start), so the
    /// test reads the cell.
    #[test]
    fn the_window_builds_no_prefilter() {
        let d = MatchOptions::default();
        let (p, s) = (
            &br"(?:item|entry)-7-(\d+)"[..],
            &b"see item-7-42-x here"[..],
        );
        let re = compile(p, 0);
        let vm = compile_vm(p);
        for k in 0..ENTRY_WINDOW {
            assert_eq!(run(&re, s, 0, &d), run(&vm, s, 0, &d), "call {k}");
            assert!(
                re.program().prefilter_cell().is_none(),
                "prefilter built after call {k}: got = true, wanted = false"
            );
        }
        // A partial match after the window runs on the VM, which builds the
        // prefilter for its start positions.
        let partial = MatchOptions::with_options(crate::options::PARTIAL_SOFT);
        assert_eq!(
            run(&re, s, 0, &partial),
            run(&vm, s, 0, &partial),
            "after the window"
        );
        assert!(
            matches!(re.program().prefilter_cell(), Some(Some(_))),
            "prefilter after the window: got = {}, wanted = built",
            if re.program().prefilter_cell().is_some() {
                "none for the pattern"
            } else {
                "not built"
            }
        );
    }

    /// The table route: a one-pass pattern's capture searches, anchored or
    /// tried at each start of a short rest, run the table and build no meta
    /// engine; a match-only search builds it. A pattern whose calls the
    /// route mostly turns away (a rest past `WAIT_REST`, unanchored, with no
    /// native code) has it turned off, and the meta engine answers.
    #[test]
    fn the_table_route_answers_without_the_meta_engine() {
        // The native entry's patterns, whose groups CAP would otherwise
        // take from the span (#1288).
        crate::linear::cap_off_for_tests();
        crate::linear::tier_off_for_tests();
        let d = MatchOptions::default();
        let p = &br"(\d+)-(\d+)"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        for s in [&b"x12-34"[..], b"5-6 7-8", b"none"] {
            for _ in 0..=ENTRY_WINDOW {
                assert_eq!(
                    run(&re, s, 0, &d),
                    run(&vm, s, 0, &d),
                    "{:?}",
                    String::from_utf8_lossy(s)
                );
            }
        }
        let built = re.program().linear().unwrap().regex().unwrap();
        assert_eq!(
            re.program().linear().unwrap().route_word() & (ROUTE_ON | ROUTE_OFF),
            ROUTE_ON,
            "route"
        );
        assert!(
            built.meta.cell.get().is_none(),
            "meta engine: got = built, wanted = none"
        );
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2];
        re.match_at(b"x12-34", 0, &d, &mut st, &mut ov).unwrap();
        assert_eq!(ov, [1, 6], "match-only");
        assert!(
            built.meta.cell.get().is_some_and(Option::is_some),
            "meta engine after a match-only search"
        );

        let re = compile(p, 0);
        let long = [vec![b'x'; 2 * crate::engine::WAIT_REST], b"1-2".to_vec()].concat();
        for k in 0..2 * ROUTE_DECLINES {
            assert_eq!(
                run(&re, &long, 0, &d),
                run(&vm, &long, 0, &d),
                "long rest, call {k}"
            );
        }
        assert_ne!(
            re.program().linear().unwrap().route_word() & ROUTE_OFF,
            0,
            "route after the declines: got = on, wanted = off"
        );
        assert_eq!(
            run(&re, b"x12-34", 0, &d),
            run(&vm, b"x12-34", 0, &d),
            "short rest after"
        );
    }

    /// An anchored one-pair search of a pattern whose group may be unset
    /// (as libselinux 3.12 makes, #2538) needs the groups for its return
    /// code: the table route answers it, with the return code and group 0
    /// the VM's, and builds no meta engine. A one-pair match-only search
    /// (every group set) and an unanchored one are not the route's, and
    /// leave its counts as they were.
    #[test]
    fn a_one_pair_capture_search_takes_the_table_route() {
        crate::linear::cap_off_for_tests();
        crate::linear::tier_off_for_tests();
        let d = MatchOptions::default();
        let one = |re: &Regex, s: &[u8]| {
            let mut st = MatchState::new();
            let mut ov = vec![UNSET; 2];
            let r = re
                .match_at(s, 0, &d, &mut st, &mut ov)
                .map(|o| (o.status, o.captures));
            (r.map_err(|e| e.code), ov)
        };
        let p = &br"^/usr/lib/modules(/.*)?$"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        for s in [
            &b"/usr/lib/modules"[..],
            b"/usr/lib/modules/6.1/kernel",
            b"/usr/lib/modulesx",
            b"/etc",
        ] {
            for _ in 0..=ENTRY_WINDOW {
                assert_eq!(one(&re, s), one(&vm, s), "{:?}", String::from_utf8_lossy(s));
            }
        }
        let lin = re.program().linear().unwrap();
        assert_eq!(lin.route_word() & (ROUTE_ON | ROUTE_OFF), ROUTE_ON, "route");
        let built = lin.regex().unwrap();
        assert!(
            built.meta.cell.get().is_none(),
            "meta engine: got = built, wanted = none"
        );

        let p = &br"^(\d+)-(\d+)"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        assert_eq!(
            run(&re, b"12-34", 0, &d),
            run(&vm, b"12-34", 0, &d),
            "capture search"
        );
        let lin = re.program().linear().unwrap();
        let word = lin.route_word();
        assert_eq!(word & (ROUTE_ON | ROUTE_OFF), ROUTE_ON, "route");
        for _ in 0..2 * ROUTE_DECLINES {
            assert_eq!(one(&re, b"12-34"), one(&vm, b"12-34"), "match-only");
        }
        assert_eq!(
            lin.route_word(),
            word,
            "route counts after match-only searches"
        );

        let p = &br"x(\d+)?-"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        assert_eq!(
            run(&re, b"ax1-", 0, &d),
            run(&vm, b"ax1-", 0, &d),
            "capture search"
        );
        let lin = re.program().linear().unwrap();
        let word = lin.route_word();
        assert_eq!(word & (ROUTE_ON | ROUTE_OFF), ROUTE_ON, "route");
        for _ in 0..2 * ROUTE_DECLINES {
            assert_eq!(one(&re, b"ax1-"), one(&vm, b"ax1-"), "unanchored");
        }
        assert_eq!(
            lin.route_word(),
            word,
            "route counts after unanchored one-pair searches"
        );
    }

    /// A meta engine whose lazy build fails sends the searches that need it
    /// to the VM (`meta_ready`), which answers them: here the build is made
    /// to fail by setting the cell to `None` before the first search.
    #[test]
    fn a_failed_lazy_meta_build_falls_back_to_the_vm() {
        crate::linear::tier_off_for_tests();
        let d = MatchOptions::default();
        let p = &br"[a-z]+(\d+)x|q"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        let built = re.program().linear().unwrap().regex().unwrap();
        assert!(
            built.meta.cell.set(None).is_ok(),
            "the meta engine waits for its first search"
        );
        for s in [&b"ab12x"[..], b"zz9x q", b"none"] {
            for _ in 0..=ENTRY_WINDOW {
                assert_eq!(
                    run(&re, s, 0, &d),
                    run(&vm, s, 0, &d),
                    "{:?}",
                    String::from_utf8_lossy(s)
                );
            }
        }
        assert!(
            matches!(built.meta.cell.get(), Some(None)),
            "meta engine: got = built, wanted = failed"
        );
        assert_eq!(
            built.meta.creates.load(Ordering::Relaxed),
            0,
            "search states made"
        );
    }

    /// The VM fallback of a failed lazy build is never taken on a real
    /// build: over upstream's test patterns, every linear pattern whose
    /// searches asked for the meta engine has it. Its capture slots are the
    /// ones the cost model and the heap bound read (`Shape::capture_slots`),
    /// which a waiting engine takes from its forward NFA (`meta_start`).
    #[test]
    fn real_lazy_meta_builds_do_not_fail() {
        crate::linear::tier_off_for_tests();
        let d = MatchOptions::default();
        let text: &[u8] = include_bytes!("../../../../tests/upstream/testdata/testinput1");
        let (mut asked, mut failed) = (0, 0);
        for line in text.split(|&b| b == b'\n') {
            let Some(rest) = line.strip_prefix(b"/") else {
                continue;
            };
            let Some(end) = rest.iter().rposition(|&b| b == b'/') else {
                continue;
            };
            if end + 1 != rest.len() {
                continue;
            }
            let Ok(re) = Regex::new_tiered_up(&rest[..end], &CompileOptions::default()) else {
                continue;
            };
            let Some(lin) = re.program().linear() else {
                continue;
            };
            for s in [&b"abc"[..], b"the quick brown fox 123", b""] {
                let _ = run(&re, s, 0, &d);
            }
            if let Some(Some(b)) = lin.regex.get() {
                match b.meta.cell.get() {
                    Some(Some(m)) => {
                        assert_eq!(
                            m.capture_slots,
                            b.shape.capture_slots,
                            "capture slots of {:?}",
                            String::from_utf8_lossy(&rest[..end])
                        );
                        asked += 1;
                    }
                    Some(None) => failed += 1,
                    None => {}
                }
            }
        }
        assert!(
            asked > 50,
            "patterns that built the meta engine: got = {asked}"
        );
        assert_eq!(failed, 0, "failed lazy builds");
    }

    /// The route's decision: a pattern whose groups come from the match's
    /// span (here the whole match is the group) keeps its match-only
    /// search and never takes the route; an unanchored answer whose tries
    /// ran over `ROUTE_TRIES` positions counts as turned away, so a pattern
    /// whose matches lie far into short subjects has the route turned off,
    /// while a miss the required unit's check answered under `Cost::Scan`
    /// tried no position and keeps it.
    #[test]
    fn the_route_decision() {
        crate::linear::tier_off_for_tests();
        let d = MatchOptions::default();
        let p = &br"(\s+|[{};,])"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        for _ in 0..=ENTRY_WINDOW {
            assert_eq!(run(&re, b"a b;c", 0, &d), run(&vm, b"a b;c", 0, &d));
        }
        let lin = re.program().linear().unwrap();
        assert_ne!(
            lin.route_word() & ROUTE_OFF,
            0,
            "span groups: got = on, wanted = off"
        );

        // A one-pass pattern whose groups CAP would otherwise take from
        // the span (#1288).
        crate::linear::cap_off_for_tests();
        let p = &br"(\d+)-(\d+)"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        let far = [vec![b'x'; 2 * ROUTE_TRIES], b"1-2".to_vec()].concat();
        for k in 0..2 * ROUTE_DECLINES {
            assert_eq!(run(&re, &far, 0, &d), run(&vm, &far, 0, &d), "call {k}");
        }
        let lin = re.program().linear().unwrap();
        assert_ne!(
            lin.route_word() & ROUTE_OFF,
            0,
            "long tries: got = on, wanted = off"
        );

        let re = compile(p, 0);
        for k in 0..2 * ROUTE_DECLINES {
            assert_eq!(
                run(&re, b"x1-2", 0, &d),
                run(&vm, b"x1-2", 0, &d),
                "call {k}"
            );
        }
        let lin = re.program().linear().unwrap();
        assert_eq!(
            lin.route_word() & (ROUTE_ON | ROUTE_OFF),
            ROUTE_ON,
            "short tries: route"
        );

        // An unanchored miss tried every position of its rest: on a rest of
        // `ROUTE_TRIES` units or more it counts as turned away.
        let re = compile(p, 0);
        let miss = b"x-".repeat(ROUTE_TRIES);
        for k in 0..2 * ROUTE_DECLINES {
            assert_eq!(run(&re, &miss, 0, &d), run(&vm, &miss, 0, &d), "call {k}");
        }
        let lin = re.program().linear().unwrap();
        assert_ne!(
            lin.route_word() & ROUTE_OFF,
            0,
            "unanchored misses: got = on, wanted = off"
        );

        // A large automaton's search costs `Cost::Scan` on a long rest, and
        // its miss on a rest without the required unit tried no position
        // (`scan_miss`): those misses keep the route, however many, and
        // build no meta engine. The engine checks the unit before the
        // linear engine on the profile's calls, and after them only if the
        // profile kept the check, so the profile's calls here have the
        // unit: short matches the route answers at the start. The large
        // part is optional, so the start-of-match checks' minimum length
        // lets those through, and the misses after them start with a digit
        // for the start bitmap.
        let p = &br"(\d+)-(\d+)(?:-[ab]{1100})?"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        let short = b"1-2";
        for k in 0..crate::engine::REQ_PROFILE_CALLS {
            assert_eq!(run(&re, short, 0, &d), run(&vm, short, 0, &d), "call {k}");
        }
        let long = [b"1".to_vec(), vec![b'z'; 12_000]].concat();
        let misses = 3 * crate::engine::REQ_PROFILE_CALLS;
        for k in 0..misses {
            assert_eq!(run(&re, &long, 0, &d), run(&vm, &long, 0, &d), "call {k}");
        }
        let lin = re.program().linear().unwrap();
        let built = lin.regex().unwrap();
        assert_eq!(
            cost_in(
                &built.shape,
                false,
                long.len() + 1,
                &Budget::new(defaults::MATCH_LIMIT, 0, defaults::HEAP_LIMIT)
            ),
            Cost::Scan,
            "cost of the long rest"
        );
        assert_eq!(
            lin.route_word() & (ROUTE_ON | ROUTE_OFF),
            ROUTE_ON,
            "misses without the required unit: route"
        );
        assert_eq!(
            lin.route_word() & ROUTE_ANSWERS,
            crate::engine::REQ_PROFILE_CALLS + misses,
            "route answers"
        );
        assert!(
            built.meta.cell.get().is_none(),
            "meta engine after the misses: got = built, wanted = none"
        );

        // An anchored miss tried the start alone, however long the rest: a
        // router's misses keep the route, and its next match still builds
        // no meta engine.
        let p = &br"^/admin/users(/[0-9]+)?$"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        let paths: Vec<Vec<u8>> = (0..2 * ROUTE_DECLINES)
            .map(|k| format!("/admin/users/{k:026}x").into_bytes())
            .collect();
        for s in &paths {
            assert!(s.len() >= ROUTE_TRIES, "rest of {} units", s.len());
            assert_eq!(
                run(&re, s, 0, &d),
                run(&vm, s, 0, &d),
                "{:?}",
                String::from_utf8_lossy(s)
            );
        }
        let lin = re.program().linear().unwrap();
        assert_eq!(
            lin.route_word() & (ROUTE_ON | ROUTE_OFF),
            ROUTE_ON,
            "anchored misses: route"
        );
        assert_eq!(
            run(&re, b"/admin/users/1", 0, &d),
            run(&vm, b"/admin/users/1", 0, &d),
            "match after the misses"
        );
        assert!(
            lin.regex().unwrap().meta.cell.get().is_none(),
            "meta engine after the anchored misses: got = built, wanted = none"
        );
    }

    /// A pattern for the linear engine makes no literal facts at compile:
    /// its prefilter's build makes them from the linear program's IR, the
    /// same facts the VM-only compile makes (`tests/compile_core.rs` pins
    /// that for upstream's patterns).
    #[test]
    fn the_literal_facts_wait_for_the_prefilter() {
        let p = &br"(?:item|entry)-7-(\d+)"[..];
        let s = &b"see item-7-42-x here"[..];
        let re = compile(p, 0);
        let vm = compile_vm(p);
        assert!(is_linear(&re));
        assert_eq!(re.info().literals, Default::default(), "facts at compile");
        assert!(
            vm.info().literals.prefixes.is_some(),
            "VM-only facts: got = none, wanted = prefixes"
        );
        assert_eq!(re.literals(), vm.info().literals);
        let partial = MatchOptions::with_options(crate::options::PARTIAL_SOFT);
        for _ in 0..=ENTRY_WINDOW {
            assert_eq!(run(&re, s, 0, &partial), run(&vm, s, 0, &partial));
        }
        assert!(
            matches!(re.program().prefilter_cell(), Some(Some(_))),
            "prefilter from the deferred facts: got = none, wanted = built"
        );
    }

    /// TIER and the inspected bounds (ABI-013): the window's calls run on
    /// the VM and report libpcre2's bounds (the unit a greedy repeat read to
    /// stop), the calls after it the linear engine's (the match, plus a
    /// unit only for a look at its ends).
    #[test]
    fn the_window_reports_the_vms_bounds_then_the_linear_engines() {
        let d = MatchOptions::default();
        let re = compile(br"\w+", 0);
        let bounds = |re: &Regex| {
            let (mut st, mut ov) = (MatchState::new(), [0usize; 2]);
            let o = re.match_at(b"the cat", 0, &d, &mut st, &mut ov).unwrap();
            (o.leftchar, o.rightchar)
        };
        for k in 0..ENTRY_WINDOW {
            assert_eq!(bounds(&re), (0, 4), "call {k}: the VM's bounds");
        }
        assert_eq!(
            bounds(&re),
            (0, 3),
            "after the window: the linear engine's bounds"
        );
        assert_eq!(bounds(&compile_vm(br"\w+")), (0, 4), "the VM's");
    }

    /// TIER under a caller's limits (PHP passes `pcre.backtrack_limit`
    /// 1,000,000 and `pcre.recursion_limit` 100,000 on every call): the
    /// window still runs on the VM, and every call answers as the VM does.
    #[test]
    fn the_window_waits_under_the_callers_limits() {
        let mut php = MatchOptions::default();
        php.limits.match_limit = 1_000_000;
        php.limits.depth_limit = 100_000;
        let p = br"(?:item|entry)-7-(\d+)(?:-[a-z]+)?";
        let s = b"see item-7-42-x here";
        let re = compile(p, 0);
        let vm = compile_vm(p);
        let lin = re.program().linear().unwrap();
        for k in 0..ENTRY_WINDOW {
            assert_eq!(run(&re, s, 0, &php), run(&vm, s, 0, &php), "call {k}");
            assert!(
                lin.built_none(),
                "built after call {k}: got = true, wanted = false"
            );
        }
        assert_eq!(
            run(&re, s, 0, &php),
            run(&vm, s, 0, &php),
            "the window's call"
        );
        assert!(
            !lin.built_none(),
            "built after the window: got = false, wanted = true"
        );
    }

    /// A pattern whose calls never reach the linear engine (the gate rules
    /// them out) decides its entry on the window's asks, as before TIER:
    /// the gate-only entry opens, with no automaton built.
    #[test]
    fn a_gate_only_entry_opens_at_the_window_without_the_automaton() {
        let re = compile(br"^/api/v1/orders/[0-9]+$", 0);
        let lin = re.program().linear().unwrap();
        for k in 0..ENTRY_WINDOW {
            assert!(
                !lin.entry_may(0),
                "entry open after {k} asks: got = open, wanted = closed"
            );
            lin.ask_entry(true, true);
        }
        assert!(
            lin.entry_may(0),
            "entry closed after the window: got = closed, wanted = open"
        );
        assert!(
            lin.built_none(),
            "the gate-only entry built the automaton: got = built, wanted = not"
        );
    }

    /// The window's asks decide the entry as before TIER; a Build decided
    /// while the automaton waits waits [`ENTRY_WINDOW`] more asks
    /// ([`BUILD_DUE`]), so a pattern asked only that often makes no native
    /// code, and one asked more builds.
    #[test]
    fn a_build_decided_while_waiting_waits_one_more_window() {
        let re = compile(br"^/api/v1/orders/([0-9]+)$", 0);
        let lin = re.program().linear().unwrap();
        for _ in 0..ENTRY_WINDOW {
            lin.ask_entry(false, true);
        }
        assert!(
            lin.asks.counts.load() & BUILD_DUE != 0,
            "Build deferred: got = not, wanted = deferred"
        );
        assert!(
            lin.built_none(),
            "built in the window: got = built, wanted = not"
        );
        for k in 0..ENTRY_WINDOW {
            assert!(
                lin.entry_pending(),
                "decided after {k} more asks: got = decided, wanted = pending"
            );
            lin.ask_entry(false, true);
        }
        lin.ask_entry(false, true);
        assert!(
            !lin.entry_pending(),
            "pending after the second window: got = pending, wanted = decided"
        );
        assert!(
            !lin.built_none(),
            "not built after the second window: got = not, wanted = built"
        );
    }

    /// TIER's backstop: a call whose VM attempt passes the linear engine's
    /// worst case on the subject ends the wait on its first call, and the
    /// linear engine answers it as with no window. The VM alone answers
    /// the same only where the build's default match limit lets
    /// memoization run: under the `hardened` profile it returns
    /// `PCRE2_ERROR_MATCHLIMIT` on `(a|aa)*c`.
    /// A search that finds another thread holding its pattern's build
    /// claim answers as one that does not (#1258): under a caller's match
    /// or depth limit that the VM alone trips, the linear engine's answer.
    /// Each pattern loses the claim with nothing built, then with only the
    /// automaton built (its meta engine, or for `(?:a|aa)*c` its dense
    /// DFA, still to build), then with everything built.
    #[test]
    fn a_lost_build_claim_answers_as_a_won_one() {
        let mut subject = vec![b'a'; 30];
        subject.extend_from_slice(b"bc");
        let mut by_match = MatchOptions::default();
        by_match.limits.match_limit = 3500;
        let mut by_depth = MatchOptions::default();
        by_depth.limits.depth_limit = 10;
        for p in [&br"(a|aa)*c"[..], br"(?:a|aa)*c"] {
            for (limit, o) in [("match limit", &by_match), ("depth limit", &by_depth)] {
                let name = format!("{} under a {limit}", String::from_utf8_lossy(p));
                let want = run(&compile(p, 0), &subject, 0, o);
                assert!(
                    want.is_ok(),
                    "{name}: with the claim free: got = {want:?}, wanted = an answer"
                );
                assert!(
                    run(&compile_vm(p), &subject, 0, o).is_err(),
                    "{name}: the VM alone: got = an answer, wanted = a limit error"
                );
                for prebuilt in [false, true] {
                    let re = compile(p, 0);
                    let lin = re.program().linear().unwrap();
                    if prebuilt {
                        assert!(lin.regex().is_some());
                    }
                    for k in 0..3 {
                        assert!(lin.claim_builds(), "{name}: call {k}: the claim");
                        let got = run(&re, &subject, 0, o);
                        lin.release_builds();
                        assert_eq!(
                            got, want,
                            "{name}, prebuilt {prebuilt}: call {k} with the claim held"
                        );
                    }
                }
            }
        }
    }

    /// A search that loses the build claim on a subject the backstop
    /// covers is answered by the VM under it (`engine::backstop_vm`,
    /// #1258): the same answer as with the claim free, and nothing built,
    /// so no later wait gave it. Past the window (the first
    /// `ENTRY_WINDOW` calls, which the window's own run answers), with
    /// nothing built, then with only the automaton built.
    #[test]
    fn a_lost_build_claim_on_a_short_subject_is_the_backstops() {
        let mut o = MatchOptions::default();
        o.limits.match_limit = 3500;
        for p in [&br"(a|aa)*c"[..], br"(?:a|aa)*c"] {
            let name = String::from_utf8_lossy(p);
            for subject in [&b"aac"[..], b"aab"] {
                let want = run(&compile(p, 0), subject, 0, &o);
                for prebuilt in [false, true] {
                    let re = compile(p, 0);
                    let lin = re.program().linear().unwrap();
                    if prebuilt {
                        assert!(lin.regex().is_some());
                    }
                    assert!(lin.claim_builds(), "{name}: the claim");
                    for k in 0..2 * ENTRY_WINDOW {
                        assert_eq!(
                            run(&re, subject, 0, &o),
                            want,
                            "{name} on {subject:?}, prebuilt {prebuilt}: call {k}"
                        );
                    }
                    let left = if prebuilt {
                        let b = lin.built().unwrap();
                        b.meta.cell.get().is_none() && b.dense.get().is_none()
                    } else {
                        lin.built_none()
                    };
                    lin.release_builds();
                    assert!(
                        left,
                        "{name} on {subject:?}, prebuilt {prebuilt}: built while the claim was held"
                    );
                }
            }
        }
    }

    #[test]
    fn a_pathological_first_call_ends_the_wait() {
        let d = MatchOptions::default();
        let mut subject = vec![b'a'; 30];
        subject.extend_from_slice(b"bc");
        for p in [&br"(a|aa)*c"[..], br"(?:a+)+c", br"(a|a)*c"] {
            let re = compile(p, 0);
            let name = String::from_utf8_lossy(p);
            let lin = re.program().linear().unwrap();
            let before = {
                let (s, p) = (subject.clone(), p.to_vec());
                std::thread::spawn(move || {
                    tier_off_for_tests();
                    run(&compile(&p, 0), &s, 0, &d)
                })
                .join()
                .unwrap()
            };
            assert!(
                before.is_ok(),
                "{name}: before TIER: got = {before:?}, wanted = an answer"
            );
            assert_eq!(run(&re, &subject, 0, &d), before, "{name}: first call");
            assert!(
                !lin.built_none(),
                "{name}: built after the first call: got = false, wanted = true"
            );
            // A caller's limit below the defaults sends the call to the
            // linear engine at once, as before TIER.
            let re = compile(p, 0);
            let lin = re.program().linear().unwrap();
            let mut low = MatchOptions::default();
            low.limits.match_limit = 3;
            assert!(
                run(&re, &subject, 0, &low).is_ok(),
                "{name}: low limit: got = an error, wanted = the linear engine's answer"
            );
            assert!(
                !lin.built_none(),
                "{name}: built under a low limit: got = false, wanted = true"
            );
        }
        // A calm first call keeps waiting.
        let re = compile(br"(a|aa)*c", 0);
        assert_eq!(run(&re, b"aac", 0, &d), Ok(vec![0, 3, 1, 2]));
        assert!(
            re.program().linear().unwrap().built_none(),
            "calm call: built: got = true, wanted = false"
        );
    }

    /// TI1: a window call whose VM run passes the backstop's limit is the
    /// linear engine's, which finds the ovector as the caller passed it:
    /// a no-match leaves every slot as it was.
    #[test]
    fn a_window_call_handed_to_the_linear_engine_finds_the_ovector_untouched() {
        let d = MatchOptions::default();
        // The required `d` is there, so the gate lets the call through.
        let mut subject = vec![b'a'; 30];
        subject.extend_from_slice(b"cxd");
        let re = compile(br"(a|aa)*cd", 0);
        let lin = re.program().linear().unwrap();
        let sentinel: usize = 0x5eed;
        let mut st = MatchState::new();
        let mut ov = vec![sentinel; 4];
        let o = re.match_at(&subject, 0, &d, &mut st, &mut ov).unwrap();
        assert_eq!(o.status, MatchStatus::NoMatch, "status");
        assert_eq!(ov, vec![sentinel; 4], "ovector");
        assert!(
            !lin.built_none(),
            "the wait ended: got = waiting, wanted = built"
        );
    }

    /// TI1 under a caller's depth limit: the VM reaches it in the window,
    /// and the call answers as the linear engine answered it before TIER,
    /// with no limit error.
    #[test]
    fn a_callers_depth_limit_in_the_window_answers_as_the_linear_engine() {
        let mut low = MatchOptions::default();
        low.limits.depth_limit = 4;
        let p = br"(a|b)*c";
        let subject: Vec<u8> = b"ab".repeat(40).into_iter().chain(*b"c").collect();
        assert_eq!(
            run(&compile_vm(p), &subject, 0, &low),
            Err(codes::ERROR_DEPTHLIMIT),
            "the VM alone"
        );
        let before = {
            let s = subject.clone();
            std::thread::spawn(move || {
                tier_off_for_tests();
                let re = compile(br"(a|b)*c", 0);
                run(&re, &s, 0, &low)
            })
            .join()
            .unwrap()
        };
        assert!(
            before.is_ok(),
            "before TIER: got = {before:?}, wanted = an answer"
        );
        let re = compile(p, 0);
        assert_eq!(run(&re, &subject, 0, &low), before, "the window's call");
        assert!(
            !re.program().linear().unwrap().built_none(),
            "the wait ended: got = waiting, wanted = built"
        );
    }

    /// TI1's bound on a window call. Its match limit counts the match calls
    /// of the whole call: `(?:a|b)+[;,]` on 50 `a`s makes about `2 (n - i)`
    /// match calls at each start `i`, each attempt below the backstop
    /// (51 x 7), and about `n * n` in all, past it, so the call ends the
    /// wait. One match call can read the rest of the subject (UTF
    /// `[a-z]+[;,]`, which has no class-run cache: about `n - i` units at
    /// each start, `n * n / 2` in all, in about `n` match calls), so a
    /// subject past [`WAIT_REST`] skips the window, and the linear engine
    /// answers at once. Each call finds no match.
    #[test]
    fn a_window_calls_work_is_bounded_per_call() {
        use crate::engine::WAIT_REST;
        use crate::options::UTF;
        let d = MatchOptions::default();
        for (p, n, waits) in [
            (&br"(?:a|b)+[;,]"[..], 50, false),
            (br"[a-z]+[;,]", WAIT_REST, true),
            (br"[a-z]+[;,]", WAIT_REST + 1, false),
            (br"[a-z]+[;,]", 100_000, false),
        ] {
            let name = String::from_utf8_lossy(p);
            let subject = vec![b'a'; n];
            let re = compile(p, UTF);
            let lin = re.program().linear().unwrap();
            assert_eq!(run(&re, &subject, 0, &d), Ok(vec![]), "{name} on {n}");
            assert_eq!(
                lin.built_none(),
                waits,
                "{name} on {n}: waiting after the first call"
            );
        }
    }

    /// TI1's bound on a window call holds for a plain pattern too
    /// (`Program::plain`): the window's call runs the full route, whose
    /// match limit counts the whole call, not the plain route, which
    /// charges each start afresh. `[a-z]*?a[;,]` on `n` `a`s makes about
    /// `n - i` match calls at each start `i`, each attempt below the
    /// backstop and about `n * n / 2` in all, past it, so the call ends the
    /// wait.
    #[test]
    fn a_plain_patterns_window_call_is_bounded_per_call() {
        let d = MatchOptions::default();
        let p = br"[a-z]*?a[;,]";
        for n in [20usize, 50, 200] {
            let re = compile(p, 0);
            assert!(re.program().plain(), "plain: got = false, wanted = true");
            let lin = re.program().linear().unwrap();
            assert_eq!(run(&re, &vec![b'a'; n], 0, &d), Ok(vec![]), "on {n}");
            assert!(
                !lin.built_none(),
                "on {n}: got = waiting, wanted = the wait ended"
            );
        }
    }

    /// The plain route returns an attempt's limit error as the call's
    /// answer, the full route's own code, and never runs the search
    /// again on the full route ([`crate::engine::full_routes`]).
    #[test]
    fn the_plain_routes_limit_error_is_the_calls() {
        let re = compile_vm(br"[a-z]*?a[;,]");
        assert!(re.program().plain(), "plain: got = false, wanted = true");
        let subject = vec![b'a'; 200];
        let mut low = MatchOptions::default();
        low.limits.match_limit = 100;
        let before = crate::engine::full_routes();
        assert_eq!(
            run(&re, &subject, 0, &low),
            Err(codes::ERROR_MATCHLIMIT),
            "the limited call"
        );
        assert_eq!(
            crate::engine::full_routes(),
            before,
            "full-route runs after it: got = more, wanted = none"
        );
        assert_eq!(
            run(&re, &subject, 0, &MatchOptions::default()),
            Ok(vec![]),
            "under the default limits"
        );
        assert_eq!(crate::engine::full_routes(), before, "full-route runs");
    }

    /// A call the linear engine turns away before its automaton
    /// ([`Linear::takes`]: here match-time `PCRE2_ENDANCHORED`) does not
    /// wait: it is the VM's under the caller's limits, so a lowered depth
    /// limit trips as it did before TIER, with no prefilter skipping the
    /// attempts that reach it.
    #[test]
    fn a_call_the_linear_engine_turns_away_is_the_vms() {
        use crate::options::ENDANCHORED;
        let mut o = MatchOptions::with_options(ENDANCHORED);
        o.limits.depth_limit = 10;
        let p = br".(a|b)*xyz";
        let subject: Vec<u8> = [&[b'a'; 30][..], b"z"].concat();
        let vm = run(&compile_vm(p), &subject, 0, &o);
        assert_eq!(vm, Err(codes::ERROR_DEPTHLIMIT), "the VM alone");
        let re = compile(p, 0);
        assert!(
            !re.program()
                .linear()
                .unwrap()
                .takes(&o, re.program().facts()),
            "takes: got = true, wanted = false"
        );
        for k in 0..ENTRY_WINDOW + 1 {
            assert_eq!(run(&re, &subject, 0, &o), vm, "call {k}");
        }
        // One the linear engine turns away only after its automaton (a `$`
        // under another newline, unanchored) waits, and its window run
        // takes the prefilter as the VM's own run would, so it reaches the
        // depth limit, hands the call on, and the VM answers it as before
        // TIER.
        let o = MatchOptions {
            limits: o.limits,
            ..MatchOptions::default()
        };
        let co = CompileOptions {
            newline: crate::options::NEWLINE_CR,
            ..CompileOptions::default()
        };
        let p = br".(a|b)*xyz$";
        let vm = Regex::new_tiered_up(
            p,
            &CompileOptions {
                extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
                ..co.clone()
            },
        )
        .unwrap();
        let vm = run(&vm, &subject, 0, &o);
        assert_eq!(vm, Err(codes::ERROR_DEPTHLIMIT), "the VM alone, CR");
        let re = Regex::new_tiered_up(p, &co).unwrap();
        assert!(
            re.program()
                .linear()
                .unwrap()
                .takes(&o, re.program().facts()),
            "takes, CR: got = false, wanted = true"
        );
        for k in 0..ENTRY_WINDOW + 1 {
            assert_eq!(run(&re, &subject, 0, &o), vm, "CR: call {k}");
        }
    }

    /// [`TierCell`]: the first [`ENTRY_WINDOW`] calls and asks are in the
    /// window, each count apart, and none after it or after `close`.
    #[test]
    fn the_tier_cell_counts_one_window() {
        let c = TierCell::new();
        for k in 0..ENTRY_WINDOW {
            assert_eq!(c.call(), k, "call {k}: the count found");
        }
        assert_eq!(c.call(), ENTRY_WINDOW, "the call after: the count found");
        for k in 0..3 * ENTRY_WINDOW {
            assert!(
                c.call() > ENTRY_WINDOW,
                "call {k} after: got = in, wanted = out"
            );
        }
        for k in 0..ENTRY_WINDOW {
            assert!(c.ask(), "ask {k}: got = out, wanted = in");
        }
        assert!(!c.ask(), "ask after: got = in, wanted = out");
        let c = TierCell::new();
        assert_eq!(c.call(), 0, "first call: the count found");
        c.close();
        assert!(
            c.call() > ENTRY_WINDOW,
            "after close: got = in or outlived, wanted = out"
        );
        assert!(in_window(ENTRY_WINDOW - 1) && !in_window(ENTRY_WINDOW) && !in_window(u32::MAX));
    }

    /// TIER's reuse score: once the thread's patterns have outlived enough
    /// windows, a new pattern's first call builds the automaton, except one
    /// first call in [`REUSE_PROBE`], which keeps its window; a kept window
    /// not outlived brings the windows back.
    #[test]
    fn patterns_that_outlive_their_windows_skip_the_next_ones() {
        let d = MatchOptions::default();
        let s = b"see item-7-42-x here";
        let mut i = 0;
        let mut fresh = || {
            i += 1;
            compile(format!(r"(?:item|entry)-{i}-(\d+)").as_bytes(), 0)
        };
        // Whether the pattern's first call built the automaton.
        let builds_first = |re: &Regex| {
            run(re, s, 0, &d).unwrap();
            !re.program().linear().unwrap().built_none()
        };
        // Patterns called only their window's calls (PHP's churn at K = 8)
        // outlive none: the windows stay.
        for k in 0..100 {
            let re = fresh();
            assert!(
                !builds_first(&re),
                "window pattern {k}: got = builds, wanted = waits"
            );
            for _ in 1..ENTRY_WINDOW {
                run(&re, s, 0, &d).unwrap();
            }
        }
        let mut outlived = 0;
        loop {
            let re = fresh();
            if builds_first(&re) {
                break;
            }
            for _ in 0..ENTRY_WINDOW {
                run(&re, s, 0, &d).unwrap();
            }
            assert!(
                !re.program().linear().unwrap().built_none(),
                "outlived window {outlived}: got = not built, wanted = built"
            );
            outlived += 1;
            assert!(outlived <= 100, "no window skipped after {outlived}");
        }
        // The score climbs by REUSE_UP - REUSE_DOWN a window once it passes
        // REUSE_DOWN; the first first call at REUSE_SKIP is a kept window.
        assert_eq!(outlived, 50, "windows outlived before one is skipped");
        // The skipped first call above was the second counted (the kept
        // window the first); the REUSE_PROBE-th count keeps its window.
        for k in 2..REUSE_PROBE {
            assert!(
                builds_first(&fresh()),
                "first call {k} after: got = waits, wanted = builds"
            );
        }
        assert!(
            !builds_first(&fresh()),
            "the kept window: got = builds, wanted = waits"
        );
        assert!(
            !builds_first(&fresh()),
            "after a kept window not outlived: got = builds, wanted = waits"
        );
    }

    /// [`Linear::wait_limit`]: positions times the expanded size, both plus
    /// one, saturating.
    #[test]
    fn wait_limit_is_the_linear_worst_case() {
        let re = compile(b"abc", 0);
        let lin = re.program().linear().unwrap();
        let size = lin.facts.size + 1;
        assert_eq!(lin.wait_limit(0), size);
        assert_eq!(lin.wait_limit(9), 10 * size);
        assert_eq!(lin.wait_limit(usize::MAX), u32::MAX);
        assert_eq!(lin.wait_run_limit(9), lin.wait_limit(9), "one driver run");
        // Under MATCH_INVALID_UTF the driver may run a call twice
        // (`Ran::Again`), each run with its own budget: each gets half, so
        // the call's runs make at most `wait_limit` match calls in all.
        let re = compile(
            b"abc",
            crate::options::UTF | crate::options::MATCH_INVALID_UTF,
        );
        let lin = re.program().linear().unwrap();
        assert_eq!(
            lin.wait_run_limit(9),
            lin.wait_limit(9) / 2,
            "two driver runs"
        );
        // Below memoization's threshold whatever the subject, so a window
        // run never memoizes: its warm-up restart and exact rerun reset the
        // match-call count inside an attempt.
        for re in [compile(b"abc", 0), re] {
            let lin = re.program().linear().unwrap();
            assert_eq!(
                lin.wait_run_limit(usize::MAX),
                crate::vm::memo::UPSTREAM_LIMIT - 1,
                "memoization's threshold"
            );
        }
    }

    #[test]
    fn eligibility() {
        for p in [
            &b"abc"[..],
            b"(a|b)*c",
            b"[a-z]+\\d{2,5}?",
            b"^\\w+$",
            b"\\.php$",
            b"(?m)^foo$",
            b"\\Gab",
            b"a\\b",
            b"\\Aa\\z",
            b"(?|(a)|(b))",
            b"(?i)abc",
            b"\\p{L}+",
            b"(a*)*b",
            b"(*CRLF)a",
            b"(*ANY)\\s+a",
        ] {
            assert!(is_linear(&compile(p, 0)), "{}", String::from_utf8_lossy(p));
        }
        for p in [
            &b"(a)\\1"[..],
            b"a(?=b)",
            b"(?<=a)b",
            b"(?>a)",
            b"a++",
            b"(a)(?1)",
            b"(a)(?(1)a|b)",
            b"a(*SKIP)b",
            b"a(?C1)b",
            b"\\Ka",
            b"\\R",
            b"\\X",
            b"a$b",
            b"(?:a$)+",
            b"a\\Gb",
            b"(?m)^",
            b"(?m)^$",
            // A newline of more than one unit: what reads it (#1270).
            b"(*CRLF)a$",
            b"(*ANYCRLF).",
        ] {
            assert!(!is_linear(&compile(p, 0)), "{}", String::from_utf8_lossy(p));
        }
        // Negative: nesting regex-automata would recurse into, and sizes it
        // would expand, stay on the VM (design 6 rule 5).
        let deep = ["(".repeat(100), "a".into(), ")".repeat(100)]
            .concat()
            .into_bytes();
        let re = compile(&deep, 0);
        assert!(!is_linear(&re));
        assert_eq!(
            run(&re, b"xa", 0, &MatchOptions::default()).unwrap()[..2],
            [1, 2]
        );
        let deep = ["(?:a?".repeat(40), ")*".repeat(40)].concat().into_bytes();
        assert!(!is_linear(&compile(&deep, 0)));
        let deep = ["(?:".into(), "a?".repeat(100), ")*".into()]
            .concat()
            .into_bytes();
        assert!(!is_linear(&compile(&deep, 0)));
        assert!(!is_linear(&compile(b"(?:a{1000}){1000}", 0)));
        assert!(is_linear(&compile(b"[a-z]{1000}", 0)));
        // UCP \b runs as ASCII's ([`Facts::ascii_only`]), with the reach of a
        // non-leading one ([`Facts::ascii_reach`]), unless the items consume
        // every ASCII unit.
        for (p, linear) in [
            (&b"\\bfoo"[..], true),
            (b"\\Bfoo", true),
            (b"a\\b", true),
            (b"\\bfoo\\b", true),
            (b"(?:\\bfoo)+", true),
            (b"(?s)a.\\b", false),
        ] {
            let re = compile(p, crate::options::UCP);
            assert_eq!(is_linear(&re), linear, "{p:?}");
            assert_eq!(
                re.program().linear().is_some_and(|l| l.facts.ascii_only),
                linear,
                "{p:?}"
            );
            assert_eq!(
                re.program()
                    .linear()
                    .is_some_and(|l| l.facts.ascii_reach.is_some()),
                linear && p != b"\\bfoo" && p != b"\\Bfoo",
                "{p:?}"
            );
        }
        // MATCH_INVALID_UTF is linear, its dots as classes of characters.
        let re = compile(b"a.", crate::options::MATCH_INVALID_UTF);
        assert!(is_linear(&re));
        assert!(
            re.program()
                .linear()
                .is_some_and(|l| l.facts.invalid_utf && l.facts.utf_dot)
        );
    }

    // A group between fixed-width elements of the top-level sequence is
    // read from the match-only search's span ([`brackets_of`]); every call answers as the VM's, which keeps
    // its own capture engine. Patterns the rule must refuse (a variable
    // width beside the group, two groups, a group inside a group, an
    // alternation at the top, a group regex-syntax drops) are checked to answer the same too.
    #[test]
    fn a_group_between_fixed_widths_answers_as_the_vm() {
        let vm = |p: &[u8], o: u32| {
            Regex::new_tiered_up(
                p,
                &CompileOptions {
                    extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
                    ..CompileOptions::with_options(o)
                },
            )
            .unwrap()
        };
        let cases: [(&[u8], u32, bool); 17] = [
            (br"\*\*(.+?)\*\*", 0, true),
            (br"\*(.+?)\*", 0, true),
            (br"\[(.*)\]", 0, true),
            (br"`([^`]+)`", 0, true),
            (br"\bab(c+)d\b", 0, true),
            (br"x(\d{2,4})z", 0, true),
            (br"^# (.+)$", crate::options::MULTILINE, true),
            (br"(?i)<(b|i)>", 0, true),
            (br"a+(b)c", 0, false),
            (br"a{1,3}(b)c", 0, false),
            (br"x(\d)$", 0, false),
            (br"x(a){0}\d", 0, false),
            (br"(a)(b)", 0, false),
            (br"((a)b)c", 0, false),
            (br"x(a)|y(b)", 0, false),
            (br"x(a)?y", 0, false),
            (br"\*(.+?)\*", crate::options::UTF, true),
        ];
        let subjects: [&[u8]; 8] = [
            b"some **bold** and *em* text",
            b"[link](x) and [two] `code` here",
            b"zz abccd ab abcd x12345z x99z x12y34z aabc aaaabc",
            b"# Title\n# Second\nplain x1\n",
            b"<B>x</b><i>",
            b"**unclosed *a* **b**",
            b"",
            b"*\xc3\xa9*",
        ];
        for (p, o, brackets) in cases {
            let lin = compile(p, o);
            let built = lin.program().linear().and_then(|l| l.regex());
            assert_eq!(
                built.is_some_and(|b| b.brackets.is_some()),
                brackets,
                "{}: brackets",
                String::from_utf8_lossy(p)
            );
            let reference = vm(p, o);
            for s in subjects {
                for start in 0..=s.len() {
                    let opts = MatchOptions::default();
                    assert_eq!(
                        run(&lin, s, start, &opts),
                        run(&reference, s, start, &opts),
                        "{} on {:?} from {start}",
                        String::from_utf8_lossy(p),
                        String::from_utf8_lossy(s)
                    );
                }
            }
        }
    }
    #[test]
    fn opt_out() {
        let co = CompileOptions {
            extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::default()
        };
        let re = Regex::new_tiered_up(b"abc", &co).unwrap();
        assert!(!is_linear(&re));
        assert_eq!(
            run(&re, b"xabc", 0, &MatchOptions::default()),
            Ok(vec![1, 4])
        );
    }

    #[test]
    fn per_call_dispatch() {
        let re = compile(b"^a*", 0);
        assert!(runs_linear(&re, &MatchOptions::default()));
        for o in [
            NOTBOL,
            NOTEMPTY,
            NOTEMPTY_ATSTART,
            PARTIAL_SOFT,
            PARTIAL_HARD,
            ENDANCHORED,
        ] {
            assert!(!runs_linear(&re, &MatchOptions::with_options(o)), "{o:#x}");
        }
        // NOTEMPTY changes nothing for a pattern that cannot match empty.
        assert!(runs_linear(
            &compile(b"a+", 0),
            &MatchOptions::with_options(NOTEMPTY)
        ));
        assert!(runs_linear(
            &compile(b"a$", 0),
            &MatchOptions::with_options(NOTBOL)
        ));
        assert!(!runs_linear(
            &compile(b"a$", 0),
            &MatchOptions::with_options(NOTEOL)
        ));
        assert!(!runs_linear(
            &compile(b"(*NOTEMPTY)a*", 0),
            &MatchOptions::default()
        ));
    }

    #[test]
    fn pcre_assertions() {
        let d = MatchOptions::default();
        // `$` before a final newline, trimmed back; captures too.
        let re = compile(b"(a$)", 0);
        assert!(is_linear(&re));
        assert_eq!(run(&re, b"a\n", 0, &d), Ok(vec![0, 1, 0, 1]));
        assert_eq!(run(&re, b"a", 0, &d), Ok(vec![0, 1, 0, 1]));
        assert_eq!(run(&re, b"a\n\n", 0, &d), Ok(vec![]));
        let re = compile(b"a\\Z|b$", 0);
        assert_eq!(run(&re, b"xb\n", 0, &d), Ok(vec![1, 2]));
        // DOLLAR_ENDONLY and ENDANCHORED make `$` the end only.
        let re = compile(b"a$", crate::options::DOLLAR_ENDONLY);
        assert_eq!(run(&re, b"a\n", 0, &d), Ok(vec![]));
        let re = compile(b"a$", ENDANCHORED);
        assert_eq!(run(&re, b"a\n", 0, &d), Ok(vec![]));
        // `(?m)^` never matches after a final newline.
        let re = compile(b"(?m)^a", 0);
        assert_eq!(run(&re, b"b\na", 0, &d), Ok(vec![2, 3]));
        // `\G` anchors at the start offset.
        let re = compile(b"\\Gab", 0);
        assert_eq!(run(&re, b"xab", 0, &d), Ok(vec![]));
        assert_eq!(run(&re, b"xab", 1, &d), Ok(vec![1, 3]));
        // CR and NUL newlines.
        let re = compile(b"(*CR)a$", 0);
        assert!(is_linear(&re));
        assert_eq!(run(&re, b"a\r", 0, &d), Ok(vec![0, 1]));
        assert_eq!(run(&re, b"a\n", 0, &d), Ok(vec![]));
        let re = compile(b"(*NUL)(?m)^b.", 0);
        assert_eq!(run(&re, b"a\0b\0", 0, &d), Ok(vec![]));
        assert_eq!(run(&re, b"a\0bc", 0, &d), Ok(vec![2, 4]));
    }

    #[test]
    fn start_limits() {
        let re = compile(b"b", crate::options::FIRSTLINE);
        let d = MatchOptions::default();
        assert_eq!(run(&re, b"ab\nb", 0, &d), Ok(vec![1, 2]));
        assert_eq!(run(&re, b"a\nb", 0, &d), Ok(vec![]));
        assert_eq!(run(&re, b"\nb", 1, &d), Ok(vec![1, 2]));
        let re = compile(b"b", crate::options::USE_OFFSET_LIMIT);
        let mut o = MatchOptions::default();
        o.limits.offset_limit = 1;
        assert_eq!(run(&re, b"ab", 0, &o), Ok(vec![1, 2]));
        assert_eq!(run(&re, b"aab", 0, &o), Ok(vec![]));
    }

    // Negative: UTF errors are the VM's, with the same codes and offsets.
    #[test]
    fn utf_errors() {
        let re = compile(b"a", crate::options::UTF);
        assert!(is_linear(&re));
        let d = MatchOptions::default();
        assert_eq!(
            run(&re, b"\xc3\xa9a", 1, &d),
            Err(codes::ERROR_BADUTFOFFSET)
        );
        let mut st = MatchState::new();
        let mut ov = [7usize; 2];
        let e = re.match_at(b"ab\xff", 0, &d, &mut st, &mut ov).unwrap_err();
        assert_eq!((e.code, e.offset), (codes::ERROR_UTF8_ERR21, 2));
        assert_eq!(ov, [7, 7]);
        // NO_UTF_CHECK with an invalid subject is defined: no panic.
        let o = MatchOptions::with_options(NO_UTF_CHECK);
        assert_eq!(run(&re, b"\xffa", 0, &o), Ok(vec![1, 2]));
    }

    // Negative: the limits trip with their codes and write nothing. A
    // match limit of 1 is one call per position, enough for the linear
    // engine; 0 goes to the VM, which trips it.
    #[test]
    fn limits() {
        let re = compile(b"(a|b)*c", 0);
        let mut o = MatchOptions::default();
        o.limits.match_limit = 1;
        assert!(runs_linear(&re, &o));
        assert_eq!(run(&re, b"abc", 0, &o), Ok(vec![0, 3, 1, 2]));
        o.limits.match_limit = 0;
        assert!(!runs_linear(&re, &o));
        let mut st = MatchState::new();
        let mut ov = [7usize; 4];
        let e = re.match_at(b"abc", 0, &o, &mut st, &mut ov).unwrap_err();
        assert_eq!(e.code, codes::ERROR_MATCHLIMIT);
        let mut o = MatchOptions::default();
        o.limits.heap_limit = 0;
        let e = re.match_at(b"abc", 0, &o, &mut st, &mut ov).unwrap_err();
        assert_eq!(e.code, codes::ERROR_HEAPLIMIT);
        assert_eq!(ov, [7; 4]);
        // (*LIMIT_MATCH=) lowers the limit too.
        let d = MatchOptions::default();
        let re = compile(b"(*LIMIT_MATCH=1)(a|b)*c", 0);
        assert_eq!(run(&re, b"abc", 0, &d), Ok(vec![0, 3, 1, 2]));
        let re = compile(b"(*LIMIT_MATCH=0)(a|b)*c", 0);
        assert!(!runs_linear(&re, &d));
        let e = re.match_at(b"abc", 0, &d, &mut st, &mut ov).unwrap_err();
        assert_eq!(e.code, codes::ERROR_MATCHLIMIT);
    }

    /// A many-alternative pattern, as the OWASP CRS assembles them, under
    /// ModSecurity's `SecPcreMatchLimit 1000` (#243): the number of
    /// alternatives does not count against the limit, so the linear
    /// engine answers, as libpcre2 does where the subject cannot start
    /// most alternatives.
    #[test]
    fn many_alternatives_under_a_small_limit() {
        let mut o = MatchOptions::default();
        o.limits.match_limit = 1000;
        let d = MatchOptions::default();
        for n in [999, 1000, 2000] {
            let words: Vec<String> = (0..n).map(|i| format!("word{i}")).collect();
            let pattern = format!("(?i)\\b(?:{})\\b", words.join("|"));
            let re = compile(pattern.as_bytes(), 0);
            assert!(runs_linear(&re, &o), "{n}");
            assert_eq!(run(&re, b"OWASP CRS test agent", 0, &o), Ok(vec![]), "{n}");
            assert_eq!(run(&re, b"a WORD998 b", 0, &o), Ok(vec![2, 9]), "{n}");
            // (*LIMIT_MATCH=) counts the same way.
            let re = compile(format!("(*LIMIT_MATCH=1000){pattern}").as_bytes(), 0);
            assert!(runs_linear(&re, &d), "{n}");
            assert_eq!(run(&re, b"OWASP CRS test agent", 0, &d), Ok(vec![]), "{n}");
        }
        // A catastrophic branch among them still runs in linear time, on a
        // subject the search's worst case covers within the build's default
        // limit (#371).
        let words: Vec<String> = (0..1000).map(|i| format!("word{i}")).collect();
        let pattern = format!("(?:(x+x+)+y|{})", words.join("|"));
        let re = compile(pattern.as_bytes(), 0);
        assert!(runs_linear(&re, &o));
        let subject = vec![b'x'; FREE_WORK / 7_000];
        assert_eq!(run(&re, &subject, 0, &o), Ok(vec![]));
        // Negative: on the VM it trips the limit.
        let vm = Regex::new_tiered_up(
            pattern.as_bytes(),
            &CompileOptions {
                extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
                ..CompileOptions::default()
            },
        )
        .unwrap();
        assert_eq!(run(&vm, &subject, 0, &o), Err(codes::ERROR_MATCHLIMIT));
        // On a longer one the worst case at a position, 6,904 NFA states
        // (the words alone are a trie of a few hundred), passes the limit,
        // so the VM runs the call and trips it, as libpcre2 does; under
        // the default limit the linear engine answers.
        let subject = vec![b'x'; FREE_WORK / 700];
        assert_eq!(run(&re, &subject, 0, &o), Err(codes::ERROR_MATCHLIMIT));
        assert_eq!(run(&re, &subject, 0, &d), Ok(vec![]));
    }

    /// #371: a search whose worst case passes the limits does not run.
    /// `(?:.{1,100}){100}x` expands to about 20,000 NFA states, so a 3 KB
    /// subject could cost 60 million state visits (0.4 s in a release
    /// build) where the VM's required-unit check answers at once.
    /// Many sequential groups (#1785): past [`COPY_FROM`] the slots' copying
    /// sends every call on a subject to the VM, a match-only one too, at
    /// any match limit; below it the automaton runs as before.
    #[test]
    fn slot_copying_goes_to_the_vm() {
        // A heap limit no build profile's search state reaches (the
        // hardened default is 128 MiB), so the heap check answers first
        // in none.
        let budget = |ml: u32| Budget::new(ml, 0, u32::MAX);
        for (groups, vm) in [(60, false), (500, false), (1000, true), (3900, true)] {
            let re = compile("(a)".repeat(groups).as_bytes(), 0);
            let lin = re.program().linear().unwrap();
            // Past PIKEVM_CAP no automaton is built: the VM runs it.
            let counts = nfa_counts(&lower::lower(&lin.ir, &lin.tables).unwrap().hir).unwrap();
            let capped = bound_terms(counts.slots, counts)[1] > PIKEVM_CAP;
            assert_eq!(lin.regex().is_none(), capped, "{groups} groups");
            assert!(!capped || vm, "{groups} groups");
            assert!(groups != 1000 || !capped, "a VM case is left to cost_in");
            let Some(built) = lin.regex() else { continue };
            let shape = built.shape;
            for match_only in [false, true] {
                for positions in [1, groups, usize::MAX] {
                    for ml in [1000, defaults::MATCH_LIMIT, u32::MAX] {
                        let c = cost_in(&shape, match_only, positions, &budget(ml));
                        let what =
                            format!("{groups} groups, {positions} positions, limit {ml}: {c:?}");
                        if vm {
                            assert_eq!(c, Cost::Vm, "{what}");
                        } else if ml >= defaults::MATCH_LIMIT {
                            assert_ne!(c, Cost::Vm, "{what}");
                        }
                    }
                }
            }
        }
        // The VM answers 3,900 groups with every group set.
        let n = 3900;
        let re = compile("(a)".repeat(n).as_bytes(), 0);
        let subject = vec![b'a'; n];
        let mut ov = vec![usize::MAX; 2 * (n + 1)];
        let m = re
            .match_at(
                &subject,
                0,
                &MatchOptions::default(),
                &mut crate::MatchState::new(),
                &mut ov,
            )
            .unwrap();
        assert_eq!(m.status, crate::MatchStatus::Matched);
        assert_eq!((ov[2 * n], ov[2 * n + 1]), (n - 1, n));
    }

    /// A literal that overlaps itself (#1871): past [`OVERLAP_FROM`] every
    /// call on a subject goes to the VM, at any match limit; a literal
    /// below it, or with no overlap, or anchored, runs as before.
    #[test]
    fn overlapping_literal_goes_to_the_vm() {
        // The bound's edges: `n (n + 1) / 2` for `a` x n, `m (m + 1)` for
        // `ab` x m and `5 m (m + 1)` for `abcdefghij` x m.
        for (unit, below) in [("a", 1447), ("ab", 1023), ("abcdefghij", 457)] {
            assert!(
                !overlaps_past(&literal_units_of(unit.repeat(below).as_bytes())),
                "{unit} x{below}"
            );
            assert!(
                overlaps_past(&literal_units_of(unit.repeat(below + 1).as_bytes())),
                "{unit} x{}",
                below + 1
            );
        }
        let mut s: u64 = 0x9e37_79b9_7f4a_7c15;
        let hex: Vec<u8> = (0..4000)
            .map(|_| b"0123456789abcdef"[(next(&mut s) % 16) as usize])
            .collect();
        assert!(!overlaps_past(&literal_units_of(&hex)));
        assert!(!overlaps_past(&[]));
        let budget = |ml: u32| Budget::new(ml, 0, u32::MAX);
        let cases: Vec<(Vec<u8>, bool)> = vec![
            (b"a".repeat(4000), true),
            (b"ab".repeat(2000), true),
            (b"a".repeat(1000), false),
            (b"abcdefghij".repeat(400), false),
            (hex.clone(), false),
            (b"abc".to_vec(), false),
            ([&b"^"[..], &b"a".repeat(4000)].concat(), false),
        ];
        for (p, vm) in cases {
            let what = String::from_utf8_lossy(&p[..p.len().min(12)]).into_owned();
            let re = compile(&p, 0);
            let shape = re.program().linear().unwrap().regex().unwrap().shape;
            assert_eq!(shape.overlap, vm, "{what} x{}", p.len());
            for positions in [1, p.len() + 1, usize::MAX] {
                for ml in [1000, defaults::MATCH_LIMIT, u32::MAX] {
                    let c = cost_in(&shape, true, positions, &budget(ml));
                    if vm {
                        assert_eq!(c, Cost::Vm, "{what}: {positions} positions, limit {ml}");
                    }
                }
            }
            // Whichever engine runs it, the literal matches itself.
            let subject = p.strip_prefix(b"^").unwrap_or(&p);
            let mut ov = vec![usize::MAX; 2];
            let m = re
                .match_at(
                    subject,
                    0,
                    &MatchOptions::default(),
                    &mut crate::MatchState::new(),
                    &mut ov,
                )
                .unwrap();
            assert_eq!(m.status, crate::MatchStatus::Matched, "{what}");
            assert_eq!((ov[0], ov[1]), (0, subject.len()), "{what}");
        }
    }

    /// A literal's units, one value each ([`overlaps_past`]'s input).
    fn literal_units_of(b: &[u8]) -> Vec<Unit> {
        b.iter().map(|&c| unit_with((0, 0), c, c)).collect()
    }

    /// Counted repeats, classes and caseless literals whose units overlap
    /// themselves (#1880) go to the VM past [`OVERLAP_FROM`], as a
    /// literal does (#1871); ordinary patterns keep their route.
    #[test]
    fn overlapping_units_go_to_the_vm() {
        let a = |n: usize| "a".repeat(n);
        let mut s: u64 = 0x9e37_79b9_7f4a_7c15;
        let hex: String = (0..4000)
            .map(|_| b"0123456789abcdef"[(next(&mut s) % 16) as usize] as char)
            .collect();
        let groups18 = "(a)".repeat(18);
        let cases: Vec<(String, String, bool)> = vec![
            ("a{1,10000}<".into(), format!("{}<", a(8000)), true),
            ("a{4000}".into(), a(4000), true),
            ("[ab]{4000}".into(), "ab".repeat(2000), true),
            ("(?:ab){2000}".into(), "ab".repeat(2000), true),
            (format!("(?i){}", a(4000)), a(4000), true),
            ("\\d{3000}".into(), "7".repeat(3000), true),
            ("a{1000}".into(), a(1000), false),
            ("^a{4000}".into(), a(4000), false),
            ("\\Aa{4000}".into(), a(4000), false),
            ("(\\w+)=(\\d*)".into(), "key=42".into(), false),
            ("abc".into(), "abc".into(), false),
            ("abcdefghij".repeat(400), "abcdefghij".repeat(400), false),
            (hex.clone(), hex.clone(), false),
            (groups18.clone(), a(18), false),
            // Only the pattern's first units start a shift: after `xy` one
            // start position holds.
            ("x(?:y|z)a{4000}".into(), format!("xy{}", a(4000)), false),
            (
                "[xy]{3000}z".into(),
                format!("{}z", "xy".repeat(1500)),
                true,
            ),
            // A leading piece that is not laid out and must match (an
            // unbounded repeat of one or more) meets nothing, so the
            // pattern is not measured.
            ("a+b{2000}".into(), format!("a{}", "b".repeat(2000)), false),
        ];
        let budget = Budget::new(defaults::MATCH_LIMIT, 0, u32::MAX);
        for (p, subject, vm) in cases {
            let what = &p[..p.len().min(16)];
            let re = compile(p.as_bytes(), 0);
            let shape = re.program().linear().unwrap().regex().unwrap().shape;
            assert_eq!(shape.overlap, vm, "{what}");
            if vm {
                let c = cost_in(&shape, true, subject.len() + 1, &budget);
                assert_eq!(c, Cost::Vm, "{what}");
            }
            let mut ov = vec![usize::MAX; 2];
            let m = re
                .match_at(
                    subject.as_bytes(),
                    0,
                    &MatchOptions::default(),
                    &mut crate::MatchState::new(),
                    &mut ov,
                )
                .unwrap();
            assert_eq!(m.status, crate::MatchStatus::Matched, "{what}");
        }
        // A wide class is laid out as its part below 0x80; a class with
        // none is the empty unit.
        assert_eq!(
            class_unit(
                &hir::Class::Unicode(hir::ClassUnicode::new([hir::ClassUnicodeRange::new(
                    'a', '\u{e9}'
                )])),
                &mut 0
            ),
            unit_with((0, 0), b'a', 0x7f)
        );
        assert_eq!(
            class_unit(
                &hir::Class::Unicode(hir::ClassUnicode::new([hir::ClassUnicodeRange::new(
                    '\u{80}',
                    '\u{10ffff}'
                )])),
                &mut 0
            ),
            (0, 0)
        );
        assert!(!overlaps_past(&[(0, 0); 2000]));
    }

    /// The shapes #1880's layout left out (#1891): a group around the
    /// pattern or a piece, an alternation's branches, a leading piece
    /// that may repeat zero times and a UTF class past ASCII are measured
    /// too, and go to the VM past [`OVERLAP_FROM`]; a leading piece that
    /// must match (`a+`, `x`) still starts no shift.
    #[test]
    fn overlapping_shapes_go_to_the_vm() {
        let a = |n: usize| "a".repeat(n);
        let utf = crate::options::UTF;
        let cases: Vec<(String, String, u32, bool)> = vec![
            ("(a{4000})".into(), a(4000), 0, true),
            ("((a{4000}))".into(), a(4000), 0, true),
            ("(a){4000}".into(), a(4000), 0, true),
            ("(?:b|a{4000})".into(), a(4000), 0, true),
            ("(?:a{4000}|b)".into(), a(4000), 0, true),
            ("(?:a{4000}|b)c".into(), format!("{}c", a(4000)), 0, true),
            ("(?:a{2000}|b)a{2000}".into(), a(4000), 0, true),
            // `(?:ab){800}` makes about 640,800 states, within the bound;
            // two such branches pass it summed.
            ("(?:ab){800}".into(), "ab".repeat(800), 0, false),
            ("(?:(?:ab){800}|z)".into(), "ab".repeat(800), 0, false),
            (
                "(?:(?:ab){800}|(?:cd){800})".into(),
                "cd".repeat(800),
                0,
                true,
            ),
            ("x?a{4000}".into(), a(4000), 0, true),
            // A piece holding an unbounded repeat is the empty unit, as on
            // main ([`holds_unbounded`]), so the two runs of `a` do not join.
            ("a{1000}x*a{1000}".into(), a(2000), 0, false),
            // A leading optional piece that carries the overlap itself
            // is measured too, as on main (#1880's `a{1,10000}<`).
            ("a{0,10000}<".into(), format!("{}<", a(8000)), 0, true),
            // ... also before an unbounded repeat, as on main: the run is
            // measured up to `x*` ([`holds_unbounded`]).
            ("a{0,10000}x*<".into(), format!("{}<", a(8000)), 0, true),
            (
                "(?:ab){0,2000}x*c".into(),
                format!("{}c", "ab".repeat(2000)),
                0,
                true,
            ),
            (
                "(?:ab){0,2000}c".into(),
                format!("{}c", "ab".repeat(2000)),
                0,
                true,
            ),
            (".{4000}".into(), a(4000), utf, true),
            ("[^x]{4000}".into(), a(4000), utf, true),
            ("(.{4000})".into(), a(4000), utf, true),
            // Kept: a leading piece that must match, an anchor, a class
            // with nothing below 0x80, and short or plain patterns.
            (
                "a+b{2000}".into(),
                format!("a{}", "b".repeat(2000)),
                0,
                false,
            ),
            // A piece holding an unbounded repeat is the empty unit
            // ([`holds_unbounded`]), as on main: past it the VM walks a
            // run of `x` from every start.
            ("x*a{4000}".into(), a(4000), 0, false),
            ("(?:x|y)*a{4000}".into(), a(4000), 0, false),
            ("a*a{4000}".into(), a(4000), 0, false),
            ("y?x*a{4000}".into(), a(4000), 0, false),
            ("(?:x*|y)a{4000}".into(), a(4000), 0, false),
            ("(?:y|x*)a{4000}".into(), a(4000), 0, false),
            ("(?:x*)?a{4000}".into(), a(4000), 0, false),
            ("(?:x+)?a{4000}".into(), a(4000), 0, false),
            ("(?:x+|[ab])a{4000}".into(), a(4001), 0, false),
            ("[ax]{1000}(?:x+)?a{1000}".into(), a(2000), 0, false),
            (
                "(?:x*y){2}a{4000}".into(),
                format!("yy{}", a(4000)),
                0,
                false,
            ),
            ("(x*)a{4000}".into(), a(4000), 0, false),
            ("a?x*a{4000}".into(), a(4000), 0, false),
            // ... wherever in the piece the repeat is.
            ("(?:x*|[ab])a{4000}".into(), a(4000), 0, false),
            ("(?:x*[ab]){1000}a{4000}".into(), a(5000), 0, false),
            ("(?:x*[ab]){4000}".into(), a(4000), 0, false),
            ("(x*[ab])a{4000}".into(), a(4001), 0, false),
            ("(?:a?|b)x*a{4000}".into(), a(4000), 0, false),
            ("(a?a?)x*a{4000}".into(), a(4000), 0, false),
            ("(?:a|)x*a{4000}".into(), a(4000), 0, false),
            ("[ax]{1000}x*a{1000}".into(), a(2000), 0, false),
            ("[ax]x*a{4000}".into(), a(4001), 0, false),
            // `continuation_run` holds only for UTF's continuation runs
            // (`[\x80-\xBF]*`), not for other classes and not outside
            // UTF, where a run is as long as the subject's.
            ("(?:[ax][xy]*){4000}".into(), a(4000), 0, false),
            ("(?:[ax][xy]*){4000}".into(), a(4000), utf, false),
            ("(?:[bc][^bc]*){4000}".into(), "b".repeat(4000), 0, false),
            ("x(a{4000})".into(), format!("x{}", a(4000)), 0, false),
            ("^(a{4000})".into(), a(4000), 0, false),
            ("x?^a{4000}".into(), a(4000), 0, false),
            ("(?:^a{4000}|b)".into(), a(4000), 0, false),
            (
                "[\\x{e8}\\x{e9}]{2000}".into(),
                "\u{e9}".repeat(2000),
                utf,
                false,
            ),
            // A literal past ASCII is its UTF-8 units, as `(?:ab){2000}`.
            ("\\x{e9}{2000}".into(), "\u{e9}".repeat(2000), utf, true),
            (".{1000}".into(), a(1000), utf, false),
            ("(\\w+)=(\\d*)".into(), "key=42".into(), utf, false),
            ("(?:abc|def)+".into(), "def".into(), 0, false),
        ];
        let budget = Budget::new(defaults::MATCH_LIMIT, 0, u32::MAX);
        for (p, subject, options, vm) in cases {
            let what = &p[..p.len().min(20)];
            let re = compile(p.as_bytes(), options);
            let shape = re.program().linear().unwrap().regex().unwrap().shape;
            assert_eq!(shape.overlap, vm, "{what}");
            if vm {
                let c = cost_in(&shape, true, subject.len() + 1, &budget);
                assert_eq!(c, Cost::Vm, "{what}");
            }
            let mut ov = vec![usize::MAX; 8];
            let m = re
                .match_at(
                    subject.as_bytes(),
                    0,
                    &MatchOptions::default(),
                    &mut crate::MatchState::new(),
                    &mut ov,
                )
                .unwrap();
            assert_eq!(m.status, crate::MatchStatus::Matched, "{what}");
            assert_eq!((ov[0], ov[1]), (0, subject.len()), "{what}");
        }
    }

    /// [`holds_unbounded`] looks [`HOLD_DEPTH`] levels deep; past it the
    /// answer is `true` (the empty unit, as on main).
    #[test]
    fn holds_unbounded_answers_true_past_its_depth() {
        let nest = |n: usize| format!("{}a{}", "(".repeat(n), ")".repeat(n));
        for (n, deep) in [(10, false), (HOLD_DEPTH as usize + 6, true)] {
            let hir = regex_syntax::parse(&nest(n)).unwrap();
            let mut work: usize = 0;
            assert_eq!(
                holds_unbounded(&hir, HOLD_DEPTH, false, &mut work),
                deep,
                "{n}"
            );
        }
        // A repeat of continuation units only is passed over on valid
        // UTF-8 (`continuation_run`), nowhere else.
        let bytes = |p: &str| {
            regex_syntax::ParserBuilder::new()
                .utf8(false)
                .build()
                .parse(p)
                .unwrap()
        };
        for (p, utf, holds) in [
            (r"(?-u:[\x00-\x7F][\x80-\xBF]*)", true, false),
            (r"(?-u:[\x00-\x7F][\x80-\xBF]*)", false, true),
            (r"(?-u:[\x00-\x7F][\x80-\xC0]*)", true, true),
            (r"(?-u:[\x00-\x7F][\x7F-\xBF]*)", true, true),
        ] {
            let mut work: usize = 0;
            assert_eq!(
                holds_unbounded(&bytes(p), HOLD_DEPTH, utf, &mut work),
                holds,
                "{p} {utf}"
            );
        }
    }

    /// The branches of a leading alternation are measured until the units
    /// laid out across them reach [`UNITS_MAX`] (#1891): each branch here
    /// lays out 8,002 units, so the 17th passes it and the branches after
    /// it are not measured. With `aa` last its overlap is not seen and
    /// the pattern keeps the DFA, as on main; with `aa` first it is.
    #[test]
    fn overlap_branches_stop_at_the_units_cap() {
        let others = "bb|cc|dd|ee|ff|gg|hh|ii|jj|kk|ll|mm|nn|oo|pp|qq|rr";
        for (p, overlap) in [
            (format!("(?:{others}|aa)a{{8000}}"), false),
            (format!("(?:aa|{others})a{{8000}}"), true),
        ] {
            let re = compile(p.as_bytes(), 0);
            let built = re.program().linear().unwrap().regex().unwrap();
            assert_eq!(built.shape.overlap, overlap, "{}", &p[..8]);
        }
    }

    /// The measure's work is capped at [`WORK_MAX`] (#1891): many
    /// branches each followed by many pieces that lay out no unit
    /// (`(?:\bx)?`), or branches that end in the empty unit (`q0\b`),
    /// would walk branches times pieces; the walk stops at the cap, and
    /// the rest is not measured, so the pattern keeps the DFA as on main.
    #[test]
    fn overlap_measure_stops_at_its_work_cap() {
        // About as large as the linear profile takes: 10,000 branches
        // times 10,000 pieces is 10^8 pieces walked without the cap.
        let n = 10_000;
        let rest = "(?:\\bx)?".repeat(n);
        let laid: Vec<String> = (0..n).map(|i| format!("q{i}")).collect();
        let empty: Vec<String> = (0..n).map(|i| format!("q{i}\\b")).collect();
        // A lead holding an unbounded repeat is the empty unit at once.
        let starred: Vec<String> = (0..n).map(|i| format!("(?:q{i})*")).collect();
        let p = format!("(?:{})x*{rest}", starred.join("|"));
        let re = compile(p.as_bytes(), 0);
        let built = re.program().linear().unwrap().regex().unwrap();
        let mut work: usize = 0;
        assert!(!overlap_measure(&built.hir, false, &mut work));
        assert!(work < WORK_MAX / 64);
        for branches in [laid, empty] {
            let p = format!("(?:{}){rest}", branches.join("|"));
            let start = std::time::Instant::now();
            let re = compile(p.as_bytes(), 0);
            let built = re.program().linear().unwrap().regex().unwrap();
            assert!(!built.shape.overlap);
            let mut work: usize = 0;
            assert!(!overlap_measure(&built.hir, false, &mut work));
            assert_eq!(work, WORK_MAX);
            assert!(start.elapsed() < std::time::Duration::from_secs(30));
        }
        // A pattern measured in full stays far below the cap.
        let re = compile(b"(?:a{4000}|b)c", 0);
        let built = re.program().linear().unwrap().regex().unwrap();
        let mut work: usize = 0;
        assert!(overlap_measure(&built.hir, false, &mut work));
        assert!(work < WORK_MAX / 64);
    }

    #[test]
    fn costly_search_answers_to_the_limits() {
        let re = compile(b"(?:.{1,100}){100}x", 0);
        let lin = re.program().linear().unwrap();
        let facts = re.program().facts();
        let mut cache = Cache::default();
        let mut ov = [UNSET; 2];
        let mut small = MatchOptions::default();
        small.limits.match_limit = 10_000;
        let d = MatchOptions::default();
        let subject = [b'a'; 3000];
        let with_x = [&subject[..], b"x"].concat();
        // Past a match limit of 10,000 at one position: the VM runs it.
        for s in [&subject[..], &with_x] {
            let out = exec(
                lin,
                facts,
                &LinearPrefilter::<u8>::none(),
                s,
                0,
                &small,
                &mut cache,
                &mut ov,
            );
            assert_eq!(out, Ok(None));
        }
        assert_eq!(run(&re, &subject, 0, &small), Ok(vec![]));
        // Within the default limit, but past what a whole call may cost:
        // the required `x` is missing, so the search does not start (no
        // search state was taken: `take_slot` records every search).
        assert_eq!(cache.last, 0);
        let out = exec(
            lin,
            facts,
            &LinearPrefilter::<u8>::none(),
            &subject,
            0,
            &d,
            &mut cache,
            &mut ov,
        );
        assert_eq!(out.unwrap().unwrap().status, MatchStatus::NoMatch);
        assert_eq!(cache.last, 0);
        // With the `x` present the search runs: 602 positions of 19,906
        // states pass what a whole call may cost in either profile, and
        // each position is within either default limit. The match starts
        // past the start offset too.
        for (s, start, want) in [
            ([&[b'a'; 600][..], b"x"].concat(), 0, [0, 601]),
            (
                [&[b'b'; 50][..], &[b'a'; 600][..], b"x"].concat(),
                0,
                [0, 651],
            ),
            ([&[b'a'; 650][..], b"x"].concat(), 30, [30, 651]),
        ] {
            cache.last = 0;
            let out = exec(
                lin,
                facts,
                &LinearPrefilter::<u8>::none(),
                &s,
                start,
                &d,
                &mut cache,
                &mut ov,
            );
            assert_eq!(out.unwrap().unwrap().status, MatchStatus::Matched);
            assert_eq!(ov, want);
            assert_eq!(cache.last, lin.id);
        }
        // A subject short enough to be cheap runs whatever the limit (the
        // pattern needs 101 units, which the hardened profile's smaller
        // default does not leave room for).
        let n = FREE_WORK / 20_000 - 2;
        if n > 100 {
            let short = [&vec![b'a'; n][..], b"x"].concat();
            let out = exec(
                lin,
                facts,
                &LinearPrefilter::<u8>::none(),
                &short,
                0,
                &small,
                &mut cache,
                &mut ov,
            );
            assert_eq!(out.unwrap().unwrap().status, MatchStatus::Matched);
            assert_eq!(ov, [0, n + 1]);
        }
    }

    /// The one-pass entry's required unit check (design 9, `check_required`,
    /// which `engine::exec_native` sets where the profile kept it) answers
    /// as the entry's search: the outcome and the ovector, with it and
    /// without it, at every start offset of subjects with and without the
    /// unit, under the options the entry takes, and as `pcre2_match` does
    /// wherever the entry answers. Under UTF the subject's check comes
    /// first, so an invalid subject without the unit is the UTF error.
    /// Under MATCH_INVALID_UTF an anchored search is the VM's
    /// ([`Linear::usable`]), which the entry declines.
    #[test]
    #[allow(clippy::type_complexity)]
    fn native_entry_required_check_answers_as_the_search() {
        // The native entry's patterns, whose groups CAP would otherwise
        // take from the span (#1288).
        crate::linear::cap_off_for_tests();
        // What the linear engine builds on the first calls, before TIER's window.
        crate::linear::tier_off_for_tests();
        use crate::options::{MATCH_INVALID_UTF, NOTBOL, NOTEMPTY_ATSTART, NOTEOL, UTF};
        let invalid = UTF | MATCH_INVALID_UTF;
        let cases: [(&[u8], u32, u32, &[&[u8]]); 8] = [
            (
                br"^(\w+)=(\d+);",
                0,
                0,
                &[b"key=12;", b"key=12", b"k=1;x", b"=;"],
            ),
            (br"^(a+)(b?)z$", 0, 0, &[b"aabz", b"aab", b"az\n", b"zz"]),
            (
                br"(\d+)-(\d+)",
                0,
                ANCHORED,
                &[b"12-34", b"12-", b"1234", b"x1-2"],
            ),
            (
                br"^(\w+)=(\d+);",
                UTF,
                0,
                &[
                    b"key=12;",
                    b"key=12",
                    b"k\xff=1",
                    b"k=1;\xff",
                    b"\xc3\xa9=1",
                    b"k=1;\xc3\xa9",
                ],
            ),
            (
                br"(\d+)-(\d+)",
                UTF,
                ANCHORED,
                &[b"12-34", b"12\xff34", b"1234", b"\xc3\xa912"],
            ),
            (
                br"^(\w+)=(\d+);",
                invalid,
                0,
                &[
                    b"key=12;",
                    b"key=12;\xff",
                    b"key=12\xff;",
                    b"k\xff=1",
                    b"\xffkey=12;",
                    b"k=1",
                ],
            ),
            (
                br"^(a+)(b?)z$",
                invalid,
                0,
                &[b"aabz", b"aab\xffz", b"aab\xff", b"\xffaz"],
            ),
            (
                br"(\d+)-(\d+)",
                invalid,
                ANCHORED,
                &[b"12-34", b"12\xff34", b"1234", b"\xff12-34"],
            ),
        ];
        // The calls the entry took that lack the unit, by compile options,
        // and those under UTF whose answer is the subject's error.
        let (mut fired, mut utf_fired, mut invalid_fired, mut utf_errors) = (0, 0, 0, 0);
        for (p, copts, mopt, subjects) in cases {
            let re = compile(p, copts);
            let lin = re.program().linear().unwrap();
            let facts = re.program().facts();
            let mo = MatchOptions::with_options(mopt);
            // [`ENTRY_WINDOW`] capture searches build the one-pass table,
            // which the entry runs.
            for _ in 0..ENTRY_WINDOW {
                run(&re, subjects[0], 0, &mo).unwrap();
            }
            for s in subjects {
                for start in 0..=s.len() {
                    for extra in [0, NOTBOL, NOTEOL, NOTEMPTY_ATSTART] {
                        let mo = MatchOptions::with_options(mopt | extra);
                        let mut got = Vec::new();
                        for check in [false, true] {
                            let mut ov = [UNSET; 6];
                            let r = exec_native(lin, facts, s, start, &mo, &mut ov, check);
                            got.push((r, ov));
                        }
                        let what = format!(
                            "{:?} ({copts:#x}) on {:?} at {start}, options {:#x}",
                            String::from_utf8_lossy(p),
                            String::from_utf8_lossy(s),
                            mopt | extra
                        );
                        assert_eq!(
                            got[1], got[0],
                            "{what}: got = with the check, wanted = without"
                        );
                        if copts & MATCH_INVALID_UTF != 0 && mopt & ANCHORED != 0 {
                            assert_eq!(got[0].0, Ok(None), "{what}: the entry declines");
                        }
                        let answer = match got[0] {
                            (Ok(Some(o)), ov) if o.status == MatchStatus::Matched => {
                                Ok(ov.to_vec())
                            }
                            (Ok(Some(_)), _) => Ok(vec![]),
                            (Err(e), _) => Err(e.code),
                            (Ok(None), _) => continue,
                        };
                        assert_eq!(
                            answer,
                            run(&re, s, start, &mo),
                            "{what}: got = the entry's, wanted = the search's"
                        );
                        let lacks = lin.required.is_some_and(|(a, b)| absent(&s[start..], a, b));
                        if !lacks {
                            continue;
                        }
                        if copts & MATCH_INVALID_UTF != 0 {
                            invalid_fired += 1;
                        } else if copts & UTF != 0 {
                            if answer.is_err() {
                                utf_errors += 1;
                            } else {
                                utf_fired += 1;
                            }
                        } else {
                            fired += 1;
                        }
                    }
                }
            }
        }
        for (what, n, least) in [
            ("no UTF", fired, 20),
            ("UTF, no match", utf_fired, 50),
            ("UTF, the subject's error", utf_errors, 20),
            ("MATCH_INVALID_UTF", invalid_fired, 30),
        ] {
            assert!(
                n > least,
                "calls the entry took that lack the unit, {what}: got = {n}, wanted = more than {least}"
            );
        }
        // pcre2test 10.49's answers, with the check, at offset 0 (BADUTFOFFSET
        // at 1, inside U+00E9).
        let utf8 = |n: i32| -> Result<Vec<usize>, i32> { Err(n) };
        let pinned: [(&[u8], u32, u32, &[u8], usize, Result<Vec<usize>, i32>); 14] = [
            (
                br"^(\w+)=(\d+);",
                UTF,
                0,
                b"key=12;",
                0,
                Ok(vec![0, 7, 0, 3, 4, 6]),
            ),
            (br"^(\w+)=(\d+);", UTF, 0, b"key=12", 0, Ok(vec![])),
            (
                br"^(\w+)=(\d+);",
                UTF,
                0,
                b"k\xff=1",
                0,
                utf8(codes::ERROR_UTF8_ERR21),
            ),
            (
                br"^(\w+)=(\d+);",
                UTF,
                0,
                b"k=1;\xff",
                0,
                utf8(codes::ERROR_UTF8_ERR21),
            ),
            (br"^(\w+)=(\d+);", UTF, 0, b"\xc3\xa9=1", 0, Ok(vec![])),
            (
                br"^(\w+)=(\d+);",
                UTF,
                0,
                b"\xc3\xa9=1",
                1,
                utf8(codes::ERROR_BADUTFOFFSET),
            ),
            (
                br"^(\w+)=(\d+);",
                UTF,
                0,
                b"k=1;\xc3\xa9",
                0,
                Ok(vec![0, 4, 0, 1, 2, 3]),
            ),
            (
                br"(\d+)-(\d+)",
                UTF,
                ANCHORED,
                b"12\xff34",
                0,
                utf8(codes::ERROR_UTF8_ERR21),
            ),
            (br"(\d+)-(\d+)", UTF, ANCHORED, b"1234", 0, Ok(vec![])),
            (
                br"^(\w+)=(\d+);",
                invalid,
                0,
                b"key=12;\xff",
                0,
                Ok(vec![0, 7, 0, 3, 4, 6]),
            ),
            (br"^(\w+)=(\d+);", invalid, 0, b"key=12\xff;", 0, Ok(vec![])),
            (br"^(\w+)=(\d+);", invalid, 0, b"k\xff=1", 0, Ok(vec![])),
            (br"^(\w+)=(\d+);", invalid, 0, b"\xffkey=12;", 0, Ok(vec![])),
            (br"^(a+)(b?)z$", invalid, 0, b"aab\xff", 0, Ok(vec![])),
        ];
        for (p, copts, mopt, s, start, want) in pinned {
            let re = compile(p, copts);
            let lin = re.program().linear().unwrap();
            let mo = MatchOptions::with_options(mopt);
            // The sweep's first subject for the pattern matches, and builds
            // the table.
            let warm = cases.iter().find(|c| c.0 == p).unwrap().3[0];
            for _ in 0..ENTRY_WINDOW {
                run(&re, warm, 0, &mo).unwrap();
            }
            let mut ov = [UNSET; 6];
            let got = match exec_native(lin, re.program().facts(), s, start, &mo, &mut ov, true) {
                Ok(Some(o)) if o.status == MatchStatus::Matched => Ok(ov.to_vec()),
                Ok(Some(_)) => Ok(vec![]),
                Ok(None) => panic!(
                    "{:?} on {s:?} at {start}: got = declined, wanted = the entry's answer",
                    String::from_utf8_lossy(p)
                ),
                Err(e) => Err(e.code),
            };
            assert_eq!(
                got,
                want,
                "{:?} ({copts:#x}) on {s:?} at {start}",
                String::from_utf8_lossy(p)
            );
        }
        // A UTF pattern has no unanchored find code (JF1): the entry runs
        // its check only on the one-pass table, from the start offset.
        let re = compile(br"(\d+)-(\d+)", UTF);
        let lin = re.program().linear().unwrap();
        lin.set_entry(lin.regex().unwrap(), true);
        assert!(!lin.entry_finds(), "UTF: got = find code, wanted = none");
        // The gate in front of the entry (`engine::exec_native`) takes the
        // gate's `anchored`, which MATCH_INVALID_UTF clears, not the
        // pattern's anchoring at compile: an anchored search there starts
        // at the first valid fragment, and `abc` matches at 1..4 after an
        // invalid unit (pcre2test 10.49), which a lead checked only at the
        // start offset would rule out.
        let re = compile(b"abc", invalid | ANCHORED);
        let mo = MatchOptions::default();
        for s in [&b"\x80abc"[..], b"\xffabc"] {
            let mut ov = [UNSET; 2];
            let got = re
                .match_native(s, 0, &mo, &mut ov)
                .map(|r| r.map(|o| (o.status, ov)));
            assert!(
                matches!(got, None | Some(Ok((MatchStatus::Matched, [1, 4])))),
                "abc on {s:?}: got = {got:?}, wanted = declined or the match at 1..4"
            );
            assert_eq!(run(&re, s, 0, &mo), Ok(vec![1, 4]), "abc on {s:?}");
        }
    }

    /// The linear engine keeps the VM's required unit only where
    /// `vm::starts::req_check` confirms it over the VM's program
    /// (`Linear::prove_required`): a counted group repeat's unit, which `A`
    /// may leave before the count, and a repeated multi-unit UTF
    /// character's, whose run `A` does not read, are dropped.
    #[test]
    fn an_unconfirmed_required_unit_is_dropped() {
        use crate::options::UTF;
        for (p, options, kept) in [
            (&br"^(\w+)=(\d+);"[..], 0, true),
            (br"^(\w+)=(\d+);", UTF, true),
            (br"(a){2,3}", 0, false),
            (br"\x{100}+", UTF, false),
        ] {
            let name = String::from_utf8_lossy(p);
            let re = compile(p, options);
            assert!(
                re.program().gate().req.is_some(),
                "{name}: the VM's required unit: got = none, wanted = one"
            );
            let got = re.program().linear().unwrap().required.is_some();
            assert_eq!(
                got, kept,
                "{name}: the linear engine's required unit kept: got = {got}, wanted = {kept}"
            );
        }
    }

    /// Under MATCH_INVALID_UTF the one-pass entry's required unit check
    /// stops at the anchored `REQ_CU_MAX` bound (5,000 units), as it does
    /// without (`native_entry_required_check_stops_at_req_cu_max`): the
    /// gate is not anchored there, but the entry runs only a search whose
    /// matches start at the start offset. Before the one-pass table is
    /// built the entry declines a call (`Ok(None)`) unless the check
    /// answers it.
    #[test]
    fn native_entry_required_check_stops_at_req_cu_max_under_invalid_utf() {
        use crate::options::{MATCH_INVALID_UTF, UTF};
        let bound = crate::driver::req_cu_max::<u8>();
        let mo = MatchOptions::default();
        let subject = |n: usize| [&b"x=\xff"[..], &vec![b'1'; n - 3][..]].concat();
        let re = compile(br"^(\w+)=(\d+);", UTF | MATCH_INVALID_UTF);
        let lin = re.program().linear().unwrap();
        let facts = re.program().facts();
        assert!(lin.required.is_some());
        assert!(!re.program().gate().anchored);
        // The entry builds nothing (`Linear::built`): with no automaton it
        // gives the call back. Building it alone leaves the one-pass table
        // to the searches below.
        let mut ov = [UNSET; 6];
        assert!(matches!(
            exec_native(lin, facts, &subject(bound - 1), 0, &mo, &mut ov, true),
            Ok(None)
        ));
        assert!(
            lin.regex.get().is_none(),
            "automaton: got = built by the entry, wanted = not built"
        );
        lin.regex().unwrap();
        for (n, scanned) in [(bound - 1, true), (bound, false), (bound + 1, false)] {
            let mut ov = [UNSET; 6];
            let r = exec_native(lin, facts, &subject(n), 0, &mo, &mut ov, true);
            let got = r.unwrap().map(|o| o.status);
            let want = scanned.then_some(MatchStatus::NoMatch);
            assert_eq!(
                got, want,
                "rest of {n} units: got = {got:?}, wanted = {want:?}"
            );
        }
        // The searches answer as the entry did (the first builds the table).
        for n in [bound - 1, bound, bound + 1] {
            assert_eq!(run(&re, &subject(n), 0, &mo), Ok(vec![]));
        }
    }

    /// The one-pass entry's required unit check scans a rest shorter than
    /// the anchored `REQ_CU_MAX` bound (5,000 units), as
    /// `Gate::check_required` does, and not a longer one, and the entry
    /// answers either as the search. Before the one-pass table is built the
    /// entry declines a call (`Ok(None)`) unless the check answers it, which
    /// shows whether the check ran.
    #[test]
    fn native_entry_required_check_stops_at_req_cu_max() {
        // The native entry's patterns, whose groups CAP would otherwise
        // take from the span (#1288).
        crate::linear::cap_off_for_tests();
        // What the linear engine builds on the first calls, before TIER's window.
        crate::linear::tier_off_for_tests();
        let bound = crate::driver::req_cu_max::<u8>();
        assert_eq!(bound, 5000);
        let mo = MatchOptions::default();
        let subject = |n: usize| [&b"x="[..], &vec![b'1'; n - 2][..]].concat();
        let re = compile(br"^(\w+)=(\d+);", 0);
        let lin = re.program().linear().unwrap();
        let facts = re.program().facts();
        assert!(lin.required.is_some());
        // The entry builds nothing (`Linear::built`): with no automaton it
        // gives the call back. Building it alone leaves the one-pass table
        // to the first capture search.
        let mut ov = [UNSET; 6];
        assert!(matches!(
            exec_native(lin, facts, &subject(bound - 1), 0, &mo, &mut ov, true),
            Ok(None)
        ));
        assert!(
            lin.regex.get().is_none(),
            "automaton: got = built by the entry, wanted = not built"
        );
        lin.regex().unwrap();
        for (n, scanned) in [(bound - 1, true), (bound, false), (bound + 1, false)] {
            let mut ov = [UNSET; 6];
            let r = exec_native(lin, facts, &subject(n), 0, &mo, &mut ov, true);
            let got = r.unwrap().map(|o| o.status);
            let want = scanned.then_some(MatchStatus::NoMatch);
            assert_eq!(
                got, want,
                "rest of {n} units: got = {got:?}, wanted = {want:?}"
            );
        }
        // With the table built the entry answers each call, with the check
        // and without it, as the search does.
        for _ in 0..ENTRY_WINDOW {
            run(&re, b"key=12;", 0, &mo).unwrap();
        }
        for n in [bound - 1, bound, bound + 1, 100 * bound] {
            let s = subject(n);
            let mut got = Vec::new();
            for check in [false, true] {
                let mut ov = [UNSET; 6];
                let r = exec_native(lin, facts, &s, 0, &mo, &mut ov, check);
                got.push((r, ov));
            }
            assert_eq!(
                got[1], got[0],
                "rest of {n} units: got = with the check, wanted = without"
            );
            assert_eq!(
                got[0].0.unwrap().map(|o| o.status),
                Some(MatchStatus::NoMatch)
            );
            assert_eq!(run(&re, &s, 0, &mo), Ok(vec![]));
            // With the unit at the end the entry finds the match either way.
            let s = [&s[..], b";"].concat();
            let mut got = Vec::new();
            for check in [false, true] {
                let mut ov = [UNSET; 6];
                let r = exec_native(lin, facts, &s, 0, &mo, &mut ov, check);
                got.push((r.unwrap().map(|o| o.status), ov));
            }
            let want = [0, n + 1, 0, 1, 2, n];
            assert_eq!(
                got[1],
                got[0],
                "rest of {} units: got = with the check, wanted = without",
                n + 1
            );
            assert_eq!(got[0], (Some(MatchStatus::Matched), want));
            assert_eq!(run(&re, &s, 0, &mo), Ok(want.to_vec()));
        }
    }

    /// #954: a cache bound past the heap limit sends the call to the VM
    /// before the search, so the answer does not depend on what earlier
    /// calls left in the cache: `(*LIMIT_HEAP=1)z(|){2,100}a` on `z`, 100
    /// `b` and `a` gave no match on the first call and HEAPLIMIT on later
    /// ones; libpcre2 gives HEAPLIMIT every time. The calls go past the
    /// TIER window, so the linear engine is built and asked.
    #[test]
    fn heap_limit_answer_does_not_depend_on_earlier_calls() {
        let re = compile(b"(*LIMIT_HEAP=1)z(|){2,100}a", 0);
        let mut subject = b"z".to_vec();
        subject.extend(b"b".repeat(100));
        subject.push(b'a');
        let o = MatchOptions::default();
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
        for call in 0..20 {
            let got = re
                .match_at(&subject, 0, &o, &mut st, &mut ov)
                .map_err(|e| e.code);
            assert_eq!(got.map(|_| ()), Err(codes::ERROR_HEAPLIMIT), "call {call}");
        }
    }

    /// #371: hundreds of groups make the PikeVM's search state their count
    /// times the NFA's states; past the heap limit the VM runs the call
    /// before the search allocates it, and its heap accounting decides.
    #[test]
    fn capture_slots_answer_to_the_heap_limit() {
        let mut cache = Cache::default();
        let mut o = MatchOptions::default();
        o.limits.heap_limit = 1024;
        let d = MatchOptions::default();
        let re = compile("()".repeat(668).as_bytes(), 0);
        let (lin, facts) = (re.program().linear().unwrap(), re.program().facts());
        assert!(runs_linear(&re, &o));
        let mut ov = vec![UNSET; 2 * 669];
        let subject = b"()".repeat(84);
        assert_eq!(
            exec(
                lin,
                facts,
                &LinearPrefilter::<u8>::none(),
                &subject,
                0,
                &o,
                &mut cache,
                &mut ov
            ),
            Ok(None)
        );
        assert!(run(&re, &subject, 0, &o).is_ok());
        // 60 groups under (*LIMIT_HEAP=21), as testinput15.
        let re = compile(
            format!("(*LIMIT_HEAP=21){}", "(a)".repeat(60)).as_bytes(),
            0,
        );
        let (lin, facts) = (re.program().linear().unwrap(), re.program().facts());
        let mut ov = vec![UNSET; 2 * 61];
        let subject = "a".repeat(60);
        assert_eq!(
            exec(
                lin,
                facts,
                &LinearPrefilter::<u8>::none(),
                subject.as_bytes(),
                0,
                &d,
                &mut cache,
                &mut ov
            ),
            Ok(None)
        );
        // Under the default heap limit the linear engine answers.
        let re = compile("(a)".repeat(60).as_bytes(), 0);
        let (lin, facts) = (re.program().linear().unwrap(), re.program().facts());
        let out = exec(
            lin,
            facts,
            &LinearPrefilter::<u8>::none(),
            subject.as_bytes(),
            0,
            &d,
            &mut cache,
            &mut ov,
        );
        assert_eq!(out.unwrap().unwrap().captures, 61);
    }

    /// `check_cache_heap` is the exact check: it passes when the bound fits
    /// the limit, and below it measures, so a small limit still trips.
    #[test]
    fn heap_check_measures_below_the_bound() {
        let re = compile(b"(a|ab)(c|bcd)(d*)", 0);
        let linear = re.program().linear().unwrap();
        let built = linear.regex().unwrap();
        let mut slot = built.slot();
        let (mut b, mut e) = (0, 0);
        assert!(search_of(
            linear,
            built,
            &mut slot,
            &make_input(b"xxabcd", 0, false),
            b"xxabcd",
            false,
            &mut b,
            &mut e
        ));
        let used = slot.cache.memory_usage();
        let kib = |bytes: usize| u32::try_from(bytes / 1024).unwrap();
        assert!(used > 1024 && used < built.shape.bound);
        let budget = |k: u32| Budget::new(u32::MAX, u32::MAX, k);
        // The bound fits: no measurement needed.
        assert_eq!(
            check_cache_heap(
                &budget(kib(built.shape.bound) + 1),
                built,
                built.shape.bound,
                &mut slot
            ),
            Ok(())
        );
        // Between the memory and the bound: measured, and it fits.
        assert_eq!(
            check_cache_heap(&budget(kib(used) + 1), built, built.shape.bound, &mut slot),
            Ok(())
        );
        // Below the memory: measured, and it trips.
        assert_eq!(
            check_cache_heap(&budget(kib(used) - 1), built, built.shape.bound, &mut slot),
            Err(codes::ERROR_HEAPLIMIT)
        );
        assert_eq!(
            check_cache_heap(&budget(0), built, built.shape.bound, &mut slot),
            Err(codes::ERROR_HEAPLIMIT)
        );
        // Through a match: a small automaton passes the search-state check
        // (#371), but its cache bound passes an 8 KiB limit, so the call
        // runs on the VM before the search, whose frames fit, on every
        // call on the match data (#954): the VM's result.
        let re = compile(b"[ab]*a[ab]{12}c", 0);
        let vm = Regex::new_tiered_up(
            b"[ab]*a[ab]{12}c",
            &CompileOptions {
                extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
                ..CompileOptions::default()
            },
        )
        .unwrap();
        let mut o = MatchOptions::default();
        o.limits.heap_limit = 8;
        assert!(runs_linear(&re, &o));
        let mut x = 0x2545_f491u32;
        let mut subject: Vec<u8> = (0..20_000)
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 17;
                x ^= x << 5;
                b"ab"[(x % 2) as usize]
            })
            .collect();
        subject.push(b'c');
        let mut want = [7usize; 2];
        let vm_got = vm.match_at(&subject, 0, &o, &mut MatchState::new(), &mut want);
        assert_eq!(vm_got.as_ref().map(|m| m.status), Ok(MatchStatus::Matched));
        let mut st = MatchState::new();
        for call in 0..3 {
            let mut ov = [7usize; 2];
            let got = re.match_at(&subject, 0, &o, &mut st, &mut ov);
            assert_eq!(
                got.map(|m| m.status),
                Ok(MatchStatus::Matched),
                "call {call}"
            );
            assert_eq!(ov, want, "call {call}");
        }
        // A limit of 0 trips before the search, as upstream's.
        o.limits.heap_limit = 0;
        let mut ov = [7usize; 2];
        let err = re.match_at(&subject, 0, &o, &mut st, &mut ov).unwrap_err();
        assert_eq!(err.code, codes::ERROR_HEAPLIMIT);
        assert_eq!(ov, [7; 2]);
    }

    /// #251: the pattern a match data runs twice in a row gets a search
    /// A state of the match data's own whose caches grew past `ENTRY_BYTES`
    /// is dropped at the next of every `OWN_CHECK` takes from the list, and a
    /// small one stays (the results are the same either way).
    #[test]
    fn a_big_own_state_is_dropped() {
        let flags = crate::options::UTF | crate::options::UCP;
        let d = MatchOptions::default();
        let mut cache = reused();
        let mut run = |re: &Regex, subject: &[u8]| {
            let mut ov = vec![UNSET; 2];
            let (lin, facts) = (re.program().linear().unwrap(), re.program().facts());
            let pf = crate::engine::linear_prefilter(re.program(), re.info());
            let out = exec(lin, facts, &pf, subject, 0, &d, &mut cache, &mut ov);
            assert_eq!(out.unwrap().unwrap().status, MatchStatus::Matched);
            assert_eq!(ov[..2], [0, subject.len()]);
            cache.own.iter().map(|(id, _)| *id).collect::<Vec<u64>>()
        };
        // `\w{20}z`'s state on 20 `é`s is about 700 KiB (`a_big_search_state_is_not_kept`).
        let big = compile(b"\\w{20}z", flags);
        let big_hit = "\u{e9}".repeat(20) + "z";
        let small = compile(b"\\w{2}z", flags);
        let small_hit = "\u{e9}".repeat(2) + "z";
        // Each pattern's first search takes a state of the match data's
        // own (`Linear::first`), and a run in a row keeps it.
        assert_eq!(run(&big, big_hit.as_bytes()), [id_of(&big)]);
        assert_eq!(run(&big, big_hit.as_bytes()), [id_of(&big)]);
        assert_eq!(
            run(&small, small_hit.as_bytes()),
            [id_of(&big), id_of(&small)]
        );
        assert_eq!(
            run(&small, small_hit.as_bytes()),
            [id_of(&big), id_of(&small)]
        );
        // Run in turn, each takes its own state from the list, and every
        // `OWN_CHECK`th take measures it: the big one goes, the small one
        // stays.
        let mut dropped = false;
        for _ in 0..2 * OWN_CHECK {
            let own = run(&big, big_hit.as_bytes());
            dropped |= !own.contains(&id_of(&big));
            assert!(run(&small, small_hit.as_bytes()).contains(&id_of(&small)));
        }
        assert!(dropped, "a big own state is kept");
    }

    /// #251: a pattern the match data runs twice in a row gets a search
    /// state of its own, which it keeps while other patterns run once at a
    /// time (they use their pools) and while up to `OWN_SLOTS - 1` others
    /// get one; the one used longest ago gives its state up to the next.
    /// A pattern's first search gets one too (`Linear::first`), so its
    /// pool makes none. The results are the same either way.
    #[test]
    fn steady_pattern_owns_a_slot() {
        let a = compile(b"(\\d+)-(\\d+)", 0);
        route_off(&a);
        let b = compile(b"[a-z]+", 0);
        meta_only(&b);
        meta_only(&a);
        let (la, lb) = (a.program().linear().unwrap(), b.program().linear().unwrap());
        let d = MatchOptions::default();
        let mut cache = Cache {
            calls: OWN_AFTER,
            ..Cache::default()
        };
        let mut run = |re: &Regex, subject: &[u8], want: [usize; 2]| {
            let mut ov = vec![UNSET; 6];
            let (lin, facts) = (re.program().linear().unwrap(), re.program().facts());
            let pf = crate::engine::linear_prefilter(re.program(), re.info());
            let out = exec(lin, facts, &pf, subject, 0, &d, &mut cache, &mut ov);
            assert_eq!(out.unwrap().unwrap().status, MatchStatus::Matched);
            assert_eq!(ov[..2], want);
            cache.own.iter().map(|(id, _)| *id).collect::<Vec<u64>>()
        };
        // Their first searches, each with a match data of its own, so that
        // the calls below are later searches.
        assert_eq!(run_fresh(&a, b"x12-34"), Some([1, 6]));
        assert_eq!(run_fresh(&b, b"12ab"), Some([2, 4]));
        assert_eq!(run(&a, b"x12-34", [1, 6]), []);
        assert_eq!(run(&a, b"x12-34", [1, 6]), [la.id]);
        assert_eq!(run(&b, b"12ab", [2, 4]), [la.id]);
        assert_eq!(run(&a, b"5-6", [0, 3]), [la.id]);
        assert_eq!(run(&b, b"12ab", [2, 4]), [la.id]);
        assert_eq!(run(&b, b"cd", [0, 2]), [la.id, lb.id]);
        assert_eq!(run(&a, b"7-8", [0, 3]), [lb.id, la.id]);
        // `OWN_SLOTS` more patterns, each run twice: `b`, used longest ago,
        // goes first, then `a`.
        let more: Vec<Regex> = (0..OWN_SLOTS)
            .map(|i| compile(format!("x{i}(y)").as_bytes(), 0))
            .collect();
        more.iter().for_each(meta_only);
        more.iter().for_each(route_off);
        for (i, re) in more.iter().enumerate() {
            let lin = re.program().linear().unwrap();
            let s = format!("-x{i}y");
            // The pattern's first search takes a state of the match data's
            // own, and the next keeps it: the pool makes none.
            assert_eq!(run(re, s.as_bytes(), [1, 4]).last(), Some(&lin.id));
            let owned = run(re, s.as_bytes(), [1, 4]);
            assert_eq!(owned.len(), OWN_SLOTS.min(i + 3));
            assert_eq!(owned.last(), Some(&lin.id));
            assert_eq!(owned.contains(&lb.id), i + 3 <= OWN_SLOTS);
            assert_eq!(owned.contains(&la.id), i + 3 <= OWN_SLOTS + 1);
            assert_eq!(lin.regex().unwrap().meta.creates.load(Ordering::Relaxed), 0);
        }
    }

    /// #1271: a match data made per subject and run a few times on it
    /// (GLib's) takes the pool's state on each call, which stays warm,
    /// rather than a cold one of its own; one past `OWN_AFTER` calls
    /// takes its own.
    #[test]
    fn a_young_match_data_uses_the_pool() {
        let a = compile(b"(\\d+)-(\\d+)", 0);
        route_off(&a);
        meta_only(&a);
        let d = MatchOptions::default();
        let run = |cache: &mut Cache, subject: &[u8], want: [usize; 2]| {
            let mut ov = vec![UNSET; 6];
            let (lin, facts) = (a.program().linear().unwrap(), a.program().facts());
            let pf = crate::engine::linear_prefilter(a.program(), a.info());
            let out = exec(lin, facts, &pf, subject, 0, &d, cache, &mut ov);
            assert_eq!(out.unwrap().unwrap().status, MatchStatus::Matched);
            assert_eq!(ov[..2], want);
            cache.own.len()
        };
        for _ in 0..4 {
            let mut cache = Cache::default();
            for _ in 0..8 {
                assert_eq!(run(&mut cache, b"x12-34", [1, 6]), 0);
            }
        }
        let built = a.program().linear().unwrap().regex().unwrap();
        assert_eq!(built.meta.creates.load(Ordering::Relaxed), 1);
        let mut cache = Cache::default();
        let owned: Vec<usize> = (0..OWN_AFTER + 2)
            .map(|_| run(&mut cache, b"5-6", [0, 3]))
            .collect();
        assert_eq!(owned[OWN_AFTER as usize - 1], 0);
        assert_eq!(owned[OWN_AFTER as usize + 1], 1);
    }

    /// The tries back off where they fail: each search whose tries find no
    /// match doubles how many following searches skip them, and one whose
    /// tries find the match ends that. The results are the same either way.
    #[test]
    fn tries_back_off() {
        let re = compile(b"a(\\d)x", 0);
        route_off(&re);
        meta_only(&re);
        let lin = re.program().linear().unwrap();
        let d = MatchOptions::default();
        let miss = "a1 ".repeat(40);
        let hit = format!("a2x{miss}");
        // A fresh match data each call, as libmodsecurity's: the pattern's
        // pool keeps the state, and with it the backoff.
        let run = |subject: &str| {
            let mut ov = vec![UNSET; 4];
            let out = exec(
                lin,
                re.program().facts(),
                &crate::engine::linear_prefilter(re.program(), re.info()),
                subject.as_bytes(),
                0,
                &d,
                &mut reused(),
                &mut ov,
            )
            .unwrap()
            .unwrap();
            let slot = meta_built(lin.regex().unwrap()).unwrap().slots.get();
            (
                out.status == MatchStatus::Matched,
                ov[0],
                slot.backoff.skip,
                slot.backoff.window,
            )
        };
        // The pattern's first search takes its match data's own state
        // (`Linear::first`), which goes with it: the pool's state, whose
        // backoff the calls after it follow, is untouched.
        assert_eq!(run(&miss), (false, UNSET, 0, 0));
        assert_eq!(run(&miss), (false, UNSET, 1, 1));
        assert_eq!(run(&miss), (false, UNSET, 0, 1));
        assert_eq!(run(&miss), (false, UNSET, 3, 3));
        for skip in (0..3).rev() {
            assert_eq!(run(&hit), (true, 0, skip, 3));
        }
        assert_eq!(run(&hit), (true, 0, 0, 0));
        let many = (0..20).fold(0, |_, _| {
            let mut last = run(&miss);
            while last.2 > 0 {
                last = run(&miss);
            }
            run(&miss).3
        });
        assert_eq!(many, TRIES_SKIP_MAX);
    }

    /// An unanchored search tries the VM's start positions first
    /// (`find`): a match at one of the first tries, one after more failed
    /// tries than `ANCHORED_TRIES` (the unanchored search from the next
    /// position), no position left, and the prefilter's skip, at every
    /// start offset. The results are the VM's.
    #[test]
    fn start_positions() {
        let fails = "b1\n".repeat(ANCHORED_TRIES as usize + 2);
        let cases: [(&[u8], u32, String); 8] = [
            (b"a(\\d)x", 0, "aaa5x".to_string()),
            (b"^a(\\d)", MULTILINE, format!("{fails}a1\nb\na2")),
            (b"^a(\\d)", MULTILINE, fails.clone()),
            (b"a(\\d)x", 0, format!("{}a5x", "a1".repeat(9))),
            (b"[ab](\\d)x", 0, format!("{}b5x a6x", "a1b2".repeat(5))),
            (b"(foo|bar)(\\d)", 0, format!("{}bar7", "fo ba ".repeat(9))),
            (b"(?s).*(\\d)", MULTILINE, "ab\ncd1\n".to_string()),
            (b"^## (.*)$", MULTILINE, format!("# a\n{fails}## b\n## c")),
        ];
        let d = MatchOptions::default();
        for (pattern, options, subject) in cases {
            let re = compile(pattern, options);
            assert!(runs_linear(&re, &d), "{}", String::from_utf8_lossy(pattern));
            let vm = Regex::new_tiered_up(
                pattern,
                &CompileOptions {
                    options,
                    extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
                    ..CompileOptions::default()
                },
            )
            .unwrap();
            // A rest long enough for the tries at the offsets that matter.
            let subject = format!("{subject}\n{}", "-".repeat(TRIES_MIN_REST));
            let s = subject.as_bytes();
            let built = re.program().linear().unwrap().regex().unwrap();
            for start in 0..=s.len() {
                // Every call tries, whatever the last ones found.
                {
                    let mut slot = meta_built(built).unwrap().slots.get();
                    slot.backoff = Backoff::default();
                }
                assert_eq!(
                    run(&re, s, start, &d),
                    run(&vm, s, start, &d),
                    "{} at {start}",
                    String::from_utf8_lossy(pattern)
                );
            }
        }
    }

    /// #954: under MATCH_INVALID_UTF the tries stay for a pattern whose
    /// every match starts at a line start (a multiline `^`), and are left
    /// out where the VM tries only line starts but the automaton's matches
    /// need not start at one (a leading `.*`). A round of tries that finds
    /// no match opens the slot's backoff window, so the window shows
    /// whether they ran.
    #[test]
    fn invalid_utf_tries_follow_the_automatons_line_starts() {
        use crate::options::MATCH_INVALID_UTF;
        // No match, but the units each pattern requires, so the search
        // runs; a group keeps it off the dense DFA.
        let subject = [b"xab\xffyc\n".repeat(15), b"z".repeat(10)].concat();
        let cases: [(&[u8], u32, bool); 2] = [
            (b"^(a)b", MULTILINE | MATCH_INVALID_UTF, true),
            (b"(?:.*?){2}\\B(a|b)c", MATCH_INVALID_UTF, false),
        ];
        for (pattern, options, tried) in cases {
            let re = compile(pattern, options);
            let lin = re.program().linear().unwrap();
            assert!(lin.tries, "{}: no tries", String::from_utf8_lossy(pattern));
            let built = lin.regex().unwrap();
            {
                let mut slot = meta_built(built).unwrap().slots.get();
                slot.backoff = Backoff::default();
            }
            assert_eq!(run(&re, &subject, 0, &MatchOptions::default()), Ok(vec![]));
            let window = meta_built(built).unwrap().slots.get().backoff.window;
            assert_eq!(
                window != 0,
                tried,
                "{}: window {window}",
                String::from_utf8_lossy(pattern)
            );
        }
    }

    /// The tries in UTF mode: a failed try steps over a character's
    /// continuation units (`next_start`), a prefilter candidate inside a
    /// character goes on from its end, and an empty match on a continuation
    /// unit goes on one unit later (`find_utf`), each against the VM at
    /// every offset, on valid subjects and on invalid ones under
    /// MATCH_INVALID_UTF.
    #[test]
    fn utf_start_positions() {
        use crate::options::{MATCH_INVALID_UTF, UTF};
        let pad = "-".repeat(TRIES_MIN_REST);
        let valid: [(&[u8], u32, Vec<u8>); 6] = [
            (
                b"\\x{e9}(\\d)x",
                UTF,
                format!("{}\u{e9}5x{pad}", "\u{e9}1 \u{e9}2 ".repeat(6)).into_bytes(),
            ),
            (
                b"[\\x{e9}\\x{e8}](\\d)x",
                UTF,
                format!("{}\u{e8}5x{pad}", "\u{e9}1\u{e8}2\u{20ac}".repeat(6)).into_bytes(),
            ),
            (
                b"(\\x{20ac}|\\x{e9})(\\d)y",
                UTF,
                format!("{}\u{20ac}7y{pad}", "\u{20ac}\u{e9}1 ".repeat(9)).into_bytes(),
            ),
            (
                b"^\\x{e9}(\\d)",
                UTF | MULTILINE,
                format!("{}\u{e9}1\n{pad}", "\u{e8}\u{e9}2\n".repeat(6)).into_bytes(),
            ),
            (
                b"(foo|bar)(\\d)",
                UTF,
                format!("{}bar7{pad}", "\u{e9}fo \u{20ac}ba ".repeat(9)).into_bytes(),
            ),
            (
                b"\\x{e9}(\\d?)",
                UTF,
                format!("{}\u{e9}{pad}", "\u{e8}\u{e9}a".repeat(9)).into_bytes(),
            ),
        ];
        let mut invalid: Vec<(&[u8], u32, Vec<u8>)> = Vec::new();
        for (p, o, s) in &valid {
            // A stray continuation unit and a truncated character before each
            // `é`.
            let mut bad = Vec::new();
            for (i, &b) in s.iter().enumerate() {
                if b == 0xc3 && i % 3 == 0 {
                    bad.extend_from_slice(b"\x80\xe2\x82");
                }
                bad.push(b);
            }
            invalid.push((p, o | MATCH_INVALID_UTF, bad));
        }
        let d = MatchOptions::default();
        for (pattern, options, s) in valid.into_iter().chain(invalid) {
            let re = compile(pattern, options);
            let vm = Regex::new_tiered_up(
                pattern,
                &CompileOptions {
                    options,
                    extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
                    ..CompileOptions::default()
                },
            )
            .unwrap();
            let lin = re
                .program()
                .linear()
                .unwrap_or_else(|| panic!("{}: not linear", String::from_utf8_lossy(pattern)));
            assert!(lin.tries, "{}: no tries", String::from_utf8_lossy(pattern));
            let built = lin.regex().unwrap();
            for start in 0..=s.len() {
                {
                    let mut slot = meta_built(built).unwrap().slots.get();
                    slot.backoff = Backoff::default();
                }
                assert_eq!(
                    run(&re, &s, start, &d),
                    run(&vm, &s, start, &d),
                    "{} ({options:#x}) at {start}",
                    String::from_utf8_lossy(pattern)
                );
            }
        }
    }

    /// OP1 layer B's one-pass tables come from the VM's program: for the
    /// patterns of tests/linear.rs's three `*_read_from_the_program_match_the_vm`
    /// tests and the PHP shapes, the program was read (`vm_nfa`), the table
    /// built from that read alone passes its checks, and the pattern has
    /// that table. Without the read the integration tests would pass on
    /// meta's NFA ([`onepass::nfa_of`]) and test nothing of layer B.
    #[test]
    fn one_pass_tables_come_from_the_program() {
        use crate::options::{CASELESS, DOTALL, UCP, UTF};
        let cases: [(&[u8], u32); 54] = [
            // one_pass_patterns_read_from_the_program_match_the_vm
            (br"^(abc){1,2}zz", 0),
            (br"(a|b){2,3}c", 0),
            (br"(ab){2,}c", 0),
            (br"(?:(a)b){2,3}?c", 0),
            (br"a(?:b|c|d){2}(.)", 0),
            (br"^(a){0,2}", 0),
            (br"(x[^,]y)", 0),
            (br"(x[^b]y)", CASELESS),
            (br"(abc)", CASELESS),
            (br"(a.c)", 0),
            (br"(a.c)", DOTALL),
            (br"([b-d]x)", 0),
            (br"^(ab)", 0),
            (br"\A(ab)", 0),
            (br"(ab)\z", 0),
            (br"^(ab)$", MULTILINE),
            (br"(a)\b", 0),
            (br"(a)\B", 0),
            (br"(ab|cd)", 0),
            (br"(a|b)(c)", 0),
            (br"(a+?)b", 0),
            // Not read: a counted repeat of one item (below, `unread`).
            (br"(a{2,4})", 0),
            (br"(a{2,4}?)b", 0),
            (br"(a{3})", 0),
            (br"(ab)$", 0),
            (br"(ab)\Z", 0),
            (br"^(https?)://", 0),
            (br"(\d+)-(\d+)", 0),
            (br"([^,]*),", 0),
            (br"(a?)b", 0),
            // utf_one_pass_patterns_read_from_the_program_match_the_vm
            (br"^(\x{c0})$", UTF | CASELESS),
            (br"(\x{100}+)x", UTF),
            (br"([\x{7f}-\x{801}]+)", UTF),
            (br"([\x{ffff}\x{10000}\x{10ffff}])z", UTF),
            (br"([^a]b)", UTF),
            (br"(\x{20ac}|\x{20ad})(\x{1f600})", UTF),
            (br"^([a-z\x{e9}]+)\b", UTF),
            (br"(\x{e9}{2,3})", UTF),
            // unit_dots_read_from_the_program_match_the_vm
            (br"a(.)", UTF),
            (br"(.)(.)", UTF),
            (br"a(.{2})x", UTF),
            (br"a(.+)", UTF),
            (br"(...)", UTF),
            (br"a(.?)b", UTF),
            (br"x(.*?)y", UTF),
            (br"a(\N)", UTF),
            (br"(a.)(.)", UTF),
            (br"a(.{0,2})", UTF),
            // The PHP shapes.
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
        ];
        let _ = UCP;
        // The program read refuses these, so they run on meta's NFA: a repeat of
        // one item that the VM compiles to its own instruction (`Repeat`,
        // `RepeatOne`) where `vm_nodes` reads only some shapes. Listed, so that
        // a change either way is seen.
        let unread: [&[u8]; 6] = [
            br"(a{2,4})",
            br"(\x{100}+)x",
            br"([\x{7f}-\x{801}]+)",
            br"(\x{e9}{2,3})",
            br"a(.+)",
            br"a(.{0,2})",
        ];
        // These are read, but the read's table is refused, so the table is
        // built from meta's NFA.
        let refused: [&[u8]; 2] = [br"(a{2,4}?)b", br"(\x{20ac}|\x{20ad})(\x{1f600})"];
        // These are read, but are not one-pass: meta's capture engine answers.
        let untabled: [&[u8]; 2] = [br"a(.?)b", br"x(.*?)y"];
        for (p, o) in cases {
            let name = String::from_utf8_lossy(p);
            let re = compile(p, o);
            if unread.contains(&p) {
                let lin = re.program().linear().unwrap();
                assert!(
                    lin.vm_nfa().is_none(),
                    "/{name}/: vm_nfa: got = read, wanted = None (update `unread`)"
                );
                continue;
            }
            if refused.contains(&p) {
                let lin = re.program().linear().unwrap();
                let read = lin.vm_nfa();
                let (nodes, start, classes, slots) = read.as_ref().unwrap_or_else(|| {
                    panic!("/{name}/: vm_nfa: got = None, wanted = the program's read")
                });
                assert!(
                    onepass::build_from(nodes, *start, *classes, *slots, lin.facts.newline)
                        .is_none(),
                    "/{name}/: the table from the read: got = built, wanted = refused (update `refused`)"
                );
                assert!(
                    lin.onepass_table().is_some(),
                    "/{name}/: onepass: got = None, wanted = meta's table"
                );
                assert_eq!(
                    lin.table_nfa(),
                    Some(TableNfa::Meta),
                    "/{name}/: the table's NFA"
                );
                continue;
            }
            if untabled.contains(&p) {
                let lin = re.program().linear().unwrap();
                assert!(
                    lin.vm_nfa().is_some(),
                    "/{name}/: vm_nfa: got = None, wanted = the program's read"
                );
                assert!(
                    lin.onepass_table().is_none(),
                    "/{name}/: onepass: got = a table, wanted = None (update `untabled`)"
                );
                continue;
            }
            let lin = re
                .program()
                .linear()
                .unwrap_or_else(|| panic!("/{name}/: got = no linear program, wanted = one"));
            let read = lin.vm_nfa();
            let (nodes, start, classes, slots) = read.as_ref().unwrap_or_else(|| {
                panic!("/{name}/: vm_nfa: got = None, wanted = the program's read")
            });
            assert!(
                onepass::build_from(nodes, *start, *classes, *slots, lin.facts.newline).is_some(),
                "/{name}/: the table from the program's read: got = refused, wanted = built"
            );
            lin.regex()
                .unwrap_or_else(|| panic!("/{name}/: got = no automaton, wanted = one"));
            assert!(
                lin.onepass_table().is_some(),
                "/{name}/: onepass: got = None, wanted = a table"
            );
        }
    }

    #[test]
    fn a_program_the_read_refuses_is_not_copied() {
        // UCP: `vm_nodes::nodes_of` refuses the program before its first
        // instruction, so `set_program` keeps no copy for it.
        let re = compile(br"(\w+)\x{300}", crate::options::UTF | crate::options::UCP);
        let lin = re.program().linear().unwrap();
        assert!(
            lin.vm_prog.is_none(),
            "UTF | UCP: copy: got = kept, wanted = none"
        );
        assert!(
            lin.vm_nfa().is_none(),
            "UTF | UCP: read: got = some, wanted = none"
        );
        let re = compile(br"(ab)c", 0);
        let lin = re.program().linear().unwrap();
        assert!(
            lin.vm_prog.is_some(),
            "(ab)c: copy: got = none, wanted = kept"
        );
        assert!(
            lin.vm_nfa().is_some(),
            "(ab)c: read: got = none, wanted = some"
        );
    }

    /// OP1's table is built on a pattern's [`ENTRY_WINDOW`]th capture search
    /// (`onepass_of`): the ones before it run the meta engine, a match-only
    /// search never asks, and a call asks once however many positions it
    /// tries.
    #[test]
    fn onepass_table_is_built_on_the_window_s_capture_search() {
        // What the linear engine builds on the first calls, before TIER's window.
        crate::linear::tier_off_for_tests();
        // `^(ab)`'s group comes from the span (CAP), whose searches are
        // match-only: this test is about the capture search's.
        affine_tests::set_cap_off(true);
        let opts = MatchOptions::default();
        let table = |re: &Regex| {
            let built = re.program().linear().unwrap().regex().unwrap();
            (
                built.onepass.get().map(Option::is_some),
                built.onepass_asks.load(Ordering::Relaxed),
            )
        };

        // Off the dense DFA, which would answer the match-only searches
        // before `leftmost` reaches the table's guards.
        let re = compile(br"^(ab)", 0);
        meta_only(&re);
        // Match-only searches (an ovector with no room for a group).
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2];
        for _ in 0..3 {
            re.match_at(b"abc", 0, &opts, &mut st, &mut ov).unwrap();
        }
        assert_eq!(ov[..2], [0, 2], "match-only: ovector");
        assert_eq!(
            table(&re),
            (None, 0),
            "after match-only searches: (table, asks)"
        );
        let first = run(&re, b"abc", 0, &opts).unwrap();
        assert_eq!(first, [0, 2, 0, 2], "first capture search: ovector");
        assert_eq!(
            table(&re),
            (None, 1),
            "after one capture search: (table, asks)"
        );
        for n in 2..ENTRY_WINDOW {
            let got = run(&re, b"abc", 0, &opts).unwrap();
            assert_eq!(got, first, "capture search {n}: ovector");
            assert_eq!(
                table(&re),
                (None, n),
                "after {n} capture searches: (table, asks)"
            );
        }
        let last = run(&re, b"abc", 0, &opts).unwrap();
        assert_eq!(last, first, "the window's capture search: ovector");
        assert_eq!(
            table(&re),
            (Some(true), ENTRY_WINDOW),
            "after the window's capture searches: (table, asks)"
        );
        assert_eq!(
            run(&re, b"abc", 0, &opts).unwrap(),
            first,
            "the capture search after the window: ovector"
        );
        assert_eq!(
            table(&re),
            (Some(true), ENTRY_WINDOW),
            "after a capture search past the window: (table, asks)"
        );

        // One call that tries many start positions asks once.
        let re = compile(br"(ab)c", 0);
        meta_only(&re);
        let subject = [b"ab".repeat(200), b"abc".to_vec()].concat();
        for _ in 0..3 {
            re.match_at(&subject, 0, &opts, &mut st, &mut ov).unwrap();
        }
        assert_eq!(ov[..2], [400, 403], "long subject, match-only: ovector");
        assert_eq!(
            table(&re),
            (None, 0),
            "after match-only calls on a long subject: (table, asks)"
        );
        assert_eq!(
            run(&re, &subject, 0, &opts).unwrap(),
            [400, 403, 400, 402],
            "long subject: ovector"
        );
        assert_eq!(
            table(&re),
            (None, 1),
            "after one call on a long subject: (table, asks)"
        );

        // A pattern that is not one-pass has no table once built.
        let re = compile(br"^a(.?)b", 0);
        let first = run(&re, b"axb", 0, &opts).unwrap();
        assert_eq!(first, [0, 3, 1, 2], "no table, first: ovector");
        for n in 2..=ENTRY_WINDOW {
            assert_eq!(
                run(&re, b"axb", 0, &opts).unwrap(),
                first,
                "no table, capture search {n}: ovector"
            );
        }
        assert_eq!(
            table(&re),
            (Some(false), ENTRY_WINDOW),
            "no table, after the window's capture searches: (table, asks)"
        );
    }

    /// OP1: the one-pass table answers as regex-automata's one-pass DFA,
    /// built from the same `Hir` with the meta engine's settings, for every
    /// one-pass pattern of upstream's testinput1, 2, 4 and 5 (with the
    /// options this test models), at every start offset of every subject,
    /// and of the PHP shapes on longer subjects: the match end and every
    /// slot.
    #[test]
    fn onepass_table_answers_as_regex_automata() {
        use regex_automata::dfa::onepass as ra;
        use regex_automata::nfa::thompson::{self, WhichCaptures};
        use regex_automata::util::look::LookMatcher;
        use regex_automata::util::primitives::NonMaxUsize;

        let mut checked = (0usize, 0usize);
        let mut compare = |re: &Regex, subjects: &[Vec<u8>], name: &str| -> bool {
            let Some(lin) = re.program().linear() else {
                return false;
            };
            let Some(built) = lin.regex() else {
                return false;
            };
            let Some(op) = lin.onepass_table() else {
                return false;
            };
            let mut look = LookMatcher::new();
            look.set_line_terminator(lin.facts.newline);
            let nfa = thompson::Compiler::new()
                .configure(
                    thompson::Config::new()
                        .utf8(false)
                        .shrink(false)
                        .which_captures(WhichCaptures::All)
                        .look_matcher(look),
                )
                .build_from_hir(&built.hir)
                .unwrap();
            let dfa = ra::Builder::new()
                .configure(
                    ra::Config::new()
                        .match_kind(MatchKind::LeftmostFirst)
                        .starts_for_each_pattern(true),
                )
                .build_from_nfa(nfa)
                .unwrap_or_else(|e| {
                    panic!("{name}: the table built where regex-automata did not: {e}")
                });
            let mut cache = dfa.create_cache();
            let mut want = vec![None; dfa.get_nfa().group_info().slot_len()];
            checked.0 += 1;
            for s in subjects {
                for start in 0..=s.len() {
                    let input = Input::new(s).range(start..).anchored(Anchored::Yes);
                    let pid = dfa.try_search_slots(&mut cache, &input, &mut want).unwrap();
                    let mut got = [UNSET; onepass::WIDE];
                    let end = if op.slots <= onepass::SLOTS {
                        let mut o = [UNSET; onepass::SLOTS];
                        let e = op.search(s, start, &mut o);
                        got[..onepass::SLOTS].copy_from_slice(&o);
                        e
                    } else {
                        op.search(s, start, &mut got)
                    };
                    let unset = |v: Option<NonMaxUsize>| v.map_or(UNSET, NonMaxUsize::get);
                    let want_end = pid.map(|_| unset(want[1]));
                    assert_eq!(
                        end,
                        want_end,
                        "{name} on {:?} at {start}",
                        String::from_utf8_lossy(s)
                    );
                    if end.is_some() {
                        for k in 0..op.slots {
                            assert_eq!(
                                got[k],
                                unset(want[2 + k]),
                                "{name} slot {k} on {:?} at {start}",
                                String::from_utf8_lossy(s)
                            );
                        }
                    }
                    checked.1 += 1;
                }
            }
            true
        };
        let php: [(&[u8], u32, &[u8]); 6] = [
            (br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#, MULTILINE, b"1.2.3.4 - - [01/Oct/2026:01:02:03 +0000] \"GET /a HTTP/1.1\" 200 512 \"-\"\nx\n5.6.7.8 - - [x] \"P /b c\" 404 1\n"),
            (br"\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}", 0, b"a {{ user|upper }} b {{x}} {{ y| }} {{z }}"),
            (br"(\s+|[{}()\[\];,=>.$-])", 0, b"function f($a, $b) {\n  $a = $b->c[1] + 2;\n}"),
            (br"\[([^\]]+)\]\(([^)]+)\)", 0, b"see [a link](http://x/y) and [b](c d) [e]f"),
            (br"^## (.*)$", MULTILINE, b"# t\n## head one\n\n## two\nx ## no\n"),
            (br"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$", 0, b"https://www.example.org:8080/p/q?x=1"),
        ];
        for (p, o, s) in php {
            // Each has a one-pass table.
            let name = String::from_utf8_lossy(p);
            assert!(
                compare(&compile(p, o), &[s.to_vec()], &name),
                "{name}: no one-pass table"
            );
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
                        "caseless" => crate::options::CASELESS,
                        "multiline" => MULTILINE,
                        "dotall" => crate::options::DOTALL,
                        "extended" => crate::options::EXTENDED,
                        "utf" => crate::options::UTF,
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
                let utf = options & crate::options::UTF != 0;
                let subjects: Vec<Vec<u8>> = block
                    .subjects
                    .iter()
                    .filter_map(|s| s.parsed.as_ref().ok()?.encode(utf).ok())
                    .filter(|s| s.len() <= 200)
                    .collect();
                compare(&re, &subjects, &format!("testinput{file}:{}", block.line));
            }
        }
        assert!(
            checked.0 > 100 && checked.1 > 2_000,
            "tables and searches checked: {checked:?}"
        );
    }

    /// One linear match of `re` on `subject` with a fresh match data's
    /// cache (as a match data made per call has): the match, or `None`.
    /// A match data that has made a call before (on no pattern here), as
    /// PHP's kept one has: a pattern's first search on it takes its own
    /// state (`take_slot`).
    fn reused() -> Cache {
        Cache {
            last: u64::MAX,
            calls: OWN_AFTER,
            ..Cache::default()
        }
    }

    fn run_fresh(re: &Regex, subject: &[u8]) -> Option<[usize; 2]> {
        let mut ov = vec![UNSET; 6];
        let lin = re.program().linear().unwrap();
        let out = exec(
            lin,
            re.program().facts(),
            &LinearPrefilter::<u8>::none(),
            subject,
            0,
            &MatchOptions::default(),
            &mut Cache::default(),
            &mut ov,
        );
        match out.unwrap().unwrap().status {
            MatchStatus::Matched => Some([ov[0], ov[1]]),
            _ => None,
        }
    }

    /// Makes another thread `re`'s first, the owner of its pool, by two
    /// searches of `subject` there, so that this thread's searches ask its
    /// own cache: the pattern's first search takes its match data's own
    /// state ([`Linear::first`]), and the second the pool's, which makes
    /// the thread its owner.
    fn owned_elsewhere(re: &Regex, subject: &[u8]) {
        std::thread::scope(|s| {
            s.spawn(|| {
                run_fresh(re, subject);
                run_fresh(re, subject);
            });
        });
    }

    /// Runs `f` on a thread of its own, so that it starts with an empty
    /// thread cache whichever thread the test harness uses.
    fn on_fresh_thread(f: impl FnOnce() + Send) {
        std::thread::scope(|s| {
            s.spawn(f);
        });
    }

    /// Keeps `re` off the dense DFA (DN1), for the tests of the search
    /// states the meta engine's searches use.
    /// Turns the table route off for `re`, for a test of the meta engine's
    /// searches and their search states.
    fn route_off(re: &Regex) {
        let lin = re.program().linear().unwrap();
        lin.route.set(ROUTE_OFF);
    }

    fn meta_only(re: &Regex) {
        let built = re.program().linear().unwrap().regex().unwrap();
        assert!(
            built.dense.set(None).is_ok(),
            "the dense DFA is built on first use"
        );
    }

    /// The pattern's `Linear` id.
    fn id_of(re: &Regex) -> u64 {
        re.program().linear().unwrap().id
    }

    /// A pattern matched with a fresh match data each call, on a thread
    /// other than its first, borrows its thread's search state from its
    /// first call on, and the thread keeps one for each of 50 patterns used
    /// in turn, as many as their sets hold. The results are the pool's.
    #[test]
    fn a_thread_keeps_search_states_for_fresh_match_data() {
        let res: Vec<Regex> = (0..50)
            .map(|i| compile(format!("^/api/v1/w{i}/[0-9]+$").as_bytes(), 0))
            .collect();
        res.iter().for_each(meta_only);
        for (i, re) in res.iter().enumerate() {
            owned_elsewhere(re, format!("/api/v1/w{i}/1").as_bytes());
        }
        // Tests compiling at the same time take ids too, so the 50 need not
        // be consecutive: a set they fill past its ways keeps its last
        // `WAYS`.
        let mut per_set = [0usize; local::SETS];
        for re in &res {
            per_set[usize::try_from(id_of(re) % local::SETS as u64).unwrap()] += 1;
        }
        let kept: usize = per_set.iter().map(|&n| n.min(local::WAYS)).sum();
        on_fresh_thread(|| {
            assert_eq!(run_fresh(&res[0], b"/api/v1/w0/12"), Some([0, 13]));
            assert_eq!(local::usage().0, 1);
            for _ in 0..3 {
                for (i, re) in res.iter().enumerate() {
                    let path = format!("/api/v1/w{i}/7");
                    assert_eq!(run_fresh(re, path.as_bytes()), Some([0, path.len()]));
                    assert_eq!(run_fresh(re, b"/static/x.png"), None);
                }
            }
            let (n, bytes) = local::usage();
            assert_eq!(n, kept);
            assert!(bytes > 0 && bytes <= local::THREAD_BYTES);
        });
    }

    /// A pattern's entry goes when the pattern does: the thread's next look
    /// in its set drops the state. A pattern compiled later has another id,
    /// so it never finds it.
    #[test]
    fn a_freed_patterns_state_is_dropped() {
        let a = compile(b"(\\d+)-(\\d+)", 0);
        route_off(&a);
        let ia = id_of(&a);
        owned_elsewhere(&a, b"1-2");
        on_fresh_thread(|| {
            assert_eq!(run_fresh(&a, b"x12-34"), Some([1, 6]));
            assert_eq!(local::usage().0, 1);
            assert_eq!(run_fresh(&a, b"x12-34"), Some([1, 6]));
            assert_eq!(local::usage().0, 1);
            drop(a);
            // The next pattern in the same set (ids go out in order).
            let b = loop {
                let b = compile(b"(\\d+)-(\\d+)", 0);
                route_off(&b);
                if id_of(&b) % local::SETS as u64 == ia % local::SETS as u64 {
                    break b;
                }
            };
            owned_elsewhere(&b, b"1-2");
            assert_eq!(run_fresh(&b, b"x5-6"), Some([1, 4]));
            // `a`'s state went before `b`'s entry was made: one entry.
            assert_eq!(local::usage().0, 1);
            assert_eq!(run_fresh(&b, b"x5-6"), Some([1, 4]));
            assert_eq!(local::usage().0, 1);
        });
    }

    /// A fifth live pattern in a set replaces the set's entries in turn: the
    /// count drops by the replaced state's bytes, and a replaced pattern
    /// builds its state again and matches as before.
    #[test]
    fn a_full_set_replaces_its_entries_in_turn() {
        // Five patterns whose states differ in size, all in one set.
        let texts: Vec<String> = (1..=5).map(|k| format!("a[0-9]{{1,{}}}z", 4 * k)).collect();
        let mut res: Vec<Regex> = Vec::new();
        let mut set = None;
        let mut k = 0;
        while res.len() < 5 {
            let re = compile(texts[k].as_bytes(), 0);
            let s = id_of(&re) % local::SETS as u64;
            if *set.get_or_insert(s) == s {
                meta_only(&re);
                res.push(re);
                k += 1;
            }
        }
        let subject = |k: usize| format!("xa{}z", "7".repeat(4 * (k + 1)));
        for (k, re) in res.iter().enumerate() {
            owned_elsewhere(re, subject(k).as_bytes());
        }
        // Each state's bytes, measured alone.
        let sizes: Vec<usize> = (0..5)
            .map(|k| {
                let mut size = 0;
                on_fresh_thread(|| {
                    run_fresh(&res[k], subject(k).as_bytes());
                    size = local::usage().1;
                });
                size
            })
            .collect();
        let want = |k: usize| Some([1, subject(k).len()]);
        on_fresh_thread(|| {
            for (k, re) in res.iter().enumerate().take(4) {
                assert_eq!(run_fresh(re, subject(k).as_bytes()), want(k));
            }
            assert_eq!(local::usage(), (4, sizes[..4].iter().sum()));
            // The fifth replaces the first entry.
            assert_eq!(run_fresh(&res[4], subject(4).as_bytes()), want(4));
            assert_eq!(local::usage(), (4, sizes[1..].iter().sum()));
            // The first builds its state again, replacing the second.
            assert_eq!(run_fresh(&res[0], subject(0).as_bytes()), want(0));
            assert_eq!(
                local::usage(),
                (4, sizes[0] + sizes[2] + sizes[3] + sizes[4])
            );
            assert_eq!(run_fresh(&res[0], b"xa7z"), Some([1, 4]));
            assert_eq!(run_fresh(&res[1], subject(1).as_bytes()), want(1));
        });
    }

    /// Only the pattern's owner ever asks its pool before it has: threads
    /// racing on a fresh pattern each use a state of their own from their
    /// first call, so the pool makes one state, the owner's, and the owner
    /// takes it without a lock on every call.
    #[test]
    fn only_the_owner_asks_a_fresh_patterns_pool() {
        let re = compile(b"(\\d+)-(\\d+)", 0);
        route_off(&re);
        // Built first, with no state: a search racing the build runs on
        // the VM (#1258), which `run_fresh` does not take.
        let built = re.program().linear().unwrap().regex().unwrap();
        assert!(meta_built(built).is_some());
        let start = std::sync::Barrier::new(8);
        std::thread::scope(|s| {
            for _ in 0..8 {
                s.spawn(|| {
                    start.wait();
                    for _ in 0..200 {
                        assert_eq!(run_fresh(&re, b"x12-34"), Some([1, 6]));
                    }
                });
            }
        });
        assert_eq!(built.meta.creates.load(Ordering::Relaxed), 1);
        assert!(built.ready.load(Ordering::Relaxed));
    }

    /// A thread other than the owner whose entry is over a bound asks the
    /// pool only once the owner has: before, it uses a state of the call's
    /// own, so the pool makes none and stays the owner's to take.
    #[test]
    fn no_other_thread_asks_the_pool_before_its_owner() {
        let flags = crate::options::UTF | crate::options::UCP;
        let re = compile(b"\\w{20}z", flags);
        let hit = "\u{e9}".repeat(20) + "z";
        let built = re.program().linear().unwrap().regex().unwrap();
        // An owner that never searches: a thread that takes the pattern
        // (`local::take` answers `Owner`) without asking the pool.
        let id = re.program().linear().unwrap().id;
        on_fresh_thread(|| {
            assert!(matches!(
                local::take(id, built, meta_built(built).unwrap()),
                local::Took::Owner
            ))
        });
        on_fresh_thread(|| {
            // The first call, the pattern's first search on a match data made
            // for it, takes no state of the match data's own (`take_slot`):
            // it builds the thread's, which comes back over ENTRY_BYTES, so
            // the entry turns to the pool.
            assert_eq!(run_fresh(&re, hit.as_bytes()), Some([0, hit.len()]));
            assert_eq!(local::usage(), (0, 0));
            // The calls after it go to the pool's arm, before the owner has:
            // each takes a state of the call's own, not the pool's.
            assert_eq!(run_fresh(&re, hit.as_bytes()), Some([0, hit.len()]));
            assert_eq!(local::usage(), (0, 0));
            assert_eq!(run_fresh(&re, hit.as_bytes()), Some([0, hit.len()]));
        });
        assert_eq!(built.meta.creates.load(Ordering::Relaxed), 0);
        assert!(!built.ready.load(Ordering::Relaxed));
    }

    /// A pattern searched only on match data made per call (Varnish's,
    /// HAProxy's before 3.4) makes one state, its pool's, as before the
    /// first search took the match data's own: that one would go with its
    /// match data and the next call would make the pool's too.
    #[test]
    fn match_data_made_per_call_make_one_state() {
        let re = compile(b"(\\d+)-(\\d+)", 0);
        let built = re.program().linear().unwrap().regex().unwrap();
        for k in 0..4 {
            assert_eq!(run_fresh(&re, b"x12-34"), Some([1, 6]));
            // The first call already takes the pool's state.
            assert_eq!(
                built.meta.creates.load(Ordering::Relaxed),
                1,
                "states the pool made after call {k}"
            );
        }
    }

    /// A pattern's first search on a match data that has made a call before
    /// takes the match data's own state (`Linear::first`), which that match
    /// data keeps for the pattern's turns, so the pool makes none for it. The first thread to ask the
    /// pool after that takes its states there (whose owner it is), with a
    /// match data made per call: it keeps none in its own cache. Another
    /// thread asks its own cache, so that threads keeping one match data
    /// each (HAProxy 3.4's) share no line.
    #[test]
    fn a_patterns_first_thread_uses_its_pool() {
        let a = compile(b"(\\d+)-(\\d+)", 0);
        route_off(&a);
        let b = compile(b"[a-z]+", 0);
        meta_only(&b);
        let mut cache = reused();
        let mut run = |re: &Regex, subject: &[u8]| {
            let mut ov = vec![UNSET; 6];
            let lin = re.program().linear().unwrap();
            let out = exec(
                lin,
                re.program().facts(),
                &LinearPrefilter::<u8>::none(),
                subject,
                0,
                &MatchOptions::default(),
                &mut cache,
                &mut ov,
            );
            assert_eq!(out.unwrap().unwrap().status, MatchStatus::Matched);
        };
        for _ in 0..4 {
            run(&a, b"x12-34");
            run(&b, b"12ab");
            assert_eq!(run_fresh(&a, b"x12-34"), Some([1, 6]));
            assert_eq!(run_fresh(&b, b"12ab"), Some([2, 4]));
        }
        assert_eq!(local::usage(), (0, 0));
        assert_eq!(
            cache.own.iter().map(|(id, _)| *id).collect::<Vec<u64>>(),
            [id_of(&a), id_of(&b)]
        );
        for re in [&a, &b] {
            let built = re.program().linear().unwrap().regex().unwrap();
            assert_eq!(built.meta.creates.load(Ordering::Relaxed), 1);
        }
        std::thread::scope(|s| {
            s.spawn(|| {
                let mut cache = Cache::default();
                for _ in 0..4 {
                    for (re, subject) in [(&a, &b"x12-34"[..]), (&b, b"12ab")] {
                        let mut ov = vec![UNSET; 6];
                        let lin = re.program().linear().unwrap();
                        let out = exec(
                            lin,
                            re.program().facts(),
                            &LinearPrefilter::<u8>::none(),
                            subject,
                            0,
                            &MatchOptions::default(),
                            &mut cache,
                            &mut ov,
                        );
                        assert_eq!(out.unwrap().unwrap().status, MatchStatus::Matched);
                    }
                }
                assert_eq!(local::usage().0, 2);
            });
        });
    }

    /// Every order of `a` steps on one thread and `b` on another, each as
    /// the list of which thread runs each step (`true` for the first).
    fn interleavings(a: usize, b: usize) -> Vec<Vec<bool>> {
        if a == 0 || b == 0 {
            return vec![vec![a > 0; a + b]];
        }
        let mut out = Vec::new();
        for (first, rest) in [
            (true, interleavings(a - 1, b)),
            (false, interleavings(a, b - 1)),
        ] {
            for mut order in rest {
                order.insert(0, first);
                out.push(order);
            }
        }
        out
    }

    /// RG1 (verus/theorems/CS4.md, S-s4-21): one thread's fresh-match-data
    /// searches in every order against another thread's searches and its
    /// replacing of the pattern, by another and then by the same text again
    /// (the allocator is free to put it where the freed one was). Every
    /// search gets the live pattern's results, so no state is lent for a
    /// pattern but its own; the replacement has a new id; and the threads'
    /// entries keep no pattern alive.
    #[test]
    fn a_replaced_pattern_is_seen_in_every_order() {
        use std::sync::mpsc::channel;
        use std::sync::{Arc, Weak};
        let texts: [&[u8]; 3] = [
            b"(\\d+)-(\\d+)",
            b"(a)?([a-z]+)=([a-z]+)",
            b"(a)?([a-z]+)=([a-z]+)",
        ];
        // A whole ovector, so that a state lent for another pattern (with
        // its group count) shows.
        let run = |re: &Regex, subject: &[u8]| {
            let mut ov = vec![UNSET; 8];
            let lin = re.program().linear().unwrap();
            let out = exec(
                lin,
                re.program().facts(),
                &LinearPrefilter::<u8>::none(),
                subject,
                0,
                &MatchOptions::default(),
                &mut Cache::default(),
                &mut ov,
            );
            (out.unwrap().unwrap().status == MatchStatus::Matched).then_some(ov)
        };
        let want = |generation: usize| {
            let u = UNSET;
            if generation == 0 {
                [Some(vec![1, 6, 1, 3, 4, 6, u, u]), None]
            } else {
                [None, Some(vec![0, 5, 0, 1, 1, 2, 3, 5])]
            }
        };
        let search = move |re: &Regex| {
            // Twice each, so that a step's later searches use the state
            // its thread keeps.
            let got = [run(re, b"x12-34"), run(re, b"ab=cd")];
            assert_eq!(got, [run(re, b"x12-34"), run(re, b"ab=cd")]);
            got
        };
        /// The second thread's steps: search, replace, search, replace,
        /// search.
        const B: [bool; 5] = [false, true, false, true, false];
        let orders = interleavings(4, B.len());
        assert_eq!(orders.len(), 126);
        for order in orders {
            let mut generation = 0;
            let mut live = Arc::new(compile(texts[0], 0));
            let mut ids = vec![live.program().linear().unwrap().id];
            let mut gone: Vec<Weak<Regex>> = Vec::new();
            let (to_a, from_main) = channel::<Arc<Regex>>();
            let (to_main, from_a) = channel();
            let a = std::thread::spawn(move || {
                while let Ok(re) = from_main.recv() {
                    to_main.send(search(&re)).unwrap();
                }
            });
            let mut ib = 0;
            for on_a in &order {
                if *on_a {
                    to_a.send(Arc::clone(&live)).unwrap();
                    assert_eq!(
                        from_a.recv().unwrap(),
                        want(generation),
                        "first thread in {order:?}"
                    );
                    continue;
                }
                let replace = B[ib];
                ib += 1;
                if !replace {
                    assert_eq!(
                        search(&live),
                        want(generation),
                        "second thread in {order:?}"
                    );
                    continue;
                }
                gone.push(Arc::downgrade(&live));
                drop(live);
                generation += 1;
                live = Arc::new(compile(texts[generation], 0));
                let id = live.program().linear().unwrap().id;
                assert!(!ids.contains(&id), "an id used again in {order:?}");
                ids.push(id);
            }
            drop(to_a);
            a.join().unwrap();
            assert!(
                gone.iter().all(|w| w.strong_count() == 0),
                "a replaced pattern kept in {order:?}"
            );
            assert!(local::usage().1 <= local::THREAD_BYTES);
        }
    }

    /// A search state over the per-entry bound is not kept: the pattern goes
    /// on using its pool, with the same results, and the thread keeps
    /// nothing. States within it are kept until the next would take the
    /// thread over its bound, and the rest go to the pool. A Unicode `\w`
    /// run's search state grows with the run: about 700 KiB after a search
    /// for `\w{20}z` (over the per-entry bound, under the thread's), and
    /// about 180 KiB for `\w{5}z` (under the per-entry bound; 30 of them are
    /// over the thread's).
    #[test]
    fn a_big_search_state_is_not_kept() {
        let big = compile(b"\\w{50}z", crate::options::UTF | crate::options::UCP);
        let subject = "é".repeat(400);
        owned_elsewhere(&big, subject.as_bytes());
        for _ in 0..4 {
            assert_eq!(run_fresh(&big, subject.as_bytes()), None);
            assert_eq!(local::usage(), (0, 0));
        }
        let hit = "é".repeat(50) + "z";
        assert_eq!(run_fresh(&big, hit.as_bytes()), Some([0, hit.len()]));

        // Over the per-entry bound: the state it comes back with is dropped
        // and the pattern uses its pool from then on.
        let flags = crate::options::UTF | crate::options::UCP;
        let over = compile(b"\\w{20}z", flags);
        let hit = "\u{e9}".repeat(20) + "z";
        owned_elsewhere(&over, hit.as_bytes());
        for _ in 0..4 {
            assert_eq!(run_fresh(&over, hit.as_bytes()), Some([0, hit.len()]));
            assert_eq!(local::usage(), (0, 0));
        }

        // Under it, each is kept until the thread's count would pass
        // THREAD_BYTES; the rest use their pools.
        let res: Vec<Regex> = (0..30).map(|_| compile(b"\\w{5}z", flags)).collect();
        let hit = "\u{e9}".repeat(5) + "z";
        for re in &res {
            owned_elsewhere(re, hit.as_bytes());
        }
        for _ in 0..3 {
            for re in &res {
                assert_eq!(run_fresh(re, hit.as_bytes()), Some([0, hit.len()]));
            }
        }
        let (n, bytes) = local::usage();
        assert!(n > 0 && n < res.len(), "kept {n} of {}", res.len());
        assert!(bytes <= local::THREAD_BYTES, "kept {bytes} bytes");
        assert!(
            bytes > local::THREAD_BYTES - local::ENTRY_BYTES,
            "kept {bytes} bytes"
        );
    }

    /// regex-automata's reverse DFA takes a `\n` after a match for a line
    /// end under any line terminator, so a multiline `$` under another
    /// newline can move an unanchored match's start before the VM's: such a
    /// search runs on the VM, and gets its start (libpcre2's).
    #[test]
    fn a_multiline_dollar_under_another_newline_runs_on_the_vm() {
        // PCRE2_NEWLINE_CR and _NUL, where the `\n` ends no line, then _LF,
        // where it does and the search stays linear.
        for (nl, linear, want) in [(1, false, 2), (6, false, 2), (2, true, 0)] {
            let mut co = CompileOptions::with_options(MULTILINE);
            co.newline = nl;
            let re = Regex::new_tiered_up(b"x*cb$|cb", &co).unwrap();
            assert_eq!(
                run(&re, b"xxcb\n", 0, &MatchOptions::default()),
                Ok(vec![want, 4]),
                "newline {nl}"
            );
            // The dense DFA (DN1) answers on the linear engine under every
            // newline: its reverse start follows the newline.
            let mut ov = vec![UNSET; 2];
            let lin = re.program().linear().unwrap();
            let out = exec(
                lin,
                re.program().facts(),
                &LinearPrefilter::<u8>::none(),
                b"xxcb\n",
                0,
                &MatchOptions::default(),
                &mut Cache::default(),
                &mut ov,
            );
            assert!(out.unwrap().is_some(), "newline {nl}, dense");
            assert_eq!(ov, [want, 4], "newline {nl}, dense");
            // The meta engine's search goes to the VM.
            let meta = Regex::new_tiered_up(b"x*cb$|cb", &co).unwrap();
            meta_only(&meta);
            let out = exec(
                meta.program().linear().unwrap(),
                meta.program().facts(),
                &LinearPrefilter::<u8>::none(),
                b"xxcb\n",
                0,
                &MatchOptions::default(),
                &mut Cache::default(),
                &mut ov,
            );
            assert_eq!(out.unwrap().is_some(), linear, "newline {nl}");
            // Anchored, no reverse search: linear under every newline.
            let out = exec(
                re.program().linear().unwrap(),
                re.program().facts(),
                &LinearPrefilter::<u8>::none(),
                b"xxcb\n",
                2,
                &MatchOptions::with_options(ANCHORED),
                &mut Cache::default(),
                &mut ov,
            );
            assert!(out.unwrap().is_some(), "newline {nl}, anchored");
            assert_eq!(ov, [2, 4]);
        }
    }

    /// The dense gate with the pattern's own prefilter: an unanchored
    /// group-0 search walks the dense DFA when the prefilter can skip, and
    /// the meta engine answers one whose prefilter cannot, except under a
    /// `$` and a newline other than LF. A first search of the second kind
    /// builds no DFA. Which engine answered is read from `cache.last`:
    /// `exec_dense` takes no search state, and the meta engine's
    /// `take_slot` sets it to the pattern's id.
    #[test]
    fn the_dense_gate_asks_whether_the_prefilter_skips() {
        // Returns the search's span and whether the meta engine ran it.
        let search = |re: &Regex, subject: &[u8], options: u32| {
            let (program, lin) = (re.program(), re.program().linear().unwrap());
            let mut cache = Cache::default();
            let mut ov = vec![UNSET; 2];
            let out = exec(
                lin,
                program.facts(),
                &crate::engine::linear_prefilter(program, re.info()),
                subject,
                0,
                &MatchOptions::with_options(options),
                &mut cache,
                &mut ov,
            );
            assert!(out.unwrap().is_some(), "linear");
            assert_ne!(lin.id, 0);
            ((ov[0], ov[1]), cache.last == lin.id)
        };
        let skips = |re: &Regex| re.program().prefilter(re.info()).unwrap().skips(false);
        let built = |re: &Regex| {
            re.program()
                .linear()
                .unwrap()
                .regex()
                .unwrap()
                .dense
                .get()
                .map(Option::is_some)
        };
        let subject = b"to: a.b, user@example.com\n";

        // No prefix and `.com` at an unbounded distance: the prefilter
        // cannot skip. A first, unanchored search builds no DFA and runs on
        // the meta engine.
        let email = compile(b"\\w+@\\w+\\.com", 0);
        assert!(!skips(&email));
        assert_eq!(search(&email, subject, 0), ((9, 25), true));
        assert_eq!(built(&email), Some(false));
        // Built by an anchored search, the DFA still does not take an
        // unanchored one.
        let email = compile(b"\\w+@\\w+\\.com", 0);
        assert_eq!(
            search(&email, b"user@example.com", ANCHORED),
            ((0, 16), false)
        );
        assert_eq!(built(&email), Some(true));
        assert_eq!(search(&email, subject, 0), ((9, 25), true));

        // A prefix set whose four first units are no run (`scans_fast` is
        // false): the prefilter skips, and the dense DFA takes the search.
        let prefixed = compile(b"(?:ab|cd|ef|gh)\\d+", 0);
        assert!(skips(&prefixed));
        assert_eq!(search(&prefixed, b"xx ab cd77 ef", 0), ((6, 10), false));
        assert_eq!(built(&prefixed), Some(true));
        let d = prefixed
            .program()
            .linear()
            .unwrap()
            .regex()
            .unwrap()
            .dense
            .get()
            .unwrap()
            .as_ref()
            .unwrap();
        assert!(!d.scans_fast() && !d.always_anchored);

        // A start that loops on every ASCII unit is a run (`Exit::High`),
        // so the dense DFA takes a search with no prefilter (#1279).
        let high = compile(b"[^\\x00-\\x7f]+", 0);
        let mut long = vec![b'a'; 100];
        long.extend_from_slice(b"\xc3\xa9\xff z");
        assert_eq!(search(&high, &long, 0), ((100, 103), false));
        let d = high
            .program()
            .linear()
            .unwrap()
            .regex()
            .unwrap()
            .dense
            .get()
            .unwrap()
            .as_ref()
            .unwrap();
        assert!(d.scans_fast());
        assert!(d.fwd.runs.iter().any(|x| matches!(x, dense::Exit::High)));
        // So does git grep's in C.UTF-8: led by a class with no ASCII
        // member, it is not wide-led, and its start is the same run (#1266).
        use crate::options::{MATCH_INVALID_UTF, MULTILINE, UCP, UTF};
        let high = compile(
            b"[^\\x00-\\x7f]+",
            UTF | UCP | MULTILINE | MATCH_INVALID_UTF,
        );
        assert!(
            !high
                .program()
                .linear()
                .unwrap()
                .regex()
                .unwrap()
                .shape
                .wide_lead
        );
        assert_eq!(search(&high, &long, 0), ((100, 102), false));
        let d = high
            .program()
            .linear()
            .unwrap()
            .regex()
            .unwrap()
            .dense
            .get()
            .unwrap()
            .as_ref()
            .unwrap();
        assert!(d.scans_fast());
        assert!(d.fwd.runs.iter().any(|x| matches!(x, dense::Exit::High)));

        // A run start keeps the prefilter only when every prefix is at
        // least two units (#1278): `a|bcd` stops at each `a` either way.
        let dense_pf = |re: &Regex, subject: &[u8], span: (usize, usize)| {
            assert_eq!(search(re, subject, 0), (span, false));
            let pf = re.program().prefilter(re.info()).unwrap();
            let d = re
                .program()
                .linear()
                .unwrap()
                .regex()
                .unwrap()
                .dense
                .get()
                .unwrap()
                .as_ref()
                .unwrap();
            assert!(d.scans_fast());
            assert!(dense_prefilter(Some(pf), true, d).is_none());
            dense_prefilter(Some(pf), false, d).is_some()
        };
        let alt = compile(b"timed out|refused|unreachable|reset by peer", 0);
        assert!(dense_pf(&alt, b"retry timed ou: reset by peer", (16, 29)));
        let mixed = compile(b"a|bcd", 0);
        assert!(!dense_pf(&mixed, b"xx bcd a", (3, 6)));

        // A multiline `$` under PCRE2_NEWLINE_CR: the meta engine would
        // hand the search to the VM, so the dense DFA keeps it.
        let mut co = CompileOptions::with_options(MULTILINE);
        co.newline = 1;
        let dollar = Regex::new_tiered_up(b"\\w+@\\w+\\.com$", &co).unwrap();
        assert!(!skips(&dollar));
        assert_eq!(
            search(&dollar, b"to: user@example.com\rx", 0),
            ((4, 20), false)
        );
        assert_eq!(built(&dollar), Some(true));
    }

    /// Which search `exec` runs: the capture search fills the slot's
    /// captures, the match-only search leaves them empty.
    #[test]
    fn match_only_dispatch() {
        let captured = |pattern: &[u8], subject: &[u8], pairs: usize| {
            let re = compile(pattern, 0);
            route_off(&re);
            meta_only(&re);
            let program = re.program();
            let mut cache = reused();
            let mut ov = vec![UNSET; 2 * pairs];
            let lin = program.linear().unwrap();
            let d = MatchOptions::default();
            let out = exec(
                lin,
                program.facts(),
                &LinearPrefilter::<u8>::none(),
                subject,
                0,
                &d,
                &mut cache,
                &mut ov,
            );
            assert_eq!(out.unwrap().unwrap().status, MatchStatus::Matched);
            // The pattern's first search used the match data's own state
            // (`Linear::first`), and the pool made none.
            let built = lin.regex().unwrap();
            assert_eq!(built.meta.creates.load(Ordering::Relaxed), 0);
            assert_eq!(cache.own.len(), 1);
            cache.own[0].1.captures.is_match()
        };
        // Group 0 only, with every group set in every match.
        assert!(!captured(b"a+b", b"xaab", 1));
        assert!(!captured(b"a+b", b"xaab", 5));
        assert!(!captured(b"(a)(b|c)+", b"ab", 1));
        assert!(!captured(b"(a)(b)", b"ab", 0));
        // More pairs, a group that may be unset, a repeated group or a
        // synthetic one: the capture search.
        assert!(captured(b"(a)(b|c)+", b"ab", 2));
        assert!(captured(b"(a)?b", b"ab", 1));
        assert!(captured(b"(a)|b", b"b", 1));
        assert!(captured(b"(?:(a)|(b))", b"a", 1));
        assert!(captured(b"(?|(a)|(b))", b"b", 1));
        assert!(captured(b"(a|)*b", b"ab", 1));
        assert!(captured(b"a$", b"a\n", 1));
        // A copied group standing in for a dropped one (#188 review): the
        // capture counts agree, but group 2 is never set.
        assert!(captured(b"(){2,}(a){0}b", b"b", 1));
        assert!(captured(b"(?:(){2,}(){2,}a|(){2,}(){2,}b)", b"a", 1));
    }

    /// `(a*)*b` against 100,000 `a`s: no match, with steps linear in the
    /// subject (a count, not a clock), one per position. With a
    /// `cb` after them (so the VM's required-unit check lets it try), the
    /// VM runs out of the same match limit at the first position. The
    /// required unit's check before either engine (design 9) is off here, so
    /// that the linear engine takes the call.
    #[test]
    fn catastrophic_pattern_is_linear() {
        let mut o = MatchOptions::default();
        o.limits.match_limit = 1000;
        let re = compile(b"(a*)*b", 0);
        assert!(runs_linear(&re, &o));
        re.program().set_req_profile(crate::engine::REQ_DECIDED);
        let mut scratch = crate::engine::Scratch::default();
        let mut ov = [0usize; 4];
        let mut run = |subject: &[u8], ov: &mut [usize]| {
            let out = crate::engine::exec(&re, subject, 0, &o, &mut scratch, ov, None).unwrap();
            let steps = scratch.linear_steps();
            let positions = subject.len() as u64 + 1;
            assert_eq!(steps, positions);
            out.status
        };
        let mut subject = vec![b'a'; 100_000];
        assert_eq!(run(&subject, &mut ov), MatchStatus::NoMatch);
        subject.extend_from_slice(b"cb");
        assert_eq!(run(&subject, &mut ov), MatchStatus::Matched);
        assert_eq!(ov, [100_001, 100_002, 100_001, 100_001]);

        let vm = Regex::new_tiered_up(
            b"(a*)*b",
            &CompileOptions {
                extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
                ..CompileOptions::default()
            },
        )
        .unwrap();
        let mut st = MatchState::new();
        let e = vm.match_at(&subject, 0, &o, &mut st, &mut ov).unwrap_err();
        assert_eq!(e.code, codes::ERROR_MATCHLIMIT);
    }

    /// The cost before its automaton's part was folded into the shape
    /// (#371): what [`cost_in`] answers as.
    fn cost_of(
        states: usize,
        pairs: usize,
        slots: usize,
        overlap: bool,
        positions: usize,
        budget: &Budget,
    ) -> Cost {
        let bytes = states
            .saturating_mul(slots.saturating_add(1))
            .saturating_mul(STATE_BYTES);
        if budget.check_heap(bytes).is_err() {
            return Cost::Heap;
        }
        // Past COPY_FROM, the slots' copying makes the work at a position
        // unbounded (#1785), as a literal's overlap past OVERLAP_FROM does
        // (#1871).
        let every = states.saturating_mul(1 + slots / 2 / PAIRS_PER_VISIT);
        let per_position = if every > states.saturating_add(COPY_FROM) || overlap {
            usize::MAX
        } else {
            states.saturating_mul(1 + pairs / PAIRS_PER_VISIT)
        };
        if per_position.saturating_mul(positions) <= FREE_WORK {
            Cost::Run
        } else if per_position > budget.match_limit() as usize {
            Cost::Vm
        } else if per_position < SCAN_FROM {
            Cost::Run
        } else if per_position == usize::MAX {
            Cost::Vm
        } else {
            Cost::Scan
        }
    }

    /// A seed for the tests' random values, printed with any failure.
    fn seed() -> u64 {
        use std::hash::{BuildHasher, RandomState};
        RandomState::new().hash_one(0u8) | 1
    }

    /// The next of a xorshift sequence from `s`.
    fn next(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    /// The cost each call answers to is the one computed from its own
    /// limits and subject length, whatever the pattern: [`cost_in`], whose
    /// automaton's part was computed at the build, answers as [`cost_of`]
    /// on built patterns of no to hundreds of groups and a few to
    /// thousands of states, and on shapes of random and extreme sizes,
    /// for a match-only and a capture search, at positions and match and
    /// heap limits on each side of every threshold, and at random ones.
    #[test]
    // Random values are truncated on purpose.
    #[allow(clippy::cast_possible_truncation)]
    fn folded_cost_is_the_cost() {
        let words: Vec<String> = (0..1000).map(|i| format!("word{i}")).collect();
        let alternatives = format!("(?:(x+x+)+y|{})", words.join("|"));
        let patterns: Vec<Vec<u8>> = vec![
            b"abc".to_vec(),
            br"(\w+)=(\d*)".to_vec(),
            b"(?:.{1,100}){100}x".to_vec(),
            "()".repeat(668).into_bytes(),
            "(a)".repeat(60).into_bytes(),
            alternatives.into_bytes(),
        ];
        let facts = compile(b"abc", 0).program().linear().unwrap().facts;
        let mut s = seed();
        let mut shapes: Vec<(String, Shape)> = Vec::new();
        for p in &patterns {
            let re = compile(p, 0);
            let built = re.program().linear().unwrap().regex().unwrap();
            shapes.push((
                String::from_utf8_lossy(&p[..p.len().min(40)]).into_owned(),
                built.shape,
            ));
        }
        for (states, slots) in [
            (0, 0),
            (1, 0),
            (0, 7),
            (usize::MAX, 2),
            (2, usize::MAX),
            (usize::MAX, usize::MAX),
            (FREE_WORK, 2),
            (FREE_WORK + 1, 2),
            (SCAN_FROM - 1, 2),
            (SCAN_FROM, 2),
        ]
        .into_iter()
        .chain((0..200).map(|_| {
            let k = next(&mut s);
            (
                (k >> (k % 64)) as usize,
                (next(&mut s) >> (k % 61)) as usize,
            )
        })) {
            for overlap in [false, true] {
                let shape = shape_of_build(
                    false,
                    states,
                    slots,
                    false,
                    &facts,
                    None,
                    (0, None),
                    false,
                    false,
                    overlap,
                );
                shapes.push((
                    format!("{states} states, {slots} slots, overlap {overlap}"),
                    shape,
                ));
            }
        }
        let mut seen = std::collections::HashSet::new();
        let mut compared = 0;
        for (name, shape) in &shapes {
            for match_only in [false, true] {
                let pairs = if match_only {
                    1
                } else {
                    shape.capture_slots / 2
                };
                let w = if match_only { shape.one } else { shape.all };
                let near = |n: usize| [n.saturating_sub(1), n, n.saturating_add(1)];
                let mut positions: Vec<usize> = [0, 1, 2, 64, 3000, usize::MAX]
                    .into_iter()
                    .chain(near(w.free))
                    .collect();
                positions.push(next(&mut s) as usize);
                let as_u32 = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
                let mut match_limits: Vec<u32> =
                    [0, 1, 1000, crate::defaults::MATCH_LIMIT, u32::MAX]
                        .into_iter()
                        .chain(near(w.per_position).map(as_u32))
                        .collect();
                match_limits.push(next(&mut s) as u32);
                let kib = shape.heap_bytes / 1024;
                let mut heap_limits: Vec<u32> = [0, 1, crate::defaults::HEAP_LIMIT, u32::MAX]
                    .into_iter()
                    .chain(near(kib).map(as_u32))
                    .collect();
                heap_limits.push(next(&mut s) as u32);
                for &n in &positions {
                    for &ml in &match_limits {
                        for &hl in &heap_limits {
                            let budget = Budget::new(ml, 0, hl);
                            let got = cost_in(shape, match_only, n, &budget);
                            let wanted = cost_of(
                                shape.states,
                                pairs,
                                shape.capture_slots,
                                shape.overlap,
                                n,
                                &budget,
                            );
                            assert_eq!(
                                got, wanted,
                                "{name}, match-only {match_only}, {n} positions, limits {ml} {hl}, seed {s}"
                            );
                            seen.insert(format!("{got:?}"));
                            compared += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(
            seen.len(),
            4,
            "costs seen: got = {seen:?}, wanted = all four"
        );
        assert!(
            compared > 50_000,
            "compared: got = {compared}, wanted > 50000"
        );
    }

    /// The checks `usable` made per call before what depends on the
    /// pattern alone was folded into `refuses` and `never`.
    fn usable_unfolded(lin: &Linear, options: &MatchOptions, pattern: &PatternFacts) -> bool {
        let f = &lin.facts;
        let match_limit = pattern.match_limit.map_or(options.limits.match_limit, |l| {
            l.min(options.limits.match_limit)
        });
        let invalid = f.invalid_utf
            && (f.nullable || f.anchored || f.firstline || options.options & ANCHORED != 0);
        let mut refused = PARTIAL_HARD | PARTIAL_SOFT | ENDANCHORED;
        if f.circ {
            refused |= NOTBOL;
        }
        if f.dollar {
            refused |= NOTEOL;
        }
        if f.nullable {
            refused |= NOTEMPTY | NOTEMPTY_ATSTART;
        }
        if f.utf_dot && !f.invalid_utf {
            refused |= NO_UTF_CHECK;
        }
        !(options.options & refused != 0
            || f.nullable && (pattern.notempty || pattern.notempty_atstart)
            || invalid
            || match_limit == 0)
    }

    /// Whether a call runs here is decided as before the pattern's part of
    /// the decision was folded when it was compiled: on patterns with and
    /// without `PCRE2_MATCH_INVALID_UTF`, anchored, `PCRE2_FIRSTLINE`,
    /// matching empty, with `(*NOTEMPTY)` and `(*LIMIT_MATCH=)`, under every
    /// combination of the match options the decision reads and match limits
    /// of 0, 1 and the default.
    #[test]
    fn folded_usable_is_usable() {
        use crate::options::{FIRSTLINE, MATCH_INVALID_UTF, UTF};
        let bits = [
            ANCHORED,
            NOTBOL,
            NOTEOL,
            NOTEMPTY,
            NOTEMPTY_ATSTART,
            NO_UTF_CHECK,
            PARTIAL_SOFT,
            PARTIAL_HARD,
            ENDANCHORED,
        ];
        let mut never = 0;
        let mut differ = 0;
        let mut compared = 0;
        for (p, copts) in [
            (&b"ab"[..], 0),
            (b"a.b", UTF),
            (b"a*", 0),
            (b"^a$", 0),
            (b"(*NOTEMPTY)a*", 0),
            (b"(*LIMIT_MATCH=0)ab", 0),
            (b"(*LIMIT_MATCH=1)ab", 0),
            (b"ab", FIRSTLINE),
        ]
        .into_iter()
        .flat_map(|(p, o)| {
            [
                (p, o),
                (p, o | MATCH_INVALID_UTF),
                (p, o | ANCHORED | MATCH_INVALID_UTF),
            ]
        }) {
            let re = compile(p, copts);
            let Some(lin) = re.program().linear() else {
                continue;
            };
            never += usize::from(lin.never);
            for mask in 0..1u32 << bits.len() {
                let options = bits
                    .iter()
                    .enumerate()
                    .filter(|&(k, _)| mask & (1 << k) != 0)
                    .fold(0, |o, (_, &b)| o | b);
                for ml in [0, 1, crate::defaults::MATCH_LIMIT] {
                    let mut o = MatchOptions::with_options(options);
                    o.limits.match_limit = ml;
                    let got = lin.accepts(&o, re.program().facts());
                    let wanted = usable_unfolded(lin, &o, re.program().facts());
                    assert_eq!(
                        got,
                        wanted,
                        "{} (compile options {copts:#x}), match options {options:#x}, match limit {ml}",
                        String::from_utf8_lossy(p)
                    );
                    differ += usize::from(
                        got != usable_unfolded(lin, &MatchOptions::default(), re.program().facts()),
                    );
                    compared += 1;
                }
            }
        }
        assert!(
            never > 0,
            "patterns that never run here: got = 0, wanted > 0"
        );
        assert!(
            differ > 0,
            "decisions that the options change: got = 0, wanted > 0"
        );
        assert!(
            compared > 10_000,
            "compared: got = {compared}, wanted > 10000"
        );
    }
}
