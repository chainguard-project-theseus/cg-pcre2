//! [`Regex`]: the compiled pattern of the safe API, and the match contract
//! the C ABI layer and every engine code against (design 4.1, 5.3).
//!
//! A `Regex` is immutable once built and is `Send + Sync`: nginx and PHP
//! share one compiled pattern across threads. Per-match memory lives in a
//! [`MatchState`] the caller owns (in C, the match data).
//!
//! `Regex<U>` is generic over the code unit (design 4.9 rule 5): `u8` (the
//! default, the 8-bit library), `u16` or `u32`. Patterns, subjects, the
//! name, mark and callout string tables are all in `U`'s units.

use std::sync::OnceLock;

use crate::Width;
use crate::codes;
use crate::dfa::DfaPattern;
use crate::engine;
use crate::options::{
    CompileOptions, ENDANCHORED, Info, MatchOptions, PARTIAL_HARD, PARTIAL_SOFT,
    PUBLIC_MATCH_OPTIONS, UNSET, USE_OFFSET_LIMIT,
};
use crate::vm::callout::boxed;
use crate::vm::verify::vec_try_reserve_exact;
use crate::vm::{CalloutHandler, CalloutPoint, CodeUnit};

use vstd::prelude::*;

verus! {

/// A compile failure: a PCRE2 (or cg-pcre2) error code and the code-unit offset
/// into the pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompileError {
    /// The error code (`pcre2_get_error_message` turns it into text).
    pub code: i32,
    /// Offset into the pattern, in code units.
    pub offset: usize,
}

/// A match failure other than "no match": a negative PCRE2 error code, and
/// for UTF errors the code-unit offset of the bad character (what
/// `pcre2_get_startchar` reports afterwards; 0 otherwise).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchError {
    /// The negative error code.
    pub code: i32,
    /// Offset of the invalid character for UTF errors, else 0.
    pub offset: usize,
}

/// `e` with its offset cut to `len`, the length of the text it points
/// into (EO1). Upstream's offsets are at most that length; the stages
/// that build them are not each proved to keep it, so the public entry
/// points state it by construction.
pub(crate) fn compile_error_within(e: CompileError, len: usize) -> (r: CompileError)
    ensures
        r.code == e.code,
        r.offset == (if e.offset <= len { e.offset } else { len }),
{
    CompileError { code: e.code, offset: if e.offset <= len { e.offset } else { len } }
}

/// [`compile_error_within`] for a match error and the subject's length.
pub(crate) fn match_error_within(e: MatchError, len: usize) -> (r: MatchError)
    ensures
        r.code == e.code,
        r.offset == (if e.offset <= len { e.offset } else { len }),
{
    MatchError { code: e.code, offset: if e.offset <= len { e.offset } else { len } }
}

/// How a match attempt ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchStatus {
    /// A complete match.
    Matched,
    /// A partial match (`PCRE2_PARTIAL_SOFT`/`HARD`): pair 0 of the ovector
    /// holds the partial span; `pcre2_match` returns `PCRE2_ERROR_PARTIAL`.
    Partial,
    /// No match (`PCRE2_ERROR_NOMATCH`).
    NoMatch,
}

/// The result of [`Regex::match_at`].
///
/// The ovector contract (design 3.3): on `Matched`, the engine writes pairs
/// `0..=capture_count` that fit in the caller's ovector, `UNSET` for unset
/// groups, and leaves later pairs untouched; on `Partial` it writes pair 0;
/// on `NoMatch` it writes nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchOutcome {
    /// How the attempt ended.
    pub status: MatchStatus,
    /// On `Matched`, the highest-numbered group that was set plus one (1
    /// when only group 0 was). It does not depend on the ovector's size:
    /// `pcre2_match` returns 0 when it exceeds the pairs available.
    pub captures: u32,
    /// The last `(*MARK)` name passed (`pcre2_get_mark`), as a code-unit
    /// index into [`Regex::mark_table`]; see [`Regex::mark`].
    pub mark: Option<usize>,
    /// Code-unit offset where the successful match attempt started
    /// (`pcre2_get_startchar`); may differ from `ovector[0]` after `\K`.
    pub startchar: usize,
    /// Leftmost code unit inspected (upstream's `leftchar`).
    pub leftchar: usize,
    /// One past the rightmost code unit inspected (upstream's `rightchar`).
    pub rightchar: usize,
}

/// What the fast route answers ([`Regex::match_fast`]), in the C API's
/// terms: the return code (`ERROR_NOMATCH`, or the pairs set, 0 when they
/// do not all fit in the ovector, which the route has written), the
/// match's start (`pcre2_get_startchar`) and the inspected span.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FastOut {
    /// The return code.
    pub rc: i32,
    /// Where the match started; 0 without a match.
    pub start: usize,
    /// Leftmost code unit inspected.
    pub left: usize,
    /// One past the rightmost code unit inspected.
    pub right: usize,
}

/// Match-time memory a caller reuses across matches (design 4.3). One per
/// thread: matching takes it by `&mut`.
#[derive(Debug, Default)]
pub struct MatchState {
    scratch: engine::Scratch,
}

impl MatchState {
    /// A state that holds no memory yet.
    pub fn new() -> Self {
        Self::default()
    }

    /// Leaves CAP's mark set, as a call that a panic ended before its
    /// caller wrote the groups would (`Regex::match_deferred`).
    #[cfg(any(test, feature = "test-util"))]
    #[doc(hidden)]
    pub fn cap_mark_for_tests(&mut self) {
        self.scratch.cap_mark_for_tests();
    }

    /// The mark the last [`Regex::match_deferred`] left if the matcher
    /// ended it with an error (a callout's negative return, a limit), as
    /// an index into [`Regex::mark_table`] as [`MatchOutcome::mark`] is:
    /// the last mark the matcher ran in the call, as upstream's
    /// interpreter reports after an error (#1763). `None` after any
    /// other call.
    pub fn error_mark(&self) -> Option<usize> {
        self.scratch.error_mark()
    }

    /// Whether the matcher ended the last [`Regex::match_deferred`] with an
    /// error after the call's argument, UTF and heap checks, so that
    /// [`MatchState::error_mark`] is the call's mark. After an error
    /// before them (a UTF error, `PCRE2_ERROR_BADOFFSETLIMIT`, the early
    /// `PCRE2_ERROR_HEAPLIMIT`) it is `false`, and upstream leaves the
    /// match data's mark as an earlier call left it (#1766).
    pub fn error_ran(&self) -> bool {
        self.scratch.error_ran()
    }

    /// Bytes of backtracking memory currently held
    /// (`pcre2_get_match_data_heapframes_size`).
    pub fn heap_size(&self) -> usize {
        self.scratch.heap_size()
    }
}

/// A compiled pattern over code units `U` (design 4.9): `u8` for the
/// 8-bit library, `u16` or `u32` for the others.
#[verifier::reject_recursive_types(U)]
// In this order, on a line of its own: the tier is what every call
// reads first (#1290).
#[repr(C, align(64))]
pub struct Regex<U: CodeUnit = u8> {
    /// The fast compile tier's state and, once the pattern has tiered
    /// up, its full compile ([`engine::Tiered`]).
    tiered: engine::Tiered<U>,
    marks: Box<[U]>,
    pattern: Box<[U]>,
    options: CompileOptions,
    info: Info,
    name_table: Box<[U]>,
    program: engine::Program<U>,
    /// The pattern compiled for `pcre2_dfa_match`, built by the first DFA
    /// match and reused by every later one, from any thread; a build
    /// failure is kept too (design 4.5, #130).
    dfa: OnceLock<Result<Box<DfaPattern<U>>, MatchError>>,
    /// The pattern compiled per branch for partial matches
    /// (`engine::compile_ordered`), built by the first partial match of a
    /// pattern whose program reorders a lookbehind's branches
    /// (`engine::reorders`, #2437); `None` inside if that compile failed.
    ordered: OnceLock<Option<Box<engine::Compiled<U>>>>,
}

/// The pattern a `Regex` was compiled from.
pub closed spec fn regex_pattern<U: CodeUnit>(re: Regex<U>) -> Seq<U> {
    re.pattern@
}

/// The compile settings a `Regex` keeps.
pub closed spec fn regex_options<U: CodeUnit>(re: Regex<U>) -> CompileOptions {
    re.options
}

/// The facts a `Regex` reports (`pcre2_pattern_info`).
pub closed spec fn regex_info<U: CodeUnit>(re: Regex<U>) -> Info {
    re.info
}

/// The pattern was compiled on the fast compile tier (CT1).
pub closed spec fn regex_fast<U: CodeUnit>(re: Regex<U>) -> bool {
    re.tiered.spec_fast()
}

/// Two compiles' facts agree on all but the study's (the first and last
/// code units, the start bitmap, the minimum length, `match_empty`,
/// `jchanged`, `skip_zero_branch`, and the `PCRE2_ANCHORED` the study
/// finds) and the literal facts: what a fast-tier compile shares with its
/// full compile.
pub open spec fn same_basics(a: Info, b: Info) -> bool {
    &&& a.all_options & !crate::options::ANCHORED == b.all_options & !crate::options::ANCHORED
    &&& a.arg_options == b.arg_options
    &&& a.extra_options == b.extra_options
    &&& a.backref_max == b.backref_max
    &&& a.bsr == b.bsr
    &&& a.capture_count == b.capture_count
    &&& a.has_cr_or_lf == b.has_cr_or_lf
    &&& a.match_limit == b.match_limit
    &&& a.depth_limit == b.depth_limit
    &&& a.heap_limit == b.heap_limit
    &&& a.max_lookbehind == b.max_lookbehind
    &&& a.name_count == b.name_count
    &&& a.name_entry_size == b.name_entry_size
    &&& a.newline == b.newline
    &&& a.has_backslash_c == b.has_backslash_c
    &&& a.no_jit == b.no_jit
    &&& a.frame_size == b.frame_size
    &&& a.size == b.size
}

/// [`same_basics`], computed.
fn basics_agree(a: &Info, b: &Info) -> (r: bool)
    ensures
        r == same_basics(*a, *b),
{
    a.all_options & !crate::options::ANCHORED == b.all_options & !crate::options::ANCHORED
        && a.arg_options == b.arg_options && a.extra_options == b.extra_options && a.backref_max == b.backref_max
        && a.bsr == b.bsr && a.capture_count == b.capture_count && a.has_cr_or_lf == b.has_cr_or_lf
        && a.match_limit == b.match_limit && a.depth_limit == b.depth_limit && a.heap_limit == b.heap_limit
        && a.max_lookbehind == b.max_lookbehind && a.name_count == b.name_count
        && a.name_entry_size == b.name_entry_size && a.newline == b.newline
        && a.has_backslash_c == b.has_backslash_c && a.no_jit == b.no_jit && a.frame_size == b.frame_size
        && a.size == b.size
}

/// A `Regex`'s name table.
pub closed spec fn regex_names<U: CodeUnit>(re: Regex<U>) -> Seq<U> {
    re.name_table@
}

/// A `Regex`'s mark table.
pub closed spec fn regex_marks<U: CodeUnit>(re: Regex<U>) -> Seq<U> {
    re.marks@
}

/// An empty DFA cell (`OnceLock::new()`).
#[inline(always)]
fn empty_dfa_cell<U: CodeUnit>() -> OnceLock<Result<Box<DfaPattern<U>>, MatchError>> {
    OnceLock::new()
}

/// An empty cell for the partial match's compile (`OnceLock::new()`).
#[inline(always)]
fn empty_ordered_cell<U: CodeUnit>() -> OnceLock<Option<Box<engine::Compiled<U>>>> {
    OnceLock::new()
}

/// A failed argument check: the code at offset 0.
fn fail(code: i32) -> (r: Result<MatchOutcome, MatchError>)
    ensures
        r == Err::<MatchOutcome, MatchError>(MatchError { code, offset: 0 }),
{
    Err(MatchError { code, offset: 0 })
}

impl<U: CodeUnit> Regex<U> {
    /// Compiles `pattern` (code units; `PCRE2_ZERO_TERMINATED` is the C
    /// layer's business) with `options`.
    ///
    /// Upstream's argument checks run first: undefined option bits (117),
    /// `PCRE2_LITERAL` conflicts (192), then `max_pattern_length` (188).
    pub fn new(pattern: &[U], options: &CompileOptions) -> (r: Result<Regex<U>, CompileError>)
        ensures
            r matches Ok(re) ==> regex_pattern(re) == pattern@,
            r matches Err(e) ==> e.offset <= pattern@.len(),
    {
        options.check_bits()?;
        options.check_length(pattern.len())?;
        let mut options = options.clone();
        options.options = options.effective_options();
        let compiled = match engine::compile(pattern, &options) {
            Ok(c) => c,
            Err(e) => return Err(compile_error_within(e, pattern.len())),
        };
        Self::from_compiled(pattern, options, compiled)
    }

    fn from_compiled(pattern: &[U], options: CompileOptions, compiled: engine::Compiled<U>) -> (r:
        Result<Regex<U>, CompileError>)
        ensures
            r matches Ok(re) ==> regex_pattern(re) == pattern@ && regex_options(re) == options
                && regex_info(re) == compiled.info,
            r matches Err(e) ==> e == (CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }),
    {
        let mut copy = Vec::new();
        if vec_try_reserve_exact(&mut copy, pattern.len()).is_err() {
            return Err(CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 });
        }
        engine::push_units(&mut copy, pattern);
        Ok(
            Regex {
                pattern: boxed(copy),
                options,
                info: compiled.info,
                name_table: compiled.name_table,
                marks: compiled.marks,
                program: compiled.program,
                tiered: engine::Tiered::of(compiled.tier),
                dfa: empty_dfa_cell(),
                ordered: empty_ordered_cell(),
            },
        )
    }

    /// [`Regex::match_with_callout`]'s argument checks, in upstream's
    /// order, then the engine: undefined option bits
    /// (`PCRE2_ERROR_BADOPTION`), `start > subject.len()`
    /// (`PCRE2_ERROR_BADOFFSET`), partial matching with end-anchoring
    /// (`PCRE2_ERROR_BADOPTION`), and an offset limit on a pattern compiled
    /// without `PCRE2_USE_OFFSET_LIMIT` (`PCRE2_ERROR_BADOFFSETLIMIT`).
    #[inline(always)]
    fn match_in(
        &self,
        subject: &[U],
        start: usize,
        options: &MatchOptions,
        state: &mut MatchState,
        ovector: &mut [usize],
        callout: engine::CalloutRef<'_, U>,
    ) -> (r: Result<MatchOutcome, MatchError>)
        ensures
            options.options & !PUBLIC_MATCH_OPTIONS != 0 ==> r == Err::<MatchOutcome, MatchError>(
                MatchError { code: codes::ERROR_BADOPTION, offset: 0 },
            ),
            options.options & !PUBLIC_MATCH_OPTIONS == 0 && start > subject@.len() ==> r == Err::<
                MatchOutcome,
                MatchError,
            >(MatchError { code: codes::ERROR_BADOFFSET, offset: 0 }),
            r matches Err(e) ==> e.offset <= subject@.len(),
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        let opts = options.options;
        // A CAP mark a call left set (one a panic ended before its caller
        // wrote the groups) is not this call's.
        state.scratch.cap_clear();
        state.scratch.clear_error_mark();
        if opts & !PUBLIC_MATCH_OPTIONS != 0 {
            return fail(codes::ERROR_BADOPTION);
        }
        if start > subject.len() {
            return fail(codes::ERROR_BADOFFSET);
        }
        if opts & (PARTIAL_HARD | PARTIAL_SOFT) != 0 && (self.info.all_options | opts)
            & ENDANCHORED != 0 {
            return fail(codes::ERROR_BADOPTION);
        }
        if options.limits.offset_limit != UNSET && self.info.all_options & USE_OFFSET_LIMIT == 0 {
            return fail(codes::ERROR_BADOFFSETLIMIT);
        }
        match engine::exec_in(self, subject, start, options, &mut state.scratch, ovector, callout) {
            Err(e) => Err(match_error_within(e, subject.len())),
            ok => ok,
        }
    }

    /// The compiled program that answers calls now, for the engine: the
    /// full compile once a fast-tier pattern has tiered up.
    #[inline(always)]
    pub(crate) fn program(&self) -> &engine::Program<U> {
        match self.tiered.upgraded() {
            Some(c) => &c.program,
            None => &self.program,
        }
    }

    /// The pattern's compile tier ([`engine::Tiered`]).
    #[inline(always)]
    pub(crate) fn tiered(&self) -> &engine::Tiered<U> {
        &self.tiered
    }

    /// The cell holding the pattern compiled for the DFA, for
    /// [`crate::dfa::dfa_match`]: empty until the first DFA match.
    pub(crate) fn dfa_cache(&self) -> &OnceLock<Result<Box<DfaPattern<U>>, MatchError>> {
        &self.dfa
    }

    /// The cell holding the pattern compiled per branch for partial
    /// matches (`engine::exec_ordered`): empty until the first one.
    pub(crate) fn ordered_cache(&self) -> &OnceLock<Option<Box<engine::Compiled<U>>>> {
        &self.ordered
    }

    /// Whether the pattern's DFA build failed and the failure is kept:
    /// every later `pcre2_dfa_match` on this `Regex` returns it
    /// ([`crate::dfa::dfa_match`]).
    pub fn dfa_failed(&self) -> bool {
        matches!(self.dfa.get(), Some(Err(_)))
    }

    /// Whether [`Regex::match_native`] may answer a call with `options`: the
    /// pattern has native code (made after `pcre2_jit_compile`,
    /// [`Regex::native_ask`], from an `Encoded`, whose code is proved) and the call is
    /// one the entry takes, a test of the pattern and the options alone.
    #[inline(always)]
    pub fn native_may(&self, options: &MatchOptions) -> bool {
        match self.program().linear() {
            Some(l) => l.entry_may(options.options),
            None => false,
        }
    }

    /// [`Regex::native_may`] for a C API match call: `None` when
    /// `pcre2_jit_compile` gave the pattern no mapper (the call goes to the
    /// matcher and asks for nothing), else whether the entry may answer it.
    #[inline(always)]
    pub fn native_may_jit(&self, options: &MatchOptions) -> Option<bool> {
        match self.program().linear() {
            Some(l) => l.entry_may_jit(options.options),
            None => None,
        }
    }

    /// The pattern's native-ready word (`Linear::ready`), one load: whether
    /// the one-pass entry takes a call ([`NativeWord::takes`]), and whether
    /// `pcre2_jit_compile` gave the pattern a mapper ([`NativeWord::mapped`],
    /// [`Regex::native_may_jit`]'s `Some`). It only picks a path: a call it
    /// turns away runs on the matcher, which answers the same (JS3).
    #[inline(always)]
    pub fn native_ready(&self) -> NativeWord {
        // Before `pcre2_jit_compile` no program has a mapper: the call
        // reads no ready word, a line of its own.
        if !self.tiered.jitted() {
            return NativeWord(crate::linear::NO_MAPPER);
        }
        NativeWord(match self.program().linear() {
            Some(l) => l.ready(),
            None => crate::linear::NO_MAPPER,
        })
    }

    /// The lean routes' facts the program decided (`linear::FastFacts`):
    /// whether [`Regex::match_fast`] may answer the pattern's calls with no
    /// group (the dense DFA), and its unanchored search, without testing
    /// the pattern's facts. For tests.
    #[doc(hidden)]
    pub fn lean_facts(&self) -> (bool, bool) {
        let f = engine::fast_facts_of(self.program());
        (f.dense, f.find)
    }

    /// Whether the dense route (kind 7) turns away a call on a rest of
    /// `rest` units before its gate (`Linear::dense_declines`). A routing
    /// hint: the matcher answers such a call the same.
    #[inline(always)]
    pub fn dense_declines(&self, rest: usize) -> bool {
        match self.program().linear() {
            Some(l) => l.dense_declines(rest),
            None => false,
        }
    }

    /// A call after `pcre2_jit_compile` that [`Regex::match_native`] did
    /// not take, on `subject` from `start` with `options`, asks for the
    /// pattern's native code (the C API's matcher path): the eighth such
    /// call decides it from how many the gate ruled out, and later calls
    /// may be the entry's ([`Regex::native_may_jit`]). It may build the
    /// automaton, so it runs where the matcher may. It never changes a
    /// result.
    #[allow(clippy::single_match, clippy::collapsible_match)] // Verus takes `match`, not `if let` or a guard.
    #[inline(always)]
    pub fn native_ask(&self, subject: &[U], start: usize, options: &MatchOptions) {
        match self.program().linear() {
            Some(l) => {
                if l.entry_pending() {
                    engine::ask_entry(self, l, subject, start, options);
                }
            },
            None => {},
        }
    }

    /// [`Regex::match_at`] answered by the pattern's native code alone, with
    /// no search state (the JIT's entry): `None` when this call is not one
    /// it takes ([`Regex::match_at`] then answers it). When it answers, the
    /// outcome and the ovector are [`Regex::match_at`]'s. Callouts never run:
    /// a pattern with callouts has no native code.
    #[inline(always)]
    pub fn match_native(&self, subject: &[U], start: usize, options: &MatchOptions, ovector: &mut [usize]) -> (r: Option<
        Result<MatchOutcome, MatchError>,
    >)
        ensures
            r matches Some(Err(e)) ==> e.offset <= subject@.len(),
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        if options.options & !crate::options::PUBLIC_MATCH_OPTIONS != 0 || start > subject.len() {
            return None;
        }
        if options.limits.offset_limit == UNSET && engine::gate_rejects(self.program(), subject, start, options) {
            return Some(Ok(MatchOutcome {
                status: MatchStatus::NoMatch,
                captures: 0,
                mark: None,
                startchar: 0,
                leftchar: 0,
                rightchar: 0,
            }));
        }
        self.match_native_checked(subject, start, options, ovector)
    }

    /// [`Regex::match_native`] for a caller that has checked the options
    /// and the start itself and asked the gate ([`Regex::native_ready_at`]),
    /// as the C API's match entry does before it gets here: only the offset
    /// limit is tested.
    #[inline(always)]
    pub fn match_native_checked(&self, subject: &[U], start: usize, options: &MatchOptions, ovector: &mut [usize]) -> (r:
        Option<Result<MatchOutcome, MatchError>>)
        requires
            options.options & !crate::options::PUBLIC_MATCH_OPTIONS == 0,
            start <= subject@.len(),
        ensures
            r matches Some(Err(e)) ==> e.offset <= subject@.len(),
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        if options.limits.offset_limit != UNSET {
            return None;
        }
        match engine::exec_native(self, subject, start, options, ovector) {
            Some(Err(e)) => Some(Err(match_error_within(e, subject.len()))),
            other => other,
        }
    }

    /// Whether [`Regex::match_bt_lean`] (BT-E) takes calls: the VM program's
    /// native code was made for a program the entry takes, and its UTF
    /// profile left the entry on. One
    /// load; the C API asks it for a `pcre2_jit_match` call
    /// [`Regex::native_may_jit`] leaves to the matcher.
    #[inline(always)]
    pub fn bt_lean_ready(&self) -> bool {
        engine::bt_lean_ready(self)
    }

    /// [`Regex::match_at`] answered by the backtracking JIT's lean entry
    /// (BT-E): `None` when the call needs the matcher. When it answers, it
    /// answers as the matcher's one native search over every start
    /// (`driver::run_lean`). Callouts never run: a program with native code
    /// has no callout points.
    #[inline(always)]
    pub fn match_bt_lean(
        &self,
        subject: &[U],
        start: usize,
        options: &MatchOptions,
        state: &mut MatchState,
        ovector: &mut [usize],
    ) -> (r: Option<Result<MatchOutcome, MatchError>>)
        ensures
            r matches Some(Err(e)) ==> e.offset <= subject@.len(),
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        engine::exec_bt_lean(self, subject, start, options, &mut state.scratch, ovector)
    }

    /// [`Regex::native_ready`] for a call on `subject` from `start` with
    /// `options`, and whether, once `pcre2_jit_compile`'s window has decided
    /// the entry, the gate rules the call out: it has no match, as the
    /// matcher and the native code would
    /// find. The caller of [`Regex::match_native_checked`] or
    /// [`Regex::match_fast`] asks this first, as neither asks the gate. A
    /// call with an offset limit is never ruled out: both send it to the
    /// matcher, which fails it when the pattern was not compiled with
    /// `PCRE2_USE_OFFSET_LIMIT`.
    #[inline(always)]
    pub fn native_ready_at(&self, subject: &[U], start: usize, options: &MatchOptions) -> (NativeWord, bool)
        requires
            start <= subject@.len(),
    {
        // Before `pcre2_jit_compile`, as [`Regex::native_ready`].
        if !self.tiered.jitted() {
            return (NativeWord(crate::linear::NO_MAPPER), false);
        }
        let (word, rejected) = engine::native_ready_at(self.program(), subject, start, options);
        (NativeWord(word), rejected)
    }

    /// The compact copy of the gate's reject test ([`driver::QuickGate`])
    /// for a cache entry beside the pattern's key: `(decided, copy)`.
    /// `decided` is false until the program that answers calls is final
    /// (no fast tier waiting to tier up) and, after `pcre2_jit_compile`,
    /// the window after it has decided the entry
    /// ([`Regex::native_ready_at`]'s gate-first calls), so a copy made
    /// after `pcre2_jit_compile` skips none of the asks that decide it.
    /// Before `pcre2_jit_compile` there is no ask to skip, and the copy is
    /// decided at once (#1281). A cache entry keeps that copy after a later
    /// `pcre2_jit_compile`, so its calls the copy rules out are not counted
    /// in the window (no gate rejects for the entry's choice, and a later
    /// choice): a cost of a program that matches before it JIT-compiles,
    /// through a match data it keeps, and never a wrong answer. The copy
    /// is `None` when the gate has no anchored lead. A call the copy rules
    /// out has no match, as [`Regex::native_ready_at`]'s gate finds
    /// (`QuickGate::rejects`).
    ///
    /// [`driver::QuickGate`]: crate::driver::QuickGate
    pub fn quick_gate(&self) -> (bool, Option<crate::driver::QuickGate>) {
        if self.tiered.tier().is_some() && self.tiered.upgraded().is_none() {
            return (false, None);
        }
        // Before `pcre2_jit_compile` there is no ask to skip: the matcher
        // tests the gate before anything else (httpd's mod_rewrite, #1281).
        if !self.tiered.jitted() {
            return (true, engine::quick_gate_copy(self.program()));
        }
        engine::quick_gate(self.program())
    }

    /// [`Regex::match_native`] for a call the fast route takes
    /// ([`NativeWord::fast`]) that the gate did not rule out
    /// ([`Regex::native_ready_at`]), with only the checks that depend on
    /// the call (`engine::fast_native`), answered in the C API's terms
    /// ([`FastOut`]): `None` for [`Regex::match_native`]. When it answers,
    /// it answers as [`Regex::match_native`] does, with the ovector written
    /// as the C API records a match. A call with an offset limit is `None`
    /// before the gate, as [`Regex::match_native_checked`] sends it to the
    /// matcher: the matcher fails it when the pattern was not compiled with
    /// `PCRE2_USE_OFFSET_LIMIT`, which the gate's no match would hide.
    #[inline(always)]
    pub fn match_fast(&self, subject: &[U], start: usize, options: &MatchOptions, ovector: &mut [usize]) -> (r: Option<
        FastOut,
    >)
        ensures
            r matches Some(fo) ==> fo.start <= subject@.len(),
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        if start > subject.len() || options.limits.offset_limit != UNSET {
            return None;
        }
        engine::fast_native(self, subject, start, options, ovector)
    }

    /// Number of capture groups (`PCRE2_INFO_CAPTURECOUNT`).
    pub fn capture_count(&self) -> (r: u32)
        ensures
            r == regex_info(*self).capture_count,
    {
        self.info.capture_count
    }

    /// The facts `pcre2_pattern_info` reports: the compile's own (EN1
    /// item 5). A fast-tier pattern's are its full compile's, so a call on
    /// one that has not tiered up tiers it up ([`engine::tier_up`]), and
    /// after a tier-up that ran out of memory they are the fast compile's
    /// (ABI-013) until a later call's succeeds; their basics
    /// ([`same_basics`]) are the compile's own.
    pub fn info(&self) -> (r: &Info)
        ensures
            same_basics(*r, regex_info(*self)),
            !regex_fast(*self) ==> *r == regex_info(*self),
    {
        if let Some(t) = self.tiered.tier() {
            engine::tier_up(self, t, None);
            return self.info_current();
        }
        &self.info
    }

    /// The literal facts the VM's prefilter is built from. A pattern for
    /// the linear engine leaves them out of [`Info::literals`] at compile,
    /// and they are made here from its IR, as the prefilter's build makes
    /// them.
    /// A fast-tier pattern has none until its tier-up, which this makes.
    pub fn literals(&self) -> crate::analysis::literals::Literals {
        if let Some(t) = self.tiered.tier() {
            engine::tier_up(self, t, None);
        }
        let (program, info) = self.active();
        program.literals(info)
    }

    /// The facts of the compile that answers calls now, without tiering
    /// up: a fast-tier pattern's full compile once it has tiered up, else
    /// the compile's own. Their basics ([`same_basics`]: all but the
    /// study's facts and the literal facts) are the compile's own: a full
    /// compile whose basics differed would be passed over (CT1 item 2 says
    /// why none does).
    #[inline(always)]
    pub fn info_current(&self) -> (r: &Info)
        ensures
            same_basics(*r, regex_info(*self)),
            !regex_fast(*self) ==> *r == regex_info(*self),
    {
        if self.tiered.tier().is_none() {
            return &self.info;
        }
        match self.tiered.upgraded() {
            Some(c) => if basics_agree(&c.info, &self.info) {
                &c.info
            } else {
                &self.info
            },
            None => &self.info,
        }
    }

    /// The program and facts of the compile that answers calls now (the
    /// engine's: [`Regex::program`] with its own facts).
    #[inline(always)]
    pub(crate) fn active(&self) -> (&engine::Program<U>, &Info) {
        match self.tiered.upgraded() {
            Some(c) => (&c.program, &c.info),
            None => (&self.program, &self.info),
        }
    }

    /// Whether the pattern was compiled on the fast compile tier.
    #[doc(hidden)]
    pub fn fast_tier(&self) -> bool {
        self.tiered.tier().is_some()
    }

    /// Whether the pattern is on the fast compile tier and has not tiered
    /// up yet.
    #[doc(hidden)]
    pub fn before_tier_up(&self) -> bool {
        self.tiered.in_fast_tier()
    }

    /// Tiers a fast-tier pattern up now, so a test sees its full compile
    /// (a no-op on any other pattern). For tests: the calls answer alike
    /// either way.
    #[doc(hidden)]
    pub fn tier_up_for_tests(&self) {
        if let Some(t) = self.tiered.tier() {
            engine::tier_up(self, t, None);
        }
    }

    /// [`Regex::new`], then tiered up ([`Regex::tier_up_for_tests`]): for the
    /// tests that inspect the full compile (the linear engine, its native
    /// code, the gate).
    #[doc(hidden)]
    pub fn new_tiered_up(pattern: &[U], options: &CompileOptions) -> (r: Result<Regex<U>, CompileError>)
        ensures
            r matches Ok(re) ==> regex_pattern(re) == pattern@,
    {
        let re = Self::new(pattern, options)?;
        re.tier_up_for_tests();
        Ok(re)
    }

    /// The pattern as compiled, for serialization (design 6 rule 10).
    pub fn pattern(&self) -> (r: &[U])
        ensures
            r@ == regex_pattern(*self),
    {
        &self.pattern
    }

    /// The compile options as compiled (`PCRE2_MATCH_INVALID_UTF` already
    /// implies `PCRE2_UTF`), for serialization.
    pub fn options(&self) -> (r: &CompileOptions)
        ensures
            *r == regex_options(*self),
    {
        &self.options
    }

    /// The name table in upstream's layout for the width
    /// (`PCRE2_INFO_NAMETABLE`): [`Info::name_count`] entries of
    /// [`Info::name_entry_size`] code units, each the group number (two
    /// big-endian bytes in the 8-bit library, one unit in the 16- and
    /// 32-bit ones) followed by the NUL-padded name, sorted by name.
    pub fn name_table(&self) -> (r: &[U])
        ensures
            r@ == regex_names(*self),
    {
        &self.name_table
    }

    /// The `(*MARK)` names, each as a length unit, the name and a NUL
    /// ([`MatchOutcome::mark`] indexes the first name unit). A pointer
    /// into this table stays valid as long as the `Regex`.
    pub fn mark_table(&self) -> (r: &[U])
        ensures
            r@ == regex_marks(*self),
    {
        &self.marks
    }

    /// The callout points (`pcre2_callout_enumerate`), in pattern order.
    pub fn callouts(&self) -> &[CalloutPoint<U>] {
        self.program.callouts()
    }

    /// The string callouts, each as its opening delimiter, the text and a
    /// NUL, as upstream stores them. A pointer into this table stays
    /// valid as long as the `Regex`.
    pub fn callout_string_table(&self) -> &[U] {
        &self.program.callout_strings().table
    }

    /// Where the text of string callout `index` (a [`Regex::callouts`]
    /// index) starts in [`Regex::callout_string_table`]; `None` for a
    /// numbered callout.
    pub fn callout_string_start(&self, index: usize) -> Option<usize> {
        match self.program.callout_strings().starts.get(index) {
            Some(s) => *s,
            None => None,
        }
    }

    /// The mark name at `index` (a [`MatchOutcome::mark`] value): `None`
    /// for index 0 or outside the table, otherwise as many units from
    /// `index` as the length unit before it says.
    pub fn mark(&self, index: usize) -> (r: Option<&[U]>)
        ensures
            r matches Some(m) ==> 1 <= index && index + m@.len() <= regex_marks(*self).len()
                && m@ == regex_marks(*self).subrange(index as int, index + m@.len())
                && m@.len() == regex_marks(*self)[index - 1].spec_value(),
    {
        let before = index.checked_sub(1)?;
        let len = self.marks.get(before)?.value();
        let len = usize::try_from(len).ok()?;
        let end = index.checked_add(len)?;
        if end > self.marks.len() {
            return None;
        }
        Some(slice_range(&self.marks, index, end))
    }
}

/// `s[from..to]`.
fn slice_range<T>(s: &[T], from: usize, to: usize) -> (r: &[T])
    requires
        from <= to <= s@.len(),
    ensures
        r@ == s@.subrange(from as int, to as int),
{
    vstd::slice::slice_subrange(s, from, to)
}


impl<U: CodeUnit> Regex<U> {
    /// Runs one match of `subject` starting at code-unit offset `start`,
    /// writing captures to `ovector` (pairs of offsets; see
    /// [`MatchOutcome`] for what is written).
    ///
    /// Upstream's argument checks run first, in upstream's order: undefined
    /// option bits (`PCRE2_ERROR_BADOPTION`), `start > subject.len()`
    /// (`PCRE2_ERROR_BADOFFSET`), partial matching with end-anchoring
    /// (`PCRE2_ERROR_BADOPTION`), and an offset limit on a pattern compiled
    /// without `PCRE2_USE_OFFSET_LIMIT` (`PCRE2_ERROR_BADOFFSETLIMIT`).
    pub fn match_at(
        &self,
        subject: &[U],
        start: usize,
        options: &MatchOptions,
        state: &mut MatchState,
        ovector: &mut [usize],
    ) -> (r: Result<MatchOutcome, MatchError>)
        ensures
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        self.match_with_callout(subject, start, options, state, ovector, None)
    }

    /// [`Regex::match_at`] with a callout handler (`pcre2_set_callout`),
    /// called at each callout point the match passes (`(?C)` items, and
    /// every item with `PCRE2_AUTO_CALLOUT`). The block's `mark` indexes
    /// [`Regex::mark_table`] and its `index` [`Regex::callouts`]. Without a
    /// handler, callout points do nothing.
    pub fn match_with_callout(
        &self,
        subject: &[U],
        start: usize,
        options: &MatchOptions,
        state: &mut MatchState,
        ovector: &mut [usize],
        callout: Option<&mut dyn CalloutHandler<U>>,
    ) -> (r: Result<MatchOutcome, MatchError>)
        ensures
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        let r = self.match_deferred(subject, start, options, state, ovector, callout);
        self.finish_deferred(state, &r, ovector, subject)?;
        r
    }

    /// [`Regex::match_with_callout`], but for a match whose groups the
    /// linear engine takes from its span (CAP) the call writes pair 0
    /// alone and leaves [`Regex::deferred_pending`] set: the caller writes
    /// the groups with [`Regex::write_deferred`]. The C API does so after
    /// it records the call, where nothing else is live, so that the
    /// matcher's code is as it is without CAP for every other pattern.
    #[doc(hidden)]
    pub fn match_deferred(
        &self,
        subject: &[U],
        start: usize,
        options: &MatchOptions,
        state: &mut MatchState,
        ovector: &mut [usize],
        callout: Option<&mut dyn CalloutHandler<U>>,
    ) -> (r: Result<MatchOutcome, MatchError>)
        ensures
            options.options & !PUBLIC_MATCH_OPTIONS != 0 ==> r == Err::<MatchOutcome, MatchError>(
                MatchError { code: codes::ERROR_BADOPTION, offset: 0 },
            ),
            options.options & !PUBLIC_MATCH_OPTIONS == 0 && start > subject@.len() ==> r == Err::<
                MatchOutcome,
                MatchError,
            >(MatchError { code: codes::ERROR_BADOFFSET, offset: 0 }),
            r matches Err(e) ==> e.offset <= subject@.len(),
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        self.match_in(subject, start, options, state, ovector, engine::CalloutRef::new(callout))
    }

    /// Whether the last [`Regex::match_deferred`] left groups for
    /// [`Regex::write_deferred`].
    #[doc(hidden)]
    #[inline(always)]
    pub fn deferred_pending(&self, state: &MatchState) -> bool {
        state.scratch.cap_pending()
    }

    /// [`Regex::match_with_callout`]'s end: the groups [`Regex::match_deferred`]
    /// left for the call whose result is `r`, if it left any
    /// ([`Regex::write_deferred`]).
    // (`match`, not `matches!`: the forms Verus specifies.)
    #[allow(clippy::match_like_matches_macro)]
    fn finish_deferred(
        &self,
        state: &mut MatchState,
        r: &Result<MatchOutcome, MatchError>,
        ovector: &mut [usize],
        subject: &[U],
    ) -> (e: Result<(), MatchError>)
        ensures
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        if !self.deferred_pending(state) {
            return Ok(());
        }
        let matched = match r {
            Ok(o) => match o.status {
                MatchStatus::Matched => true,
                _ => false,
            },
            Err(_) => false,
        };
        self.write_deferred(state, matched, ovector, subject)
    }

    /// Writes the groups [`Regex::match_deferred`] left, from the span in
    /// pair 0 of `ovector` and `subject`, when the call `matched`, and
    /// clears the mark; every group within the subject.
    #[doc(hidden)]
    pub fn write_deferred(&self, state: &mut MatchState, matched: bool, ovector: &mut [usize], subject: &[U]) -> (r: Result<
        (),
        MatchError,
    >)
        ensures
            crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
    {
        engine::cap_done(self, &mut state.scratch, matched, ovector, subject)
    }
}
/// A pattern's native-ready word ([`Regex::native_ready`]), read once a
/// call: whether its native code takes a call ([`NativeWord::takes`]), or
/// its fast route ([`NativeWord::fast`]), and else whether it has a mapper
/// ([`NativeWord::mapped`]). A routing hint, with no contract: a call it
/// sends to the native code is checked there again, and one it turns away
/// runs on the matcher, which answers the same (JS3). The C API's tests (`jit.rs`) check it against
/// [`Regex::native_may`] at each change of the entry.
#[derive(Clone, Copy, Debug)]
pub struct NativeWord(u64);

impl NativeWord {
    /// Whether the entry takes a call with the options `opts`.
    #[inline(always)]
    pub fn takes(self, opts: u32) -> bool {
        #[allow(clippy::cast_possible_truncation)]
        let (mask, want) = (self.0 as u32, (self.0 >> 32u64) as u32);
        opts & mask == want
    }

    /// [`Regex::native_may_jit`] is `Some`: `pcre2_jit_compile` gave the
    /// pattern a mapper.
    #[inline(always)]
    pub fn mapped(self) -> bool {
        // `NO_MAPPER`'s bit is in no other word: one bit test.
        self.0 & crate::linear::NO_MAPPER == 0
    }

    /// Whether the fast route takes a call with the options `opts`
    /// ([`Regex::match_fast`] first): the entry is of kind 5 or 6, its
    /// route has sent no call back, and the entry takes the call. Such a
    /// word has `FAST` in its wanted half, which no options word has, so
    /// [`NativeWord::takes`] turns its calls away; this tests that bit
    /// first, so a call [`NativeWord::takes`] turns away from any other
    /// word pays one bit test.
    #[inline(always)]
    pub fn fast(self, opts: u32) -> bool {
        self.0 & crate::linear::FAST != 0 && NativeWord(self.0 & !(crate::linear::FAST | crate::linear::DENSE)).takes(opts)
    }

    /// Whether the word is the dense route's (kind 7): the entry takes none
    /// of its calls, so a call the fast route gives back goes to the
    /// matcher without the entry's call.
    #[inline(always)]
    pub fn dense(self) -> bool {
        self.0 & crate::linear::DENSE != 0
    }
}

impl<U: CodeUnit> Regex<U> {
    /// Records `mapper` for the pattern's native code (`pcre2_jit_compile`,
    /// design 4.7): on aarch64, the one-pass table's and the dense DFA's,
    /// which later calls make ([`Regex::native_ask`], and the searches
    /// that run them); and on any 8-bit pattern, the VM program's
    /// backtracking code (`vm::bt`), which the second match call after
    /// this that reaches the VM makes. Whether the pattern runs on the
    /// linear engine. Results never depend on it.
    #[allow(clippy::single_match)] // Verus takes `match`, not `if let`.
    pub fn jit_compile(&self, mapper: &'static dyn crate::linear::native::Mapper) -> bool {
        // Before any mapper is recorded, so that a call that sees a mapper
        // set has seen this too (`Regex::native_ready`).
        self.tiered.set_jitted();
        // A fast-tier pattern keeps the mapper for its full compile, which
        // its tier-up hands it to; its own program makes no native code.
        // A tier-up that set its compile after `fast_state` read the cell
        // may have handed on before this records: the fence (paired with
        // `vm::bt::hand_on`'s) makes the second read see that compile, which
        // then takes the mapper below.
        match self.tiered.fast_state() {
            Some(t) => {
                t.jit().record(mapper);
                std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
                if self.tiered.upgraded().is_none() {
                    return false;
                }
            },
            None => {},
        }
        let program = self.program();
        match program.vm() {
            Some(vm) => vm.bt_cell().record(mapper),
            None => {},
        }
        match program.linear() {
            Some(l) => {
                l.jit(mapper);
                true
            },
            None => false,
        }
    }

    /// Whether the VM program's backtracking code (`vm::bt`) was made:
    /// `None` before a call made or refused it, `Some(false)` when it was
    /// refused (another width, memo points, a program layer 1 does not
    /// encode, or a checker refused it).
    pub fn bt_native(&self) -> Option<bool> {
        match self.program().vm() {
            Some(vm) => vm.bt_cell().made(),
            None => None,
        }
    }
}

} // verus!

impl<U: CodeUnit> Regex<U> {
    /// The named groups as (group number, name) pairs, in table order.
    pub fn names(&self) -> impl Iterator<Item = (u16, &[U])> {
        // Units the group number takes (upstream's `IMM2_SIZE`).
        let head = if U::WIDTH == Width::W8 { 2 } else { 1 };
        let size = usize::try_from(self.info.name_entry_size).unwrap_or(0);
        let entries = if size <= head {
            &[][..]
        } else {
            &self.name_table[..]
        };
        entries.chunks_exact(size.max(1)).filter_map(move |e| {
            let (num, rest) = e.split_at_checked(head)?;
            let group = num
                .iter()
                .try_fold(0u32, |n, u| n.checked_mul(256)?.checked_add(u.value()))?;
            let end = rest
                .iter()
                .position(|u| u.value() == 0)
                .unwrap_or(rest.len());
            Some((u16::try_from(group).ok()?, rest.get(..end)?))
        })
    }
}

impl Regex {
    /// A `Regex` with no program, for tests of the layers above the engine
    /// (the C ABI's object handling). Matching it reaches the engine like
    /// any other pattern. Built only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn for_tests(pattern: &[u8], options: &CompileOptions, capture_count: u32) -> Regex {
        let options = CompileOptions {
            options: options.effective_options(),
            ..options.clone()
        };
        let info = Info {
            all_options: options.options,
            arg_options: options.options,
            extra_options: options.extra_options,
            capture_count,
            newline: options.newline,
            bsr: options.bsr,
            ..Info::default()
        };
        Regex {
            pattern: pattern.into(),
            options,
            info,
            name_table: Box::default(),
            marks: Box::default(),
            program: engine::Program::default(),
            tiered: engine::Tiered::of(None),
            dfa: OnceLock::new(),
            ordered: OnceLock::new(),
        }
    }

    /// The backtracking JIT's native answer for one attempt at `at` with
    /// `calls` as its credit (`vm::bt::probe`): `None` for no code or a
    /// bail. Built only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_attempt(&self, subject: &[u8], at: usize, calls: u32) -> Option<Option<Vec<usize>>> {
        crate::vm::bt::probe(self.program().vm()?, subject, at, calls)
    }

    /// The backtracking JIT's native code for one attempt at `at`, run
    /// without the check that keeps a UTF subject with a unit at or above
    /// 0x80 off it (`vm::bt::probe_raw`): the status the code returned
    /// (0 no match, 1 a match, any other a bail) and the match. `None` for
    /// no code. Built only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_attempt_raw(
        &self,
        subject: &[u8],
        at: usize,
        calls: u32,
    ) -> Option<(usize, Option<Vec<usize>>)> {
        crate::vm::bt::probe_raw(self.program().vm()?, subject, at, at, calls)
            .map(|(status, _, found)| (status, found))
    }

    /// The backtracking JIT's native search over the starts `at..=hi`,
    /// run as [`Regex::bt_attempt_raw`] runs an attempt: the status, the
    /// block's `B_AT` (the matching attempt's start for status 1, the start
    /// to resume from for status 3) and the match. `None` for no code.
    /// Built only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_search_raw(
        &self,
        subject: &[u8],
        at: usize,
        hi: usize,
        calls: u32,
    ) -> Option<(usize, usize, Option<Vec<usize>>)> {
        crate::vm::bt::probe_raw(self.program().vm()?, subject, at, hi, calls)
    }

    /// How many searches the backtracking JIT's native code answered in
    /// this process (`vm::bt::searches`). Built only with the `test-util`
    /// feature.
    #[cfg(feature = "test-util")]
    pub fn bt_searches() -> u32 {
        crate::vm::bt::searches()
    }

    /// The calls the backtracking JIT's lean entry answered on this
    /// thread, and the UTF calls among them (`vm::bt::leans`). Built
    /// only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_leans() -> (u32, u32) {
        crate::vm::bt::leans()
    }

    /// The calls that entered the backtracking JIT's lean entry on this
    /// thread, answered or refused (`vm::bt::lean_entries`). Built only
    /// with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_lean_entries() -> u32 {
        crate::vm::bt::lean_entries()
    }

    /// Turns the backtracking JIT's make gate on or off for this thread
    /// (`vm::bt::bt_ask`, #2347; off by default in test builds), and
    /// answers the VM work past which it makes the code. Built only with
    /// the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_make_gate_for_tests(on: bool) -> u64 {
        crate::vm::bt::set_make_gate(on)
    }

    /// How many times this thread ran the backtracking JIT's native code,
    /// a search or an attempt, answered or bailed (`vm::bt::runs`). Built
    /// only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_runs() -> u32 {
        crate::vm::bt::runs()
    }

    /// How many calls the VM's full route answered on this thread
    /// (`engine::full_routes`); a call the plain route answers is not
    /// one (#1902). Built only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn full_routes() -> u32 {
        crate::engine::full_routes()
    }

    /// The match calls this thread's memoizing programs' native attempts
    /// were granted, summed over the attempts the code ran (BT-memo,
    /// `vm::bt::memo_credit`). Built only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_memo_credit() -> u64 {
        crate::vm::bt::memo_credit()
    }

    /// How many native searches (BT-F) this thread ran, answered or
    /// bailed (`vm::bt::search_runs`). Built only with the `test-util`
    /// feature.
    #[cfg(feature = "test-util")]
    pub fn bt_search_runs() -> u32 {
        crate::vm::bt::search_runs()
    }

    /// How many native searches this thread's lazy `PCRE2_MATCH_INVALID_UTF`
    /// first fragments took (`vm::bt::lazy_searches`, #835). Built only with
    /// the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_lazy_searches() -> u32 {
        crate::vm::bt::lazy_searches()
    }

    /// How many of this thread's native runs of the backtracking JIT
    /// returned status 3, a unit of the bail class read
    /// (`vm::bt::bail3s`). Built only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_bail3s() -> u32 {
        crate::vm::bt::bail3s()
    }

    /// How many of this thread's native runs of the backtracking JIT
    /// bailed, with any status past 1 (`vm::bt::bails`): the generic
    /// bail's 2 (frames or credit out) and the bail class's 3 among them.
    /// Built only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_bails() -> u32 {
        crate::vm::bt::bails()
    }

    /// The backtracking JIT's frame region, in words, after this thread's
    /// last growth of it (`vm::bt::region`), 0 before any. Built only with
    /// the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_region() -> usize {
        crate::vm::bt::region()
    }

    /// How many of this thread's native attempts of the backtracking JIT
    /// bailed on a match whose start is before the start offset or past
    /// its end (`vm::bt::start_bails`). Built only with the `test-util`
    /// feature.
    #[cfg(feature = "test-util")]
    pub fn bt_start_bails() -> u32 {
        crate::vm::bt::start_bails()
    }

    /// How many units this thread's checks of a UTF subject for the
    /// backtracking JIT read, at most (`vm::bt::scanned`). Built only with
    /// the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_scanned() -> u64 {
        crate::vm::bt::scanned()
    }

    /// The backtracking JIT's native search over the starts `at..=hi`
    /// (BT-F) with `calls` as its credit (`vm::bt::probe_search`): `None`
    /// for no code or a bail, else no match or the attempt's start and its
    /// match. Built only with the `test-util` feature.
    #[cfg(feature = "test-util")]
    pub fn bt_search(
        &self,
        subject: &[u8],
        at: usize,
        hi: usize,
        calls: u32,
    ) -> Option<Option<(usize, Vec<usize>)>> {
        crate::vm::bt::probe_search(self.program().vm()?, subject, at, hi, calls)
    }

    /// Keeps a failed DFA build in an empty DFA cell, as an allocation
    /// failure in `DfaPattern::new` does (`PCRE2_ERROR_NOMEMORY`). `false`
    /// when the cell is already set. Built only with the `test-util`
    /// feature.
    #[cfg(feature = "test-util")]
    pub fn fail_dfa_for_tests(&self) -> bool {
        self.dfa
            .set(Err(MatchError {
                code: codes::ERROR_NOMEMORY,
                offset: 0,
            }))
            .is_ok()
    }
}

/// The compile that answers calls now (a fast-tier pattern's full compile once
/// it has tiered up), as the fields were before the compile tier.
impl<U: CodeUnit> core::fmt::Debug for Regex<U> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Regex")
            .field("pattern", &self.pattern)
            .field("options", &self.options)
            .field("info", self.info_current())
            .field("name_table", &self.name_table)
            .field("marks", &self.marks)
            .field("program", self.program())
            .field("dfa", &self.dfa)
            .finish()
    }
}

#[cfg(test)]
mod tests;
