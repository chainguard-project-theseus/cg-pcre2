//! The match driver: `pcre2_match` semantics outside the VM (design 4.3,
//! 5.3). It checks the arguments and the UTF subject, runs the
//! start-position loop over a [`VerifiedProgram`], and fills the ovector.
//! It is generic over the code unit (design 4.9): the width-specific rules
//! go through [`CodeUnit`], and the 8-bit library keeps its `memchr` scans
//! and prefilter (`as_bytes`).
//!
//! What it does, in upstream's order (`pcre2_match.c`, interpreter path):
//!
//! 1. Argument checks: unknown option bits (`PCRE2_ERROR_BADOPTION`),
//!    `start_offset > subject.len()` (`PCRE2_ERROR_BADOFFSET`), partial
//!    matching with end-anchoring (`PCRE2_ERROR_BADOPTION`), and an offset
//!    limit without `PCRE2_USE_OFFSET_LIMIT` (`PCRE2_ERROR_BADOFFSETLIMIT`).
//! 2. The UTF subject check ([`CodeUnit::validate`]): from the start offset
//!    backed up by the pattern's maximum lookbehind to the end, with
//!    upstream's `UTF8_ERRn`, `UTF16_ERRn` or `UTF32_ERRn` code and
//!    absolute offset; `PCRE2_ERROR_BADUTFOFFSET` for a start offset
//!    inside a character.
//!    `PCRE2_NO_UTF_CHECK` skips it (decoding is total, so that is defined
//!    behaviour). Where the check starts is upstream's `check_subject`:
//!    the [`Bounds::floor`] that lookbehind, `\b` and `\X` never look
//!    before. `PCRE2_MATCH_INVALID_UTF` forces it and splits the
//!    subject into fragments of valid UTF at each invalid sequence, which
//!    are matched one after another (`NOTEOL` on every fragment but the
//!    last, `NOTBOL` on every fragment but the first), so an invalid
//!    sequence never matches and no match crosses one. The VM sees the
//!    whole subject with the fragment's end as [`Bounds::end`], so `\z`
//!    and `\Z` still test the true end, and a later fragment's start as
//!    [`Bounds::floor`], so lookbehind, `\b` and `\X` never look into the
//!    invalid sequence before it (the first fragment's floor is just after
//!    an invalid sequence in the lookbehind region, if there is one).
//! 3. The start-position ("bumpalong") loop: anchoring, the offset limit,
//!    `PCRE2_FIRSTLINE`, the VM's `Skip`/`Commit`/`Prune` outcomes, the
//!    UTF-aware advance (never into a continuation unit) and the CRLF
//!    advance (after a CR, skip the LF when the newline convention has a
//!    two-unit newline and the pattern has no explicit CR or LF). The
//!    budget's match-call count restarts at each start position.
//! 4. Partial matching (`pcre2partial`): the first attempt that reached the
//!    end of the subject ([`vm::Inspected::hit_end`]) is remembered. With
//!    `PCRE2_PARTIAL_HARD` the VM stops there ([`Outcome::Partial`]) and so
//!    does the search; with `PCRE2_PARTIAL_SOFT` the search goes on and the
//!    partial match is reported only if nothing matches completely (after
//!    `(*COMMIT)` too). A partial match in a `MATCH_INVALID_UTF` fragment
//!    that ends at an invalid sequence is dropped, as upstream does.
//! 5. The result: on a match, ovector pairs `0..=capture_count` that fit,
//!    `PCRE2_UNSET` for unset groups; the number of the highest set group
//!    plus one; the attempt's start (`startchar`), the code units inspected
//!    and the mark. On a partial match, pair 0 is the attempt's start and
//!    the end of the subject (`\K` does not move it), `startchar` is the
//!    attempt's start and the mark is the last one seen.
//!
//! Before each attempt the start-of-match optimizations run, exactly as
//! upstream's (`pcre2_match.c`, "Start of match optimizations"), because
//! callouts, verbs and match-limit counts observe them (architecture 3.3).
//! The DFA runs the same code ([`StartScan`]) before its attempts.
//! They use the study's facts ([`PatternFacts`], #29), which are all empty
//! when `PCRE2_NO_START_OPTIMIZE` (or `pcre2_set_optimize`) turned the
//! optimizations off, so then nothing below happens. A pattern with no
//! callouts, verbs or limits of its own to observe its skipped starts,
//! called with the default match, depth and heap limits and not
//! partially, may use facts made from its program instead
//! ([`StartOpt::from_program`]), each checked over it. They are made only
//! where they rule out every start the study's rule out
//! ([`StartOpt::dominates`]), so such a call makes no attempt upstream's
//! does not; it may make fewer, which only an attempt reaching the default
//! match or heap limit upstream can show (ABI-004):
//!
//! - `PCRE2_FIRSTLINE` stops the scans below at the first newline (the
//!   attempt still runs there).
//! - Anchored: no attempt unless the first unit is the first code unit (in
//!   either case) or is in the start bitmap.
//! - Otherwise skip to the first code unit, else (start of line) to just
//!   after a newline, else to a unit in the start bitmap. Not finding the
//!   first code unit or a bitmap unit ends the search, except when
//!   matching partially or when `FIRSTLINE` stopped the scan early.
//! - Not matching partially: fewer code units left than the minimum length
//!   ends the search, as does the required code unit missing from the rest
//!   of the subject (after the first code unit, if there is one). That
//!   scan is skipped when it already found the unit further on, and when
//!   the rest is 5,000 code units or more (5,000,000 for an unanchored
//!   pattern), as upstream's `REQ_CU_MAX`.
//!
//! The scans for the first code unit, the required code unit, a start
//! bitmap of up to three units and, outside UTF mode, the start of a line
//! after a one-unit newline use `memchr` (#184) in the 8-bit library;
//! the positions they find are the byte loops' (tested against them). The
//! 16- and 32-bit libraries use upstream's loops, where a unit above 255
//! tests bit 255 of the start bitmap and `REQ_CU_MAX` is 2000 units.
//!
//! After them comes cg-pcre2's own literal prefilter ([`Prefilter`], #187),
//! where it is unobservable: the code object has one only without callout
//! points, verbs and recursion or subroutine calls (a call can loop at one
//! position, which upstream reports as `PCRE2_ERROR_RECURSELOOP` in an
//! attempt it makes because it checks only the required code unit, #383),
//! and the search uses it only when matching neither
//! partially nor anchored, without `PCRE2_FIRSTLINE`, and with no match,
//! depth or heap limit below the build's default. Where a first code
//! unit, a start bitmap or the start-of-line rule already picks the
//! positions, it starts after the first failed attempt. When it finds
//! that no match can start before a later position, the loop moves there
//! as if every attempt before it had failed: past continuation units, and
//! when the position is the LF of a CRLF that the CRLF advance would step
//! over after an attempt at the CR, to the CR, where it makes no attempt
//! and advances as after a failure. The optimizations above then run
//! again from there. So the attempts made are those made without it,
//! less the ones it proved fail. No match from the end of the prefilter's
//! search on ends the search.
//!
//! A program that starts with `\b` or `\B` fails at once where the units
//! around the start decide it; once an attempt has failed, the loop steps
//! over such positions itself where that is unobservable ([`Boundary`],
//! #320).

#[cfg(any(test, feature = "test-util"))]
use std::cell::Cell;

use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::units::units_len;

use crate::budget::Budget;
use crate::codes;
use crate::options::{
    ANCHORED, CodeUnitKind, DISABLE_RECURSELOOP_CHECK, ENDANCHORED, FIRSTLINE, Info,
    MATCH_INVALID_UTF, MatchOptions, NO_UTF_CHECK, NOTBOL, NOTEMPTY, NOTEMPTY_ATSTART, NOTEOL,
    PARTIAL_HARD, PARTIAL_SOFT, PUBLIC_MATCH_OPTIONS, UNSET, USE_OFFSET_LIMIT,
};
use crate::prefilter::{self, Prefilter};
use crate::regex::{MatchError, MatchStatus};
use crate::tables::Tables;
use cg_pcre2_unicode::case::other_case;

#[cfg(verus_keep_ghost)]
use crate::vm::Program;
#[cfg(verus_keep_ghost)]
use crate::vm::exec::{slot_within, slots_within};
#[cfg(verus_keep_ghost)]
use crate::vm::starts::{bit_has, lead_holds, min_holds, pair_has, starts_hold, wide_has};
#[cfg(verus_keep_ghost)]
use crate::vm::witness::{matched, unit as wt_unit, wt_prog};
use crate::vm::{
    self, Bounds, CalloutHandler, CodeUnit, ExecFlags, Input, Inspected, MatchState, Newline,
    Outcome, PartialMode, VerifiedProgram,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::{first_bad, lemma_bad_concat, lemma_bad_cut, lemma_bad_from_range};

use vstd::prelude::*;

verus! {

const INTERNAL: i32 = codes::ERROR_INTERNAL;
const CR: u32 = 0x0d;
const LF: u32 = 0x0a;
/// Upstream's `REQ_CU_MAX`: the longest rest of the subject an anchored
/// pattern scans for its required code unit (an unanchored one scans up to
/// 1000 times as much). 5000 units in the 8-bit library, where the scan is
/// `memchr`, and 2000 in the 16- and 32-bit ones.
pub(crate) fn req_cu_max<U: CodeUnit>() -> (r: usize)
    ensures
        r <= 5000,
{
    match U::WIDTH {
        Width::W8 => 5000,
        Width::W16 | Width::W32 => 2000,
    }
}

/// Facts about the compiled pattern that the driver needs beyond the
/// program itself. The program supplies UTF mode, the newline convention
/// and the compile options (`PCRE2_ANCHORED`, `PCRE2_ENDANCHORED`,
/// `PCRE2_FIRSTLINE`, `PCRE2_MATCH_INVALID_UTF`, `PCRE2_USE_OFFSET_LIMIT`
/// in [`vm::Program::compile_options`], which holds the options after
/// start-of-pattern items).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PatternFacts {
    /// `PCRE2_INFO_MAXLOOKBEHIND`: how many characters before the start
    /// offset the UTF check covers. Partial matching also counts the end
    /// of the subject where nothing was inspected yet when it is not 0.
    pub max_lookbehind: u32,
    /// `PCRE2_INFO_MATCHEMPTY`: partial matching counts the end of the
    /// subject where nothing was inspected yet.
    pub match_empty: bool,
    /// `PCRE2_INFO_HASCRORLF`: the pattern matches CR or LF explicitly,
    /// which turns off the CRLF advance.
    pub has_cr_or_lf: bool,
    /// `(*NOTEMPTY)`: as the `PCRE2_NOTEMPTY` match option.
    pub notempty: bool,
    /// `(*NOTEMPTY_ATSTART)`: as the `PCRE2_NOTEMPTY_ATSTART` match option.
    pub notempty_atstart: bool,
    /// `(*LIMIT_MATCH=)`: lowers the match context's limit.
    pub match_limit: Option<u32>,
    /// `(*LIMIT_DEPTH=)`: lowers the match context's limit.
    pub depth_limit: Option<u32>,
    /// `(*LIMIT_HEAP=)`, in KiB: lowers the match context's limit.
    pub heap_limit: Option<u32>,
    /// The pattern can only match at the start: `PCRE2_ANCHORED` in
    /// `PCRE2_INFO_ALLOPTIONS`, which the study adds for a pattern whose
    /// every branch starts with `^`, `\A`, `\G` or a dotstar (#29).
    pub anchored: bool,
    /// The first code unit (`PCRE2_INFO_FIRSTCODETYPE` 1).
    pub first_unit: Option<UnitFact>,
    /// A match starts at the start of the subject or after a newline
    /// (`PCRE2_INFO_FIRSTCODETYPE` 2).
    pub startline: bool,
    /// `PCRE2_INFO_FIRSTBITMAP`: the units a match can start with.
    pub start_bitmap: Option<[u8; 32]>,
    /// The required code unit (`PCRE2_INFO_LASTCODETYPE` 1).
    pub req_unit: Option<UnitFact>,
    /// `PCRE2_INFO_MINLENGTH`, compared with code units left.
    pub min_length: u32,
}

/// A first or required code unit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UnitFact {
    /// The code unit.
    pub unit: u32,
    /// It is matched caselessly (upstream's `PCRE2_FIRSTCASELESS` and
    /// `PCRE2_LASTCASELESS`): the other case is found with the pattern's
    /// tables, or with Unicode for a unit above 127 in UCP without UTF.
    pub caseless: bool,
}

impl PatternFacts {
    /// The facts `pcre2_pattern_info` reports. `(*NOTEMPTY)` and
    /// `(*NOTEMPTY_ATSTART)` are not in [`Info`]; the caller sets them.
    pub fn from_info(info: &Info) -> (r: PatternFacts)
        ensures
            r.max_lookbehind == info.max_lookbehind,
            r.anchored == (info.all_options & ANCHORED != 0),
            r.min_length == info.min_length,
            !r.notempty && !r.notempty_atstart,
    {
        PatternFacts {
            max_lookbehind: info.max_lookbehind,
            match_empty: info.match_empty,
            has_cr_or_lf: info.has_cr_or_lf,
            notempty: false,
            notempty_atstart: false,
            match_limit: info.match_limit,
            depth_limit: info.depth_limit,
            heap_limit: info.heap_limit,
            anchored: info.all_options & ANCHORED != 0,
            first_unit: if info.first_code_type == CodeUnitKind::Fixed {
                Some(UnitFact {
                    unit: info.first_code_unit,
                    caseless: info.first_code_caseless,
                })
            } else {
                None
            },
            startline: info.first_code_type == CodeUnitKind::StartOfLine,
            start_bitmap: info.first_bitmap,
            req_unit: if info.last_code_type == CodeUnitKind::Fixed {
                Some(UnitFact {
                    unit: info.last_code_unit,
                    caseless: info.last_code_caseless,
                })
            } else {
                None
            },
            min_length: info.min_length,
        }
    }
}

/// A verified program and the facts about its pattern: what [`run`]
/// matches.
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
#[verifier::reject_recursive_types(U)]
pub struct Pattern<'p, U = u8> {
    /// The program.
    pub program: &'p VerifiedProgram<U>,
    /// Facts the program does not carry.
    pub facts: PatternFacts,
}

/// The result of [`run`] (other than an error).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchReport {
    /// [`MatchStatus::Matched`], [`MatchStatus::Partial`] or
    /// [`MatchStatus::NoMatch`].
    pub status: MatchStatus,
    /// On a match, the highest-numbered set group plus one (1 when only
    /// group 0 is set), whatever the ovector's size; see
    /// [`MatchReport::rc`].
    pub captures: u32,
    /// The mark, as an index into [`vm::Program::verb_names`]: on a match
    /// the last `(*MARK)` on the matching path, otherwise the last one seen
    /// on a failing path.
    pub mark: Option<u32>,
    /// On a match or a partial match, where the attempt started
    /// (`pcre2_get_startchar`); it differs from `ovector[0]` after `\K`.
    /// 0 otherwise.
    pub startchar: usize,
    /// On a match or a partial match, the leftmost code unit inspected
    /// (before `startchar` after a lookbehind or `\b`); 0 otherwise.
    pub leftchar: usize,
    /// On a match, one past the rightmost code unit inspected (at least
    /// the end of the match); on a partial match, the end of the subject;
    /// 0 otherwise.
    pub rightchar: usize,
}

impl MatchReport {
    /// `pcre2_match`'s return code for an ovector of `pairs` pairs: on a
    /// match the number of pairs set, or 0 when they do not all fit;
    /// otherwise `PCRE2_ERROR_NOMATCH`.
    pub fn rc(&self, pairs: usize) -> (r: i32)
        ensures
            self.status == MatchStatus::Partial ==> r == codes::ERROR_PARTIAL,
            self.status == MatchStatus::NoMatch ==> r == codes::ERROR_NOMATCH,
            self.status == MatchStatus::Matched ==> r == (if self.captures > pairs
                || self.captures > i32::MAX {
                0
            } else {
                self.captures as i32
            }),
    {
        match self.status {
            MatchStatus::Matched => {
                let set = usize::try_from(self.captures).unwrap_or(usize::MAX);
                if set > pairs {
                    0
                } else {
                    i32::try_from(set).unwrap_or(0)
                }
            },
            MatchStatus::Partial => codes::ERROR_PARTIAL,
            MatchStatus::NoMatch => codes::ERROR_NOMATCH,
        }
    }
}

/// A stretch of the subject to run the bumpalong loop over: attempts start
/// at `start`, characters end at `end` and nothing looks back before
/// `floor`. Outside `MATCH_INVALID_UTF` there is one fragment, ending at the
/// end of the subject, with a floor of 0 unless the UTF check moved it
/// ([`check_subject`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fragment {
    start: usize,
    end: usize,
    floor: usize,
    notbol: bool,
    noteol: bool,
}

/// A fragment the bumpalong loop accepts: `floor <= start <= end <= len`.
spec fn fragment_ok(f: Fragment, len: int) -> bool {
    f.floor <= f.start <= f.end <= len
}

// ---- the first fragment under MATCH_INVALID_UTF, as specs (LZ1) ----

/// `i` moved on over continuation units, up to `lim` (the loops that skip
/// them at the start offset and after a malformation in the lookbehind
/// region).
spec fn skip_conts<U: CodeUnit>(s: Seq<U>, i: int, lim: int) -> int
    decreases lim - i,
{
    if 0 <= i < lim && i < s.len() && s[i].spec_continuation() {
        skip_conts(s, i + 1, lim)
    } else {
        i
    }
}

/// Where the first fragment's floor ends up when the check starts at
/// `check`: each malformation in the lookbehind region before `start`
/// moves it on, past the malformed unit and any continuation units after
/// it.
spec fn floor_from<U: CodeUnit>(s: Seq<U>, check: int, start: int) -> int
    decreases start - check,
{
    if 0 <= check < start <= s.len() {
        let b = first_bad(s.subrange(check, start));
        let next = skip_conts(s, check + b + 1, start);
        if b < start - check && check < next <= start {
            floor_from(s, next, start)
        } else {
            check
        }
    } else {
        check
    }
}

/// `max_lookbehind` as the characters [`CodeUnit::back_chars`] steps back.
spec fn lookbehind_units(max_lookbehind: u32) -> int {
    if max_lookbehind as int <= usize::MAX {
        max_lookbehind as int
    } else {
        usize::MAX as int
    }
}

/// Where the eager check under `MATCH_INVALID_UTF` starts: at the start,
/// past continuation units at the start offset, or `max_lookbehind`
/// characters before it.
spec fn invalid_check<U: CodeUnit>(s: Seq<U>, start_offset: int, max_lookbehind: u32) -> int {
    let start = skip_conts(s, start_offset, s.len() as int);
    if start > start_offset {
        start
    } else {
        U::spec_back_chars(s, start, lookbehind_units(max_lookbehind))
    }
}

/// The first fragment the eager check gives under `MATCH_INVALID_UTF`
/// ([`check_subject`] with `allow_invalid`): it starts past continuation
/// units at the start offset, ends at the first malformation from there
/// (or the end), and its floor is past the last malformation in the
/// lookbehind region.
spec fn invalid_utf_first<U: CodeUnit>(s: Seq<U>, start_offset: int, max_lookbehind: u32) -> Fragment {
    let start = skip_conts(s, start_offset, s.len() as int);
    let check = invalid_check(s, start_offset, max_lookbehind);
    let end = start + first_bad(s.subrange(start, s.len() as int));
    Fragment {
        start: start as usize,
        end: end as usize,
        floor: floor_from(s, check, start) as usize,
        notbol: false,
        noteol: end < s.len(),
    }
}

/// [`check_subject_lazy`]'s first fragment: the eager one's start and
/// floor, running to the end of the subject.
spec fn lazy_first<U: CodeUnit>(s: Seq<U>, start_offset: int, max_lookbehind: u32) -> Fragment {
    Fragment {
        end: s.len() as usize,
        noteol: false,
        ..invalid_utf_first(s, start_offset, max_lookbehind)
    }
}

/// Where the fragment that starts at `origin` ends: the first malformation
/// from there, or the end of the subject.
spec fn frag_end<U: CodeUnit>(s: Seq<U>, origin: int) -> int {
    origin + first_bad(s.subrange(origin, s.len() as int))
}

/// `skip_conts` moves on, and not past `lim` (or the end).
proof fn lemma_skip_conts<U: CodeUnit>(s: Seq<U>, i: int, lim: int)
    requires
        0 <= i,
    ensures
        i <= skip_conts(s, i, lim),
        i <= lim ==> skip_conts(s, i, lim) <= lim,
        i <= s.len() ==> skip_conts(s, i, lim) <= s.len(),
        skip_conts(s, i, lim) < lim && skip_conts(s, i, lim) < s.len() ==> !s[skip_conts(s, i, lim)].spec_continuation(),
    decreases lim - i,
{
    if 0 <= i < lim && i < s.len() && s[i].spec_continuation() {
        lemma_skip_conts(s, i + 1, lim);
    }
}

/// The check from `check` found nothing malformed before `start` (a unit
/// that continues no character, or the end): the floor is `check`, and
/// the fragment ends where the first malformation from `check` is.
proof fn lemma_fragment_found<U: CodeUnit>(s: Seq<U>, check: int, start: int)
    requires
        0 <= check <= start <= s.len(),
        start == s.len() || !s[start].spec_continuation(),
        first_bad(s.subrange(check, s.len() as int)) >= start - check,
    ensures
        floor_from(s, check, start) == check,
        check + first_bad(s.subrange(check, s.len() as int)) == frag_end(s, start),
{
    let t = s.subrange(check, s.len() as int);
    let k = start - check;
    lemma_bad_cut(t, k, 0);
    assert(t.subrange(0, k) =~= s.subrange(check, start));
    assert(s.subrange(check, start) + s.subrange(start, s.len() as int) =~= t);
    lemma_bad_concat(s.subrange(check, start), s.subrange(start, s.len() as int));
}

/// The check from `check` found a malformation before `start`: it is the
/// lookbehind region's first, and the floor moves past it.
proof fn lemma_lookbehind_bad<U: CodeUnit>(s: Seq<U>, check: int, start: int)
    requires
        0 <= check <= start <= s.len(),
        first_bad(s.subrange(check, s.len() as int)) < start - check,
    ensures
        first_bad(s.subrange(check, start)) == first_bad(s.subrange(check, s.len() as int)),
        floor_from(s, check, start) == floor_from(
            s,
            skip_conts(s, check + first_bad(s.subrange(check, s.len() as int)) + 1, start),
            start,
        ),
{
    let t = s.subrange(check, s.len() as int);
    let k = start - check;
    lemma_bad_cut(t, k, 0);
    assert(t.subrange(0, k) =~= s.subrange(check, start));
    let b = first_bad(t);
    lemma_bad_from_range(t, 0);
    lemma_skip_conts(s, check + b + 1, start);
}

/// Where a skip over continuation units stops, it stays.
proof fn lemma_skip_conts_stop<U: CodeUnit>(s: Seq<U>, i: int, lim: int)
    requires
        !(0 <= i < lim && i < s.len() && s[i].spec_continuation()),
    ensures
        skip_conts(s, i, lim) == i,
{
}

/// The floor stays between the check and the start.
proof fn lemma_floor_from<U: CodeUnit>(s: Seq<U>, check: int, start: int)
    requires
        0 <= check <= start <= s.len(),
    ensures
        check <= floor_from(s, check, start) <= start,
    decreases start - check,
{
    if check < start {
        let b = first_bad(s.subrange(check, start));
        let next = skip_conts(s, check + b + 1, start);
        if b < start - check && check < next <= start {
            lemma_floor_from(s, next, start);
        }
    }
}

// ---- UB1's floor premise, over LZ1's specs ----

/// The decode walk from `i` never stops at an ASCII unit: one is a whole
/// character by itself.
proof fn lemma_walk_passes_ascii(t: Seq<u8>, i: int, j: int)
    requires
        0 <= i <= j < t.len(),
        t[j] < 0x80,
    ensures
        cg_pcre2_syntax::units::bad_from(t, i) != j,
    decreases j - i,
{
    <u8 as CodeUnit>::lemma_bad_from_unfold(t, i);
    if i == j {
        cg_pcre2_syntax::utf::lemma_ascii(t, j);
        lemma_bad_from_range(t, j + 1);
    } else if <u8 as CodeUnit>::spec_char_at(t, i) && i < <u8 as CodeUnit>::spec_step(t, i) <= t.len() {
        let st = <u8 as CodeUnit>::spec_step(t, i);
        if st <= j {
            lemma_walk_passes_ascii(t, st, j);
        } else {
            lemma_bad_from_range(t, st);
        }
    }
}

/// A skip over continuation units from `i` stops at `j` at the latest
/// when the unit there continues none.
proof fn lemma_skip_conts_upto<U: CodeUnit>(s: Seq<U>, i: int, j: int, lim: int)
    requires
        0 <= i <= j < lim,
        j < s.len(),
        !s[j].spec_continuation(),
    ensures
        skip_conts(s, i, lim) <= j,
    decreases j - i,
{
    if i < j && s[i].spec_continuation() {
        lemma_skip_conts_upto(s, i + 1, j, lim);
    }
}

/// With an ASCII unit before `start`, the floor the check from `check`
/// reaches is before it: no malformation the walk finds is that unit, and
/// the skip past one stops there.
proof fn lemma_floor_before_ascii(s: Seq<u8>, check: int, start: int)
    requires
        0 <= check < start <= s.len(),
        s[start - 1] < 0x80,
    ensures
        floor_from(s, check, start) < start,
    decreases start - check,
{
    let t = s.subrange(check, start);
    let b = first_bad(t);
    let next = skip_conts(s, check + b + 1, start);
    lemma_bad_from_range(t, 0);
    if b < start - check {
        assert(t[start - 1 - check] == s[start - 1]);
        lemma_walk_passes_ascii(t, 0, start - 1 - check);
        lemma_skip_conts_upto(s, check + b + 1, start - 1, start);
        if check < next {
            lemma_floor_before_ascii(s, next, start);
        }
    }
}

/// UB1's floor premise. Where the units a leading `\b` reads at the start
/// offset are ASCII (the one before it and the one at it, as far as the
/// subject has them) and the pattern looks back (a `\b` makes
/// `max_lookbehind` at least 1, `engine::max_lookbehind`), the first
/// fragment the VM searches starts at the start offset and its floor is
/// below it, so the VM's `\b` there reads the unit before as ASCII's
/// does: the fragment `check_args` gives without `MATCH_INVALID_UTF` (a
/// floor of 0, or `max_lookbehind` characters back), and the eager one
/// with it, whose floor `floor_from` moved past each malformation in the
/// lookbehind region ([`invalid_utf_first`]; the lazy check's is the
/// same, [`lazy_first`]).
proof fn lemma_floor_before_start(s: Seq<u8>, start_offset: int, max_lookbehind: u32, f: Fragment)
    requires
        0 <= start_offset <= s.len() <= usize::MAX,
        max_lookbehind >= 1,
        start_offset > 0 ==> s[start_offset - 1] < 0x80,
        start_offset < s.len() ==> s[start_offset] < 0x80,
        f == invalid_utf_first(s, start_offset, max_lookbehind) || (f.start == start_offset && (f.floor == 0
            || f.floor == <u8 as CodeUnit>::spec_back_chars(s, start_offset, lookbehind_units(max_lookbehind)))),
    ensures
        f.start == start_offset,
        f.floor <= start_offset,
        start_offset > 0 ==> f.floor < start_offset,
{
    let n = lookbehind_units(max_lookbehind);
    let p = if start_offset < s.len() {
        start_offset
    } else {
        s.len() as int
    };
    if start_offset > 0 {
        cg_pcre2_syntax::utf::lemma_skip_back8(s, p - 1);
        cg_pcre2_syntax::utf::lemma_back_chars8(s, cg_pcre2_syntax::utf::skip_back8(s, p - 1), n - 1);
        assert(<u8 as CodeUnit>::spec_back_chars(s, start_offset, n) < start_offset);
    }
    if f == invalid_utf_first(s, start_offset, max_lookbehind) {
        lemma_skip_conts_stop(s, start_offset, s.len() as int);
        let check = invalid_check(s, start_offset, max_lookbehind);
        if start_offset > 0 {
            lemma_floor_before_ascii(s, check, start_offset);
        } else {
            <u8 as CodeUnit>::lemma_back_chars(s, 0, n);
        }
        lemma_floor_from(s, check, start_offset);
    }
}

/// The eager first fragment is a fragment of the subject.
proof fn lemma_invalid_utf_first<U: CodeUnit>(s: Seq<U>, start_offset: int, max_lookbehind: u32)
    requires
        0 <= start_offset <= s.len(),
        s.len() <= usize::MAX,
    ensures
        fragment_ok(invalid_utf_first(s, start_offset, max_lookbehind), s.len() as int),
        start_offset <= invalid_utf_first(s, start_offset, max_lookbehind).start,
        invalid_utf_first(s, start_offset, max_lookbehind).end == frag_end(
            s,
            invalid_utf_first(s, start_offset, max_lookbehind).start as int,
        ),
        invalid_utf_first(s, start_offset, max_lookbehind).noteol == (invalid_utf_first(
            s,
            start_offset,
            max_lookbehind,
        ).end < s.len()),
{
    let start = skip_conts(s, start_offset, s.len() as int);
    lemma_skip_conts(s, start_offset, s.len() as int);
    let check = if start > start_offset {
        start
    } else {
        U::spec_back_chars(s, start, lookbehind_units(max_lookbehind))
    };
    let t = s.subrange(start, s.len() as int);
    cg_pcre2_syntax::units::lemma_bad_from_range(t, 0);
    U::lemma_back_chars(s, start, lookbehind_units(max_lookbehind));
    lemma_floor_from(s, check, start);
    let f = invalid_utf_first(s, start_offset, max_lookbehind);
    assert(f.start as int == start);
    assert(f.end as int == start + first_bad(t));
}

/// The unit at `i` is a continuation unit (false past the end).
fn is_cont<U: CodeUnit>(subject: &[U], i: usize) -> (r: bool)
    ensures
        r <==> (i < subject@.len() && subject@[i as int].spec_continuation()),
{
    match subject.get(i) {
        Some(u) => u.is_continuation(),
        None => false,
    }
}

/// The UTF subject check: the first fragment to match in, or the error.
///
/// Without `MATCH_INVALID_UTF`, a start offset on a continuation unit (a
/// UTF-8 continuation byte or a UTF-16 low surrogate) is `BADUTFOFFSET`,
/// or at offset 0 `UTF8_ERR20` or `UTF16_ERR3` (at offset 0), and any
/// invalid sequence from `max_lookbehind` characters before the start
/// offset to the end is its `UTF8_ERRn`, `UTF16_ERRn` or `UTF32_ERRn` at
/// its absolute offset (`CodeUnit::validate`). With it, continuation units at the
/// start are skipped, an invalid sequence before the start (in the
/// lookbehind region) is passed over, and the first one at or after the
/// start ends the first fragment.
///
/// The first fragment's floor is upstream's `check_subject`, where the
/// check started: `max_lookbehind` characters before the start offset (not
/// backed up after continuation units skipped at the start), or just after
/// an invalid sequence in that region. Lookbehind, `\b` and `\X` never look
/// before it, even when the subject there is valid, so a lookbehind nested
/// in another to reach further back than `max_lookbehind` fails at a start
/// offset, as upstream's does.
fn check_subject<U: CodeUnit>(
    subject: &[U],
    start_offset: usize,
    max_lookbehind: u32,
    allow_invalid: bool,
) -> (r: Result<Fragment, MatchError>)
    requires
        start_offset <= subject@.len(),
    ensures
        r matches Ok(f) ==> fragment_ok(f, subject@.len() as int) && start_offset <= f.start
            && !f.notbol,
        !allow_invalid ==> (r matches Ok(f) ==> f.start == start_offset),
        r matches Err(e) ==> e.offset <= subject@.len(),
        !allow_invalid && start_offset < subject@.len()
            && subject@[start_offset as int].spec_continuation() ==> r == Err::<
            Fragment,
            MatchError,
        >(
            MatchError {
                code: if start_offset > 0 {
                    codes::ERROR_BADUTFOFFSET
                } else if U::WIDTH == Width::W8 {
                    codes::ERROR_UTF8_ERR20
                } else {
                    codes::ERROR_UTF16_ERR3
                },
                offset: 0,
            },
        ),
        allow_invalid ==> r == Ok::<Fragment, MatchError>(
            invalid_utf_first(subject@, start_offset as int, max_lookbehind),
        ),
        !allow_invalid ==> (r matches Ok(f) ==> f.floor == U::spec_back_chars(
            subject@,
            start_offset as int,
            lookbehind_units(max_lookbehind),
        )),
{
    let len = subject.len();
    let mut start = start_offset;
    let mut skipped = false;
    if allow_invalid {
        while is_cont(subject, start)
            invariant
                start_offset <= start <= len,
                len == subject@.len(),
                skip_conts(subject@, start as int, len as int) == skip_conts(
                    subject@,
                    start_offset as int,
                    len as int,
                ),
                skipped <==> start > start_offset,
            decreases len - start,
        {
            start += 1;
            skipped = true;
        }
    } else if is_cont(subject, start) {
        // `is_cont` is never true in the 32-bit library.
        let code = if start_offset > 0 {
            codes::ERROR_BADUTFOFFSET
        } else if U::WIDTH == Width::W8 {
            codes::ERROR_UTF8_ERR20
        } else {
            codes::ERROR_UTF16_ERR3
        };
        return Err(MatchError { code, offset: 0 });
    }
    let ghost s = subject@;
    let mut check = if skipped {
        start
    } else {
        U::back_chars(subject, start, lookbehind(max_lookbehind))
    };
    proof {
        if allow_invalid {
            lemma_skip_conts(s, start as int, len as int);
            lemma_skip_conts(s, start_offset as int, len as int);
            assert(skip_conts(s, start as int, len as int) == start);
            assert(check == invalid_check(s, start_offset as int, max_lookbehind));
        }
    }
    loop
        invariant
            start_offset <= start <= len,
            len == subject@.len(),
            s == subject@,
            check <= start,
            !allow_invalid ==> start == start_offset,
            !allow_invalid ==> check == U::spec_back_chars(s, start_offset as int, lookbehind_units(max_lookbehind)),
            !allow_invalid ==> !(start_offset < len
                && subject@[start_offset as int].spec_continuation()),
            allow_invalid ==> start == skip_conts(s, start_offset as int, len as int),
            allow_invalid ==> (start == len || !s[start as int].spec_continuation()),
            allow_invalid ==> floor_from(s, check as int, start as int) == floor_from(
                s,
                invalid_check(s, start_offset as int, max_lookbehind),
                start as int,
            ),
        decreases len + 1 - check,
    {
        let rest = match subject.get(check..) {
            Some(r) => r,
            None => return Err(MatchError { code: INTERNAL, offset: 0 }),
        };
        let e = match U::validate(rest) {
            Ok(()) => {
                proof {
                    if allow_invalid {
                        lemma_fragment_found(s, check as int, start as int);
                    }
                }
                return Ok(
                    Fragment { start, end: len, floor: check, notbol: false, noteol: false },
                );
            },
            Err(e) => e,
        };
        let bad = match check.checked_add(e.offset) {
            Some(b) => b,
            None => return Err(MatchError { code: INTERNAL, offset: 0 }),
        };
        if !allow_invalid {
            return Err(MatchError { code: e.code, offset: bad });
        }
        if bad >= start {
            proof {
                lemma_fragment_found(s, check as int, start as int);
            }
            return Ok(Fragment { start, end: bad, floor: check, notbol: false, noteol: true });
        }
        // The bad sequence is in the lookbehind region: check again from
        // the next character start after it, which lookbehind cannot pass.
        let ghost prev = check;
        proof {
            lemma_lookbehind_bad(s, check as int, start as int);
        }
        check = bad + 1;
        while check < start && is_cont(subject, check)
            invariant
                prev < check <= start,
                len == subject@.len(),
                skip_conts(s, check as int, start as int) == skip_conts(s, bad + 1, start as int),
                s == subject@,
            decreases start - check,
        {
            check += 1;
        }
        proof {
            lemma_skip_conts_stop(s, check as int, start as int);
        }
    }
}

/// `max_lookbehind` as the characters to step back (`lookbehind_units`).
#[inline(always)]
fn lookbehind(max_lookbehind: u32) -> (r: usize)
    ensures
        r == lookbehind_units(max_lookbehind),
{
    match usize::try_from(max_lookbehind) {
        Ok(b) => b,
        Err(_) => usize::MAX,
    }
}

/// The next fragment of valid UTF after the one ending at `end` (which is
/// an invalid sequence), skipping empty ones; `None` at the end of the
/// subject.
fn next_fragment<U: CodeUnit>(subject: &[U], end: usize) -> (r: Option<Fragment>)
    ensures
        r matches Some(f) ==> fragment_ok(f, subject@.len() as int) && end < f.start && f.floor
            == f.start && f.notbol && f.start < f.end,
{
    let len = subject.len();
    // The end of the fragment before the next one tried.
    let mut cur = end;
    loop
        invariant
            len == subject@.len(),
            end <= cur,
        decreases usize::MAX - cur,
    {
        let mut start = cur.checked_add(1)?;
        while is_cont(subject, start)
            invariant
                cur < start,
                end <= cur,
                len == subject@.len(),
            decreases len - start,
        {
            start += 1;
        }
        if start >= len {
            return None;
        }
        let rest = subject.get(start..)?;
        match U::validate(rest) {
            Ok(()) => {
                return Some(
                    Fragment { start, end: len, floor: start, notbol: true, noteol: false },
                );
            },
            Err(e) => {
                cur = start.checked_add(e.offset)?;
                if cur > start {
                    return Some(
                        Fragment { start, end: cur, floor: start, notbol: true, noteol: true },
                    );
                }
            },
        }
    }
}

/// Everything the start-position loop needs, independent of the VM (so it
/// can be tested with scripted attempt outcomes).
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
struct Search<'s, U = u8> {
    subject: &'s [U],
    start_offset: usize,
    utf: bool,
    allow_invalid: bool,
    /// A UTF subject that was not checked (`PCRE2_NO_UTF_CHECK` without
    /// `PCRE2_MATCH_INVALID_UTF`), so it may be invalid (design 6 rule 6).
    unchecked_utf: bool,
    anchored: bool,
    firstline: bool,
    crlf_advance: bool,
    newline: Newline,
    /// The start-of-match optimizations.
    start_opt: StartOpt<U>,
    /// The leading `\b` or `\B` whose failures the loop decides itself
    /// ([`Boundary`]).
    boundary: Option<Boundary<'s>>,
    /// The offset limit ([`UNSET`]: none): no attempt starts after it.
    bumpalong_limit: usize,
    /// The literal prefilter, when the search may use it.
    prefilter: Option<&'s Prefilter>,
    /// Partial matching.
    partial: PartialMode,
    /// Partial matching counts the end where nothing was inspected
    /// ([`Bounds::empty_partial`]).
    empty_partial: bool,
    /// The caller's options; fragment options are added per fragment.
    flags: ExecFlags,
}

/// The facts the start-of-match optimizations use, in code units. All
/// empty (the default) when the optimizations are off.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct StartOpt<U = u8> {
    /// The first code unit and its other case (the same unit when caseful).
    pub(crate) first: Option<(U, U)>,
    /// A match starts at the start of the subject or after a newline.
    pub(crate) startline: bool,
    /// The units a match can start with (when there is no first code unit
    /// and no start-of-line rule). In the 16- and 32-bit libraries a unit
    /// above 255 tests bit 255, as upstream's scan does.
    pub(crate) bitmap: Option<[u8; 32]>,
    /// The start bitmap's units when it has at most three, for `memchr`.
    pub(crate) bitmap_units: BitmapUnits,
    /// The required code unit and its other case.
    pub(crate) req: Option<(U, U)>,
    /// The minimum length.
    pub(crate) min_length: usize,
}

impl<U> Default for StartOpt<U> {
    fn default() -> StartOpt<U> {
        StartOpt {
            first: None,
            startline: false,
            bitmap: None,
            bitmap_units: BitmapUnits::Many,
            req: None,
            min_length: 0,
        }
    }
}

/// The units a start-of-match fact cannot vouch for under a caller's
/// character tables, outside UTF and UCP (ABI-041, #1314). There the
/// matcher takes, for a caseless character from 128 to 255, the
/// characters that share its `lcc` when it is not repeated, and it and
/// its `fcc` when it is (`ir::case::locale_char`). The study's first and
/// required code units and its start bitmap read `fcc` alone, and name a
/// character or its `fcc`. Where a character's `lcc` class is just it and
/// its `fcc`, and its `fcc`'s `fcc` is the character again, the two
/// readings agree, and a unit it names has that class for its pair too.
/// The second test matters where the `fcc` is below 128, which this loop
/// does not visit: the study can name that unit and pair it with its own
/// `fcc` (`[\[\xc1]` with `fcc[0xc1] = lcc[0xc1] = 0x5b` names `[`
/// alone). Elsewhere (el_GR's final sigma, a hand-built block), the
/// character and its `fcc` are marked, so a fact naming either is dropped
/// rather than skip a start the matcher would take. Every other member of
/// such a character's class fails the test itself, its class being larger
/// than its pair.
// The indexes run below 256, so `as u8` keeps their value.
#[allow(clippy::cast_possible_truncation)]
fn unsure_units(tables: &Tables) -> [bool; 256] {
    // How many units share each `lcc`.
    let mut count = [0u16; 256];
    let mut s: usize = 0;
    while s < 256
        invariant
            s <= 256,
            forall|j: int| 0 <= j < 256 ==> #[trigger] count@[j] <= s,
        decreases 256 - s,
    {
        let l = tables.lower(s as u8) as usize;
        count[l] += 1;
        s += 1;
    }
    let mut unsure = [false; 256];
    let mut x: usize = 128;
    while x < 256
        invariant
            128 <= x <= 256,
        decreases 256 - x,
    {
        let c = x as u8;
        let f = tables.flip(c);
        let l = tables.lower(c);
        let pair: u16 = if f == c {
            1
        } else {
            2
        };
        if !(tables.flip(f) == c && tables.lower(f) == l && count[l as usize] == pair) {
            unsure[x] = true;
            unsure[f as usize] = true;
        }
        x += 1;
    }
    unsure
}

/// A first or required code unit's fact holds: no [`unsure_units`] to
/// check, a unit above 255 (which the tables do not cover), or one not
/// marked. An unmarked unit came from a character whose `lcc` class is its
/// `fcc` pair, which is the unit's pair too.
fn unit_sure(unsure: &Option<[bool; 256]>, fact: UnitFact) -> bool {
    match unsure {
        None => true,
        Some(u) => match u8::try_from(fact.unit) {
            Ok(b) => !u[b as usize],
            Err(_) => true,
        },
    }
}

/// No unit in the start bitmap `bits` is one [`unsure_units`] marked.
// The index runs below 256, so `as u8` keeps its value.
#[allow(clippy::cast_possible_truncation)]
fn bitmap_sure(bits: &[u8; 32], unsure: &[bool; 256]) -> bool {
    let mut s: usize = 0;
    while s < 256
        invariant
            s <= 256,
        decreases 256 - s,
    {
        if unsure[s] && in_bitmap(bits, s as u8) {
            return false;
        }
        s += 1;
    }
    true
}

/// Upstream's `first_cu2`/`req_cu2` for a first or required code unit:
/// the pattern's case-flipping table for a unit below 256, or the Unicode
/// other case above 127 (`unicode`: 8-bit in UCP without UTF, 16- and
/// 32-bit in UTF or UCP), stored in a code unit (so a partner too wide for
/// the unit keeps its low bits, as upstream's cast does). A unit above 255
/// the tables do not cover is its own other case. `None` for a unit `U`
/// cannot hold.
fn case_pair<U: CodeUnit>(fact: UnitFact, tables: &Tables, unicode: bool) -> (r: Option<(U, U)>)
    ensures
        r matches Some((c, _)) ==> c.spec_value() == fact.unit,
{
    let c = U::from_value(fact.unit)?;
    if !fact.caseless {
        return Some((c, c));
    }
    let v = fact.unit;
    let other = if v > 127 && unicode {
        other_case(v).unwrap_or(v)
    } else {
        match u8::try_from(v) {
            Ok(b) => tables.flip(b) as u32,
            Err(_) => v,
        }
    };
    proof {
        U::lemma_max();
    }
    Some((c, U::from_value(other & U::MAX)?))
}

impl<U: CodeUnit> StartOpt<U> {
    /// The facts rule out a match from `q` in the window `s` (SO1 stage
    /// 3): the unit there is not the first code unit (either case), or not
    /// in the start bitmap; fewer than the minimum length of units remain;
    /// or no required code unit (either case) lies ahead, from the unit
    /// after `q` when there is a first code unit (upstream's `p`).
    pub(crate) open spec fn ruled(&self, s: Seq<U>, q: int) -> bool {
        ||| (self.first matches Some((a, b)) && !(q < s.len() && (s[q] == a || s[q] == b)))
        ||| (self.bitmap matches Some(bits) && !(q < s.len() && wide_has(bits, s[q].spec_value())))
        ||| q + self.min_length > s.len()
        ||| (self.req matches Some((a, b)) && !exists|j: int|
            q + (if self.first is Some {
                1int
            } else {
                0int
            }) <= j < s.len() && (#[trigger] s[j] == a || s[j] == b))
    }

    pub(crate) fn new(facts: &PatternFacts, prog: &VerifiedProgram<U>) -> StartOpt<U> {
        let p = prog.as_program();
        StartOpt::from_facts(facts, &p.tables, p.ucp, p.utf)
    }

    /// The optimizations' facts in code units, for a pattern with these
    /// character tables, `PCRE2_UCP` and `PCRE2_UTF` settings.
    pub(crate) fn from_facts(
        facts: &PatternFacts,
        tables: &Tables,
        ucp: bool,
        utf: bool,
    ) -> (r: StartOpt<U>)
        ensures
            r.min_length == facts.min_length,
            r.first is Some ==> !r.startline && r.bitmap is None,
            r.startline ==> r.bitmap is None,
    {
        let unicode = match U::WIDTH {
            Width::W8 => ucp && !utf,
            Width::W16 | Width::W32 => ucp || utf,
        };
        let unsure = if !ucp && !utf && !tables.is_default() {
            Some(unsure_units(tables))
        } else {
            None
        };
        let first = match facts.first_unit {
            Some(f) if unit_sure(&unsure, f) => case_pair(f, tables, unicode),
            _ => None,
        };
        let bitmap = if first.is_none() && !facts.startline {
            match (facts.start_bitmap, &unsure) {
                (Some(bits), Some(u)) if !bitmap_sure(&bits, u) => None,
                (b, _) => b,
            }
        } else {
            None
        };
        StartOpt {
            first,
            startline: first.is_none() && facts.startline,
            bitmap,
            bitmap_units: match bitmap {
                Some(bits) => BitmapUnits::of(&bits),
                None => BitmapUnits::Many,
            },
            req: match facts.req_unit {
                Some(f) if unit_sure(&unsure, f) => case_pair(f, tables, unicode),
                _ => None,
            },
            min_length: usize::try_from(facts.min_length).unwrap_or(usize::MAX),
        }
    }

    /// Every fact [`StartOpt::ruled`] reads is checked over the program
    /// `p` (SO1 route B'): the minimum length is one `min_holds` gives,
    /// the start bitmap one `starts_hold` gives, the first code unit a
    /// pair `first_holds` gives and the required one a pair `req_holds`
    /// gives, both pairs units below 256 and sharing no unit.
    pub(crate) open spec fn checked_for(&self, p: Program<U>) -> bool {
        &&& min_holds(&p, self.min_length as int)
        &&& (self.bitmap matches Some(bits) ==> starts_hold(&p, bits))
        &&& (self.first matches Some((a, b)) ==> a.spec_value() < 256 && b.spec_value() < 256 && vm::starts::first_holds(
            &p,
            (a.spec_value() as u8, b.spec_value() as u8),
        ))
        &&& (self.req matches Some((a, b)) ==> a.spec_value() < 256 && b.spec_value() < 256 && vm::starts::req_holds(
            &p,
            (a.spec_value() as u8, b.spec_value() as u8),
        ))
        &&& (self.first matches Some((a, b)) ==> (self.req matches Some((c, d)) ==> c.spec_value() != a.spec_value()
            && c.spec_value() != b.spec_value() && d.spec_value() != a.spec_value() && d.spec_value() != b.spec_value()))
    }

    /// These facts skip every start the facts `study` skip: each start
    /// `study` rules out these rule out too, and where `study` keeps to
    /// the start of a line so do these. A search with them then makes no
    /// attempt upstream's search, with the study's facts, does not make,
    /// so no limit can trip on one.
    pub(crate) open spec fn dominates(&self, study: StartOpt<U>) -> bool {
        &&& forall|s: Seq<U>, q: int| study.ruled(s, q) ==> #[trigger] self.ruled(s, q)
        &&& (study.startline ==> self.startline)
    }

    /// Facts made with no smaller minimum length than the study's, its
    /// required unit where it has one and its start-of-line rule where it
    /// has one dominate the study's when the study has no start units: a
    /// first unit or bitmap of their own only rules out more, and with a
    /// first unit their required unit is looked for from one unit later,
    /// which rules out more again.
    pub(crate) proof fn lemma_dominates(&self, study: StartOpt<U>)
        requires
            study.first is None,
            study.bitmap is None,
            self.min_length >= study.min_length,
            study.req is Some ==> self.req == study.req,
            study.startline ==> self.startline,
        ensures
            self.dominates(study),
    {
        assert forall|s: Seq<U>, q: int| study.ruled(s, q) implies #[trigger] self.ruled(s, q) by {
            if q + study.min_length > s.len() {
                assert(q + self.min_length > s.len());
            } else {
                let (a, b) = study.req->Some_0;
                let k: int = if self.first is Some {
                    1
                } else {
                    0
                };
                assert(!exists|j: int| q + k <= j < s.len() && (#[trigger] s[j] == a || s[j] == b)) by {
                    if exists|j: int| q + k <= j < s.len() && (#[trigger] s[j] == a || s[j] == b) {
                        let j = choose|j: int| q + k <= j < s.len() && (#[trigger] s[j] == a || s[j] == b);
                        assert(q <= j < s.len() && (s[j] == a || s[j] == b));
                    }
                }
            }
        }
    }

    /// The optimizations' facts made from the program `prog` rather than
    /// taken from the study (SO1 route B'), each checked over it
    /// ([`StartOpt::checked_for`]): the minimum length `min_length`, which
    /// the caller checked over it (the gate's, [`Gate::new`], so
    /// `min_dist` is not run again), the start bitmap `start_bits` makes,
    /// and the first code unit that bitmap names when it has one unit or
    /// two (`bits_pair`), which then replaces the bitmap. The required code
    /// unit is the study's (`req`, its pair), kept where `req_check`
    /// confirms it and it shares no unit with the first code unit. The
    /// start-of-line rule is the study's (`startline`), kept as
    /// [`StartOpt::from_facts`] keeps it. The caller tells from the
    /// result whether it dominates the study's facts
    /// ([`StartOpt::dominates`]).
    // The required unit's values are checked below 256 before they are
    // cast to `u8`.
    #[allow(clippy::cast_possible_truncation)]
    pub(crate) fn from_program(
        prog: &VerifiedProgram<U>,
        startline: bool,
        req: Option<(U, U)>,
        min_length: usize,
    ) -> (r: StartOpt<U>)
        requires
            min_holds(&prog.program(), min_length as int),
        ensures
            r.checked_for(prog.program()),
            r.first is Some ==> !r.startline && r.bitmap is None,
            r.startline ==> r.bitmap is None,
            r.min_length == min_length,
            r.startline == (r.first is None && startline),
            r.req is None || r.req == req,
    {
        let p = prog.as_program();
        let bits = vm::starts::start_bits(p);
        let pair = match bits {
            Some(b) => vm::starts::bits_pair::<U>(&b),
            None => None,
        };
        let first = match pair {
            Some((a, b)) => {
                proof {
                    vm::starts::lemma_first_holds(p, bits->Some_0, (a, b));
                }
                match (U::from_value(a as u32), U::from_value(b as u32)) {
                    (Some(ua), Some(ub)) => {
                        proof {
                            assert((ua.spec_value() as u8, ub.spec_value() as u8) == (a, b));
                        }
                        Some((ua, ub))
                    },
                    _ => None,
                }
            },
            None => None,
        };
        let startline = first.is_none() && startline;
        let bitmap = if first.is_none() && !startline {
            bits
        } else {
            None
        };
        // A required unit that shares a unit with the first code unit's
        // pair (`(a){2,3}`, `a.*a`) is dropped: `req_holds` places it
        // anywhere from the start, so it may be the first unit itself,
        // and the search looks for it only after that unit.
        let req = match req {
            Some((a, b)) => {
                let (va, vb) = (a.value(), b.value());
                let apart = match first {
                    Some((f, g)) => va != f.value() && va != g.value() && vb != f.value() && vb != g.value(),
                    None => true,
                };
                if va < 256 && vb < 256 && apart && vm::starts::req_check(p, (va as u8, vb as u8)) {
                    Some((a, b))
                } else {
                    None
                }
            },
            None => None,
        };
        StartOpt {
            first,
            startline,
            bitmap,
            bitmap_units: match bitmap {
                Some(bits) => BitmapUnits::of(&bits),
                None => BitmapUnits::Many,
            },
            req,
            min_length,
        }
    }
}

/// A start bitmap with at most three units, which `memchr`, `memchr2`
/// and `memchr3` find (#184); more units, all ASCII, in one or two ranges
/// (`[0-9]`, `[0-9a-f]`), which [`find_in_ranges`] tests a word at a time;
/// `Many` tests the bitmap itself.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, StructuralEq)]
pub(crate) enum BitmapUnits {
    None,
    One(u8),
    Two(u8, u8),
    Three(u8, u8, u8),
    Ranges(UnitRanges),
    #[default]
    Many,
}

/// One or two ranges `lo..=hi` of ASCII units, as the words
/// [`find_in_ranges`] works with: `128 + hi` and `128 - lo` in every byte.
/// One range is stored twice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub(crate) struct UnitRanges {
    above: [u64; 2],
    below: [u64; 2],
}

impl UnitRanges {
    /// The bitmap as one or two ranges of ASCII units, when it is.
    fn of(bits: &[u8; 32]) -> Option<UnitRanges> {
        let mut k: usize = 16;
        while k < 32
            invariant
                16 <= k <= 32,
            decreases 32 - k,
        {
            if bits[k] != 0 {
                return None;
            }
            k += 1;
        }
        let mut first: Option<(u8, u8)> = None;
        let mut second: Option<(u8, u8)> = None;
        let mut c: u8 = 0;
        while c < 128
            invariant
                c <= 128,
                first matches Some((lo, hi)) ==> lo <= hi < 128,
                second matches Some((lo, hi)) ==> lo <= hi < 128,
            decreases 128 - c,
        {
            if !in_bitmap(bits, c) {
                c += 1;
                continue;
            }
            let lo = c;
            c += 1;
            while c < 128 && in_bitmap(bits, c)
                invariant
                    lo < c <= 128,
                decreases 128 - c,
            {
                c += 1;
            }
            if first.is_none() {
                first = Some((lo, c - 1));
            } else if second.is_none() {
                second = Some((lo, c - 1));
            } else {
                return None;
            }
        }
        let (a, b) = match (first, second) {
            (Some(a), Some(b)) => (a, b),
            (Some(a), None) => (a, a),
            _ => return None,
        };
        let (a_above, a_below) = range_words(a.0, a.1);
        let (b_above, b_below) = range_words(b.0, b.1);
        Some(UnitRanges { above: [a_above, b_above], below: [a_below, b_below] })
    }
}

/// `128 + hi` and `128 - lo` in every byte of a word.
fn range_words(lo: u8, hi: u8) -> (u64, u64)
    requires
        lo <= hi < 128,
{
    let above = 128 + hi as u64;
    let below = 128 - lo as u64;
    proof {
        assert(ONES * above <= u64::MAX && ONES * below <= u64::MAX) by (nonlinear_arith)
            requires
                ONES == 0x0101_0101_0101_0101u64,
                above <= 255,
                below <= 255,
        ;
    }
    (ONES * above, ONES * below)
}

/// A one in every byte of a word.
const ONES: u64 = 0x0101_0101_0101_0101;

/// [`BitmapUnits::of`]'s answer for `bits`, unstated: that it is one per
/// bitmap is what lets a caller say its units are its bitmap's
/// (`onepass::first_exit`).
pub(crate) uninterp spec fn units_of(bits: [u8; 32]) -> BitmapUnits;

impl BitmapUnits {
    /// The bitmap's units, a word at a time: this runs on every match
    /// call.
    ///
    /// Trusted (verus/theorems/EN4.md, S-s3-5): `as_chunks` and
    /// `u64::from_le_bytes`, which vstd does not specify (it does specify
    /// `trailing_zeros`); the slot write is a `get_mut`. The contract says
    /// only that the answer is the bitmap's ([`units_of`]): any variant is a
    /// bitmap scan's choice, which only `find_in_bitmap`'s result depends
    /// on.
    #[verifier::external_body]
    pub(crate) fn of(bits: &[u8; 32]) -> (r: BitmapUnits)
        ensures
            r == units_of(*bits),
    {
        let mut units = [0u8; 3];
        let mut n = 0;
        let mut base = 0u8;
        for chunk in bits.as_chunks::<8>().0 {
            // Bit `c` of the little-endian word is unit `base + c`.
            let mut word = u64::from_le_bytes(*chunk);
            while word != 0 {
                let Some(slot) = units.get_mut(n) else {
                    return UnitRanges::of(bits).map_or(BitmapUnits::Many, BitmapUnits::Ranges);
                };
                *slot = base | u8::try_from(word.trailing_zeros()).unwrap_or(0);
                n += 1;
                word &= word - 1;
            }
            base = base.wrapping_add(64);
        }
        match (n, units) {
            (0, _) => BitmapUnits::None,
            (1, [a, ..]) => BitmapUnits::One(a),
            (2, [a, b, _]) => BitmapUnits::Two(a, b),
            (_, [a, b, c]) => BitmapUnits::Three(a, b, c),
        }
    }
}

/// The newline's unit when it is one unit (`PCRE2_NEWLINE_LF`, `_CR`,
/// `_NUL`).
fn one_unit_newline(newline: Newline) -> Option<u8> {
    match newline {
        Newline::Lf => Some(0x0a),
        Newline::Cr => Some(0x0d),
        Newline::Nul => Some(0),
        Newline::CrLf | Newline::Any | Newline::AnyCrLf => None,
    }
}

/// The position just after the first `nl` from `at - 1` in `bytes`, or the
/// end: the start-of-line skip's `memchr` (`StartScan::optimize`). Out of
/// line, so `optimize` stays within what LLVM inlines into the VM's
/// search loop (`Search::run_with`, `bumpalong`).
#[inline(never)]
fn line_after(bytes: &[u8], at: usize, nl: u8) -> (r: usize)
    requires
        0 < at <= bytes@.len(),
    ensures
        at <= r <= bytes@.len(),
{
    let hay: &[u8] = match bytes.get(at - 1..) {
        Some(h) => h,
        None => &[],
    };
    // (`hay` is `bytes` from `at - 1`, so `i` is at most `bytes.len() - at`.)
    match memchr1(nl, hay) {
        Some(i) if i <= bytes.len() - at => at + i,
        _ => bytes.len(),
    }
}

/// `memchr::memchr(a, hay)`: the first `a`.
///
/// Trusted (verus/theorems/EN4.md, S-s3-6): the `memchr` crate.
#[verifier::external_body]
#[inline(always)]
pub(crate) fn memchr1(a: u8, hay: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < hay@.len(),
        r matches Some(i) ==> hay@[i as int] == a && forall|j: int| 0 <= j < i ==> hay@[j] != a,
        r is None ==> forall|i: int| 0 <= i < hay@.len() ==> hay@[i] != a,
{
    memchr::memchr(a, hay)
}

/// The lead position [`Lead::occurs`] searches for: of its first `len`
/// positions (at most [`LEAD_MAX`]), the one whose unit the `memchr`
/// crate's byte-frequency heuristic ranks rarest (`Pair`'s first index),
/// a caseless position ranked as a space, so an exact unit is preferred.
/// 0 for a lead of one position.
///
/// The needle is built here; only the ranking is trusted ([`rare_index`]).
pub(crate) fn rare_position(units: &[(u8, u8); LEAD_MAX], len: usize) -> usize {
    let n = if len < LEAD_MAX { len } else { LEAD_MAX };
    let mut needle: Vec<u8> = Vec::new();
    // Out of memory takes position 0, which is always correct; only the
    // search is slower.
    if crate::vm::verify::vec_try_reserve_exact(&mut needle, n).is_err() {
        return 0;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n <= LEAD_MAX,
            i <= n,
            needle@.len() == i,
            crate::budget::spec_capacity(&needle) >= n,
        decreases n - i,
    {
        let (a, b) = units[i];
        crate::budget::push_within(&mut needle, if a == b { a } else { b' ' });
        i += 1;
    }
    rare_index(needle.as_slice())
}

/// The index of `needle`'s rarest unit by the `memchr` crate's
/// byte-frequency heuristic (`Pair`'s first index), 0 where it makes no
/// pair.
///
/// Trusted (verus/theorems/EN4.md, S-s3-19): the `memchr` crate. No
/// contract: `occurs` takes position 0 for a value out of range, and only
/// how many candidates it compares depends on the choice.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
fn rare_index(needle: &[u8]) -> usize {
    memchr::arch::all::packedpair::Pair::new(needle).map_or(0, |p| usize::from(p.index1()))
}

/// `memchr::memchr2(a, b, hay)`: the first `a` or `b`.
///
/// Trusted (verus/theorems/EN4.md, S-s3-6): the `memchr` crate.
#[verifier::external_body]
#[inline(always)]
pub(crate) fn memchr2(a: u8, b: u8, hay: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < hay@.len(),
        r matches Some(i) ==> forall|j: int| 0 <= j < i ==> hay@[j] != a && hay@[j] != b,
        r is None ==> forall|i: int| 0 <= i < hay@.len() ==> hay@[i] != a && hay@[i] != b,
{
    memchr::memchr2(a, b, hay)
}

/// `memchr::memchr3(a, b, c, hay)`: the first `a`, `b` or `c`.
///
/// Trusted (verus/theorems/EN4.md, S-s3-6): the `memchr` crate.
#[verifier::external_body]
#[inline(always)]
pub(crate) fn memchr3(a: u8, b: u8, c: u8, hay: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < hay@.len(),
        r matches Some(i) ==> forall|j: int| 0 <= j < i ==> hay@[j] != a && hay@[j] != b && hay@[j] != c,
        r is None ==> forall|i: int| 0 <= i < hay@.len() ==> hay@[i] != a && hay@[i] != b && hay@[i] != c,
{
    memchr::memchr3(a, b, c, hay)
}

/// `s.get(pos..)` on bytes, verified (`vm::exec::suffix` is the trusted
/// one for every width).
pub(crate) fn suffix(s: &[u8], pos: usize) -> (r: Option<&[u8]>)
    ensures
        r is Some <==> pos <= s@.len(),
        r matches Some(t) ==> t@ == s@.subrange(pos as int, s@.len() as int),
{
    if pos <= s.len() {
        Some(vstd::slice::slice_subrange(s, pos, s.len()))
    } else {
        None
    }
}

/// The first unit in `hay` that is `a` or `b` (one unit when they are
/// equal): `memchr` or `memchr2` in the 8-bit library, upstream's loop in
/// the others. Inlined, as the scans it replaced were.
// Nested `if let`s, not a tuple pattern over three results.
#[allow(clippy::collapsible_if)]
#[inline(always)]
pub(crate) fn find_either<U: CodeUnit>(hay: &[U], a: U, b: U) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < hay@.len(),
        r matches Some(i) ==> forall|j: int| 0 <= j < i ==> hay@[j] != a && hay@[j] != b,
        r is None ==> forall|j: int| 0 <= j < hay@.len() ==> hay@[j] != a && hay@[j] != b,
{
    if let Some(bytes) = as_bytes(hay) {
        if let Ok(x) = u8::try_from(a.value()) {
            if let Ok(y) = u8::try_from(b.value()) {
                proof {
                    lemma_bytes_name_units(hay@, bytes@, a, b, x, y);
                }
                return if x == y {
                    memchr1(x, bytes)
                } else {
                    memchr2(x, y, bytes)
                };
            }
        }
    }
    proof {
        U::lemma_eq_spec();
    }
    if a == b {
        U::find_unit(hay, a)
    } else {
        position_either(hay, a, b)
    }
}

/// A unit of `hay` whose byte in `bytes` (its value) is neither `x` (`a`'s
/// value) nor `y` (`b`'s) is neither `a` nor `b`: a unit's value names it.
proof fn lemma_bytes_name_units<U: CodeUnit>(hay: Seq<U>, bytes: Seq<u8>, a: U, b: U, x: u8, y: u8)
    requires
        bytes.len() == hay.len(),
        forall|i: int| 0 <= i < hay.len() ==> bytes[i] as u32 == #[trigger] hay[i].spec_value(),
        x as u32 == a.spec_value(),
        y as u32 == b.spec_value(),
    ensures
        forall|j: int| 0 <= j < hay.len() && bytes[j] != x && bytes[j] != y ==> hay[j] != a && hay[j] != b,
{
    assert forall|j: int| 0 <= j < hay.len() && bytes[j] != x && bytes[j] != y implies hay[j] != a && hay[j]
        != b by {
        assert(bytes[j] as u32 == hay[j].spec_value());
    }
}

/// The first unit in `hay` that is `a` or `b`. The index stays below the
/// length, so the increment needs no overflow check and the loop is
/// `hay.iter().position(..)`'s.
#[inline(always)]
fn position_either<U: CodeUnit>(hay: &[U], a: U, b: U) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < hay@.len(),
        r matches Some(i) ==> forall|j: int| 0 <= j < i ==> hay@[j] != a && hay@[j] != b,
        r is None ==> forall|j: int| 0 <= j < hay@.len() ==> hay@[j] != a && hay@[j] != b,
{
    let mut i = 0;
    while i < hay.len()
        invariant
            i <= hay@.len(),
            forall|j: int| 0 <= j < i ==> hay@[j] != a && hay@[j] != b,
        decreases hay@.len() - i,
    {
        let u = hay[i];
        proof {
            U::lemma_eq_spec();
        }
        if u == a || u == b {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first unit in `hay` that is in the start bitmap `bits`.
pub(crate) fn find_in_bitmap<U: CodeUnit>(hay: &[U], bits: &[u8; 32], units: BitmapUnits) -> (r: Option<
    usize,
>)
    ensures
        r matches Some(i) ==> i < hay@.len(),
{
    let Some(bytes) = as_bytes(hay) else {
        return position_in_bitmap(hay, bits);
    };
    match units {
        BitmapUnits::None => None,
        BitmapUnits::One(a) => memchr1(a, bytes),
        BitmapUnits::Two(a, b) => memchr2(a, b, bytes),
        BitmapUnits::Three(a, b, c) => memchr3(a, b, c, bytes),
        BitmapUnits::Ranges(ranges) => find_in_ranges(bytes, &ranges, bits),
        // One load and a mask per unit: a 256-entry table is no faster.
        BitmapUnits::Many => {
            let mut i = 0;
            while i < bytes.len()
                invariant
                    bytes@.len() == hay@.len(),
                decreases bytes@.len() - i,
            {
                if in_bitmap(bits, bytes[i]) {
                    return Some(i);
                }
                i += 1;
            }
            None
        },
    }
}

/// The first unit in `hay` in `ranges`, the start bitmap `bits` (which
/// tests the last few units), eight units a word at a time. A byte's test
/// is `lo <= unit <= hi` on its low seven bits, for a unit below 128: the
/// sum and difference stay inside the byte, so no carry or borrow reaches
/// its neighbours, and bit 7 of each is the bound's answer.
#[inline(always)]
fn find_in_ranges(hay: &[u8], ranges: &UnitRanges, bits: &[u8; 32]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < hay@.len(),
{
    broadcast use vstd::std_specs::bits::axiom_u64_trailing_zeros;

    let mut at = 0;
    while hay.len() - at >= 8
        invariant
            at <= hay@.len(),
        decreases hay@.len() - at,
    {
        let x = word_at(hay, at);
        let low = x & (ONES * 0x7f);
        let found = (ranges.above[0].wrapping_sub(low) & low.wrapping_add(ranges.below[0])
            | ranges.above[1].wrapping_sub(low) & low.wrapping_add(ranges.below[1]))
            & !x
            & (ONES * 0x80);
        if found != 0 {
            // The first unit is the word's lowest byte.
            return Some(at + (found.trailing_zeros() / 8) as usize);
        }
        at += 8;
    }
    while at < hay.len()
        invariant
            at <= hay@.len(),
        decreases hay@.len() - at,
    {
        if in_bitmap(bits, hay[at]) {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// The eight units of `hay` from `at` as a little-endian word, its lowest
/// byte the first unit.
#[inline(always)]
fn word_at(hay: &[u8], at: usize) -> (r: u64)
    requires
        at + 8 <= hay@.len(),
    ensures
        forall|j: int| 0 <= j < 8 ==> #[trigger] byte_of(r, j) == hay@[at + j] as u64,
{
    let r = hay[at] as u64 | (hay[at + 1] as u64) << 8 | (hay[at + 2] as u64) << 16 | (hay[at + 3] as u64) << 24
        | (hay[at + 4] as u64) << 32 | (hay[at + 5] as u64) << 40 | (hay[at + 6] as u64) << 48
        | (hay[at + 7] as u64) << 56;
    proof {
        let (c0, c1, c2, c3, c4, c5, c6, c7) = (hay@[at as int] as u64, hay@[at + 1] as u64, hay@[at + 2] as u64, hay@[at + 3] as u64, hay@[at + 4] as u64, hay@[at + 5] as u64, hay@[at + 6] as u64, hay@[at + 7] as u64);
        assert(
            (r >> 0u64) & 0xff == c0 && (r >> 8u64) & 0xff == c1 && (r >> 16u64) & 0xff == c2 && (r >> 24u64) & 0xff == c3
                && (r >> 32u64) & 0xff == c4 && (r >> 40u64) & 0xff == c5 && (r >> 48u64) & 0xff == c6 && (r >> 56u64) & 0xff == c7
        ) by (bit_vector)
            requires
                c0 < 256 && c1 < 256 && c2 < 256 && c3 < 256 && c4 < 256 && c5 < 256 && c6 < 256 && c7 < 256,
                r == c0 | (c1 << 8u64) | (c2 << 16u64) | (c3 << 24u64) | (c4 << 32u64) | (c5 << 40u64) | (c6 << 48u64) | (c7 << 56u64),
        ;
        assert forall|j: int| 0 <= j < 8 implies #[trigger] byte_of(r, j) == hay@[at + j] as u64 by {
            if j == 0 {} else if j == 1 {} else if j == 2 {} else if j == 3 {} else if j == 4 {} else if j == 5 {} else if j == 6 {} else {}
        }
    }
    r
}

/// The first unit in `hay` in the start bitmap, a unit above 255 testing bit
/// 255 (the loop is [`position_either`]'s).
#[inline(always)]
fn position_in_bitmap<U: CodeUnit>(hay: &[U], bits: &[u8; 32]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < hay@.len(),
{
    let mut i = 0;
    while i < hay.len()
        invariant
            i <= hay@.len(),
        decreases hay@.len() - i,
    {
        if in_bitmap_wide(bits, hay[i].value()) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn in_bitmap(bits: &[u8; 32], c: u8) -> (r: bool)
    ensures
        r == bit_has(*bits, c),
{
    proof {
        assert(c / 8 < 32) by (bit_vector);
    }
    match bits.get((c / 8) as usize) {
        Some(byte) => {
            proof {
                assert(c & 7 < 8) by (bit_vector);
            }
            *byte & (1u8 << (c & 7)) != 0
        },
        None => false,
    }
}

/// [`in_bitmap`] for a unit of any width: one above 255 (16- and 32-bit)
/// tests bit 255, as upstream's scans do.
#[inline]
fn in_bitmap_wide(bits: &[u8; 32], c: u32) -> (r: bool)
    ensures
        r == wide_has(*bits, c),
{
    in_bitmap(bits, u8::try_from(c).unwrap_or(u8::MAX))
}

/// A program that starts with `\b` or `\B` from the character tables
/// (#320). An attempt where the units on either side of the start decide
/// that it fails ([`Boundary::fails_at`]) fails at its first instruction,
/// after one match call and no frame, having inspected those two units, so
/// the loop goes on as after that failure without running it.
///
/// The attempt is unobservable when: the pattern has no callout points
/// and no verbs ([`run_with_prefilter`]'s `quiet`), so no flag, mark or skip count
/// differs in a later attempt; it does not memoize, as each attempt counts
/// toward the warm-up; matching is not partial, so the end is never
/// reached; and the search is neither anchored nor `FIRSTLINE`. An attempt
/// of the fragment has already run and failed, so the limits (one match
/// call and the slots' and registers' heap, the same in every attempt)
/// cannot trip in it.
#[derive(Clone, Copy, Debug)]
struct Boundary<'p> {
    /// `\B`
    negated: bool,
    /// UTF mode: only a unit below 128 is a character of its own.
    utf: bool,
    tables: &'p Tables,
}

impl<'p> Boundary<'p> {
    /// The boundary fails at `at` in `subject` (cut at the fragment's
    /// end), which has a unit there, as the VM's `\b` decides it: a
    /// character before `at` (none at `floor`) and the one at `at`, each a
    /// word character or not by the tables (none is above 255).
    /// `false` when a unit is not a character of its own.
    ///
    /// It answers `false` where `subject` has no unit at `at`.
    #[inline]
    fn fails_at<U: CodeUnit>(&self, subject: &[U], at: usize, floor: usize) -> (r: bool)
        ensures
            r ==> at < subject@.len(),
    {
        let Some(after) = subject.get(at).and_then(|&u| self.word(u)) else {
            return false;
        };
        let before = if at > floor {
            match subject.get(at - 1).and_then(|&u| self.word(u)) {
                Some(w) => w,
                None => return false,
            }
        } else {
            false
        };
        (before != after) == self.negated
    }

    /// Whether the character that is the unit `u` is a word character;
    /// `None` in UTF mode for a unit that may be part of a longer one.
    #[inline]
    fn word<U: CodeUnit>(&self, u: U) -> Option<bool> {
        let v = u.value();
        if self.utf && v > 0x7f {
            return None;
        }
        Some(u8::try_from(v).is_ok_and(|b| self.tables.is_word(b)))
    }
}

/// What the start-of-match optimizations decided.
pub(crate) enum Start {
    /// Attempt a match here.
    At(usize),
    /// No match can start here or later: end the search.
    Stop,
}

/// What one VM attempt returned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Tried {
    outcome: Outcome,
    /// The mark it left: on a match the matching path's, otherwise the
    /// last one seen.
    mark: Option<u32>,
    inspected: Inspected,
}

/// An attempt that matched, or that matched partially.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Hit {
    /// Where the attempt started.
    at: usize,
    /// The end of the match (the end of the characters for a partial
    /// match).
    end: usize,
    /// What the attempt inspected.
    inspected: Inspected,
}

/// What a search found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Found {
    Match(Hit),
    /// The first attempt that reached the end of the subject.
    Partial(Hit),
}

/// What the search found, the last mark left by a failed attempt, and
/// whether its last fragment's search ended where a start-of-match test
/// found nothing in the rest of the subject that could start a match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SearchResult {
    result: Option<Found>,
    nomatch_mark: Option<u32>,
    /// The search stopped where the first code unit, the start bitmap, the
    /// required code unit, the minimum length, the prefilter or the offset
    /// limit ruled out every start from there to the end of the subject
    /// ([`Search::bumpalong`]). A fragment after that point would make no
    /// attempt: each of those tests runs at its start, before any attempt,
    /// and finds nothing there either. The prefilter is the exception: where
    /// a first code unit, a bitmap or the start-of-line rule picks the
    /// positions, it runs after a fragment's first failed attempt, which
    /// such a fragment would still make. That attempt cannot match (the
    /// prefilter found no match from there on); only a default limit it
    /// would reach is lost (ABI-004).
    exhausted: bool,
}

/// Where the backtracking JIT's search ([`Search::search_range`]) leaves
/// the bumpalong loop: with its answer, at a start to go on from with the
/// VM, or (`Vm`) where it began, nothing tried.
enum Ranged {
    Done(Option<Found>),
    Resume(usize),
    Vm,
}

/// One VM attempt: the bumpalong loop's view of the matcher, so it can be
/// tested with scripted outcomes (the tests' impl for an `FnMut`, outside
/// `verus!`). The driver's is [`VmAttempt`].
trait Attempt<U: CodeUnit> {
    /// What the attempts of a search over `subject` keep true between
    /// them.
    spec fn inv(&self, subject: Seq<U>) -> bool;

    /// The capture slots the last attempt left are unset or at most `len`.
    spec fn slots_ok(&self, len: int) -> bool;

    /// What no attempt changes: the subject the search runs over, and
    /// where its first fragment starts.
    spec fn fixed(&self) -> (Seq<U>, int, bool);
    /// The start positions attempted so far.
    spec fn tried(&self) -> Set<int>;

    /// The program the attempts run; an attempt keeps it.
    spec fn program(&self) -> Program<U>;

    /// What an attempt that matched from `at` to `end` over `subject`, with
    /// partial matching `partial`, guarantees of the match (for the VM,
    /// the witness invariant: verus/theorems/SO1.md).
    spec fn witnessed(&self, subject: Seq<U>, partial: PartialMode, at: int, end: int) -> bool;

    /// What an attempt that returned `r` ran, for the VM spec: over the
    /// attempt view `v`, from the position `at` (VS7).
    spec fn ran(&self, v: vm::spec::AttemptView<U>, at: int, r: Tried) -> bool;

    /// The attempts answer as the VM spec's state model (SR1): for the VM,
    /// a program that is `specified_c` with no memo points.
    spec fn covered(&self) -> bool;

    /// The attempts carry what the state model's answer for a program
    /// with the unnamed verbs or a lone `\X` needs (VS-verbs, VS-X-b,
    /// #1720): for the VM, a sound Regional_Indicator cache
    /// (`vm::exec::ri_ready`). An attempt with no error over a search
    /// without partial matching keeps it.
    spec fn cv_ready(&self) -> bool;

    /// What an attempt that returned `o`, leaving the slots `slots`, ran
    /// while [`Attempt::cv_ready`] held: for the VM, for a program
    /// `specified_cv` admits with no memo points and partial matching off
    /// (and, for one with a callout point, no callout function),
    /// an outcome other than an error is the state model's
    /// (`vm::exec::attempt_ran_cv`).
    spec fn ran_cv(&self, input: Input<'_, U>, bounds: Bounds, o: Outcome, slots: Seq<Option<usize>>) -> bool;

    /// The marks the last attempt left: the match's mark and the last
    /// mark the search carries to its next attempt (VS-mark-b, part 2h).
    spec fn marks(&self) -> (Option<u32>, Option<u32>);

    /// What an attempt that returned `o`, leaving the slots `slots` and
    /// the marks `marks` ([`Attempt::marks`]), ran while
    /// [`Attempt::cv_ready`] held, from the last mark the search carried
    /// into it (VS-mark-b, part 2h): for the VM, for a program
    /// `specified_cm` admits with a mark-setting verb and no memo points
    /// and partial matching off, an outcome other than an error is the
    /// run with marks' (`vm::exec::attempt_ran_cm`).
    spec fn ran_cm(
        &self,
        input: Input<'_, U>,
        bounds: Bounds,
        o: Outcome,
        slots: Seq<Option<usize>>,
        marks: (Option<u32>, Option<u32>),
    ) -> bool;

    /// The capture slots the last attempt left (SR1).
    spec fn slots(&self) -> Seq<Option<usize>>;

    /// [`Attempt::may_range`], as a spec.
    spec fn spec_may_range(&self) -> bool;

    /// The work of the attempts so far (WB3).
    spec fn tally(&self) -> WorkTally;

    /// What one unit of [`Attempt::tally`]'s bound pays for (WB3); no
    /// attempt changes it.
    spec fn wb(&self) -> int;

    /// Runs one attempt. One that matches leaves its capture slots inside
    /// the subject. The attempt's start is recorded in [`Attempt::tried`].
    /// A covered attempt answers as the state model (SR1). It counts as
    /// one attempt in [`Attempt::tally`], and its work keeps the tally
    /// within its bound (WB3).
    fn attempt(&mut self, input: &Input<'_, U>, bounds: &Bounds) -> (r: Tried)
        requires
            old(self).inv(input.subject@),
        ensures
            final(self).wb() == old(self).wb(),
            final(self).tally().attempts == old(self).tally().attempts + 1,
            old(self).tally().bounded(old(self).wb()) ==> final(self).tally().bounded(old(self).wb()),
            final(self).inv(input.subject@),
            final(self).fixed() == old(self).fixed(),
            final(self).tried() == old(self).tried().insert(input.at as int),
            final(self).program() == old(self).program(),
            final(self).covered() == old(self).covered(),
            old(self).covered() ==> vm::exec::ran_c(
                old(self).program(),
                *input,
                *bounds,
                r.outcome,
                final(self).slots(),
            ),
            old(self).ran_cv(*input, *bounds, r.outcome, final(self).slots()),
            old(self).ran_cm(*input, *bounds, r.outcome, final(self).slots(), final(self).marks()),
            // VS-mark-b, part 2h: the mark an attempt with no error reports
            // is the match's on a match, else the last one.
            !(r.outcome is Error) ==> r.mark == if r.outcome is Match {
                final(self).marks().0
            } else {
                final(self).marks().1
            },
            bounds.partial == PartialMode::Off && !(r.outcome is Error) ==> final(self).cv_ready() == old(self).cv_ready(),
            r.outcome matches Outcome::Match { end, .. } ==> final(self).witnessed(
                input.subject@,
                bounds.partial,
                input.at as int,
                end as int,
            ),
            r.outcome is Match ==> final(self).slots_ok(input.subject@.len() as int),
            old(self).ran(vm::exec::start_view(*input, *bounds, input.at), input.at as int, r),
    ;

    /// What a search in one go that returned `r` answers for the VM spec
    /// ([`Attempt::range`]): for the VM, under `PCRE2_MATCH_INVALID_UTF`,
    /// the attempts of the first fragment over each end it may have, which
    /// the lazy search's validation then picks (#835, `vm::bt::cut_answers`).
    spec fn ranged(&self, input: Input<'_, U>, bounds: Bounds, hi: int, r: Option<(usize, Tried)>) -> bool;

    /// Whether the attempts may take a search in one go ([`Attempt::range`]).
    fn may_range(&self) -> (r: bool)
        ensures
            r == self.spec_may_range(),
    ;

    /// The search over the starts `input.at..=hi` in one go (BT-F), when the
    /// attempts can take it: `None`, with nothing tried, when they cannot;
    /// else no match from any start, or the match of the attempt at `q`,
    /// every start before it tried, or (`Skip { to }`) every start before
    /// `q` tried and failed, the search to go on at `to` (#835: the code
    /// bailed at a unit at or above 0x80). A match leaves its capture slots inside
    /// the subject. It leaves [`Attempt::tally`] as it is: its work is the
    /// native code's.
    fn range(&mut self, input: &Input<'_, U>, bounds: &Bounds, hi: usize) -> (r: Option<(usize, Tried)>)
        requires
            old(self).inv(input.subject@),
            input.at <= hi <= input.subject@.len(),
        ensures
            final(self).wb() == old(self).wb(),
            final(self).tally() == old(self).tally(),
            final(self).inv(input.subject@),
            final(self).fixed() == old(self).fixed(),
            final(self).program() == old(self).program(),
            r is None ==> final(self).tried() == old(self).tried(),
            final(self).covered() == old(self).covered(),
            final(self).cv_ready() == old(self).cv_ready(),
            r matches Some((q, t)) ==> (t.outcome is Match || t.outcome is NoMatch || t.outcome is Skip) && input.at <= q <= hi,
            r matches Some((q, t)) ==> (t.outcome matches Outcome::Skip { to } ==> q <= to <= input.subject@.len()),
            r matches Some((q, t)) ==> (t.outcome matches Outcome::Match { end, .. } ==> final(self).witnessed(
                input.subject@,
                bounds.partial,
                q as int,
                end as int,
            )),
            r matches Some((_, t)) ==> (t.outcome is Match ==> final(self).slots_ok(input.subject@.len() as int)),
            final(self).ranged(*input, *bounds, hi as int, r),
    ;
}

/// The match error for an argument check: the code at offset 0.
fn fail(code: i32) -> (r: MatchError)
    ensures
        r == fail_spec(code),
{
    MatchError { code, offset: 0 }
}

/// [`fail`], as a spec.
spec fn fail_spec(code: i32) -> MatchError {
    MatchError { code, offset: 0 }
}

/// The partial matching the match options ask for: `PCRE2_PARTIAL_HARD`
/// wins when both are set.
#[inline(always)]
fn partial_mode(opts: u32) -> (r: PartialMode)
    ensures
        r == partial_spec(opts),
        (r == PartialMode::Hard) == (opts & PARTIAL_HARD != 0),
{
    if opts & PARTIAL_HARD != 0 {
        PartialMode::Hard
    } else if opts & PARTIAL_SOFT != 0 {
        PartialMode::Soft
    } else {
        PartialMode::Off
    }
}

/// [`partial_mode`], as a spec.
spec fn partial_spec(opts: u32) -> PartialMode {
    if opts & PARTIAL_HARD != 0 {
        PartialMode::Hard
    } else if opts & PARTIAL_SOFT != 0 {
        PartialMode::Soft
    } else {
        PartialMode::Off
    }
}

/// What the argument checks refuse, in upstream's order (`check_args`).
spec fn arg_error(popts: u32, opts: u32, offset_limit: usize, start_offset: int, len: int) -> Option<
    MatchError,
> {
    if opts & !PUBLIC_MATCH_OPTIONS != 0 {
        Some(fail_spec(codes::ERROR_BADOPTION))
    } else if start_offset > len {
        Some(fail_spec(codes::ERROR_BADOFFSET))
    } else if partial_spec(opts) != PartialMode::Off && (popts | opts) & ENDANCHORED != 0 {
        Some(fail_spec(codes::ERROR_BADOPTION))
    } else if offset_limit != UNSET && popts & USE_OFFSET_LIMIT == 0 {
        Some(fail_spec(codes::ERROR_BADOFFSETLIMIT))
    } else {
        None
    }
}

/// [`arg_error`] for a call of [`run`].
spec fn call_error<U>(pattern: &Pattern<'_, U>, len: int, start_offset: int, options: &MatchOptions) -> Option<
    MatchError,
> {
    arg_error(
        pattern.program.program().compile_options,
        options.options,
        options.limits.offset_limit,
        start_offset,
        len,
    )
}

/// The pattern is UTF with `PCRE2_MATCH_INVALID_UTF`.
spec fn invalid_utf<U>(pattern: &Pattern<'_, U>) -> bool {
    pattern.program.program().utf && pattern.program.program().compile_options & MATCH_INVALID_UTF != 0
}

/// [`run`]'s checks before the search: the argument checks in upstream's
/// order, then the UTF subject check, which `skip_utf` leaves to the
/// caller (the first fragment's end found as the search reads, #271).
/// The first fragment to search.
#[inline(always)]
fn check_args<U: CodeUnit>(
    pattern: &Pattern<'_, U>,
    subject: &[U],
    start_offset: usize,
    options: &MatchOptions,
    skip_utf: bool,
) -> (r: Result<Fragment, MatchError>)
    ensures
        call_error(pattern, subject@.len() as int, start_offset as int, options) matches Some(e) ==> r
            == Err::<Fragment, MatchError>(e),
        call_error(pattern, subject@.len() as int, start_offset as int, options) is None && skip_utf
            ==> r == Ok::<Fragment, MatchError>(
            Fragment {
                start: start_offset,
                end: subject@.len() as usize,
                floor: 0,
                notbol: false,
                noteol: false,
            },
        ),
        call_error(pattern, subject@.len() as int, start_offset as int, options) is None && !skip_utf
            && invalid_utf(pattern) ==> r == Ok::<Fragment, MatchError>(
            invalid_utf_first(subject@, start_offset as int, pattern.facts.max_lookbehind),
        ),
        options.options & !PUBLIC_MATCH_OPTIONS != 0 ==> r == Err::<Fragment, MatchError>(fail_spec(codes::ERROR_BADOPTION)),
        options.options & !PUBLIC_MATCH_OPTIONS == 0 && start_offset > subject@.len() ==> r
            == Err::<Fragment, MatchError>(fail_spec(codes::ERROR_BADOFFSET)),
        r matches Err(e) ==> e.offset <= subject@.len(),
        r matches Ok(f) ==> fragment_ok(f, subject@.len() as int) && start_offset <= f.start,
        r matches Ok(f) ==> (!invalid_utf(pattern) ==> f.start == start_offset),
        r matches Ok(f) ==> (!invalid_utf(pattern) ==> f.floor == 0 || f.floor == U::spec_back_chars(
            subject@,
            start_offset as int,
            lookbehind_units(pattern.facts.max_lookbehind),
        )),
{
    let prog = pattern.program.as_program();
    let facts = &pattern.facts;
    let opts = options.options;
    let popts = prog.compile_options;
    if opts & !PUBLIC_MATCH_OPTIONS != 0 {
        return Err(fail(codes::ERROR_BADOPTION));
    }
    if start_offset > subject.len() {
        return Err(fail(codes::ERROR_BADOFFSET));
    }
    let partial = partial_mode(opts);
    if !matches!(partial, PartialMode::Off) && (popts | opts) & ENDANCHORED != 0 {
        return Err(fail(codes::ERROR_BADOPTION));
    }
    if options.limits.offset_limit != UNSET && popts & USE_OFFSET_LIMIT == 0 {
        return Err(fail(codes::ERROR_BADOFFSETLIMIT));
    }
    let allow_invalid = prog.utf && popts & MATCH_INVALID_UTF != 0;
    let first = if !skip_utf && prog.utf && (opts & NO_UTF_CHECK == 0 || allow_invalid) {
        check_subject(subject, start_offset, facts.max_lookbehind, allow_invalid)?
    } else {
        Fragment {
            start: start_offset,
            end: subject.len(),
            floor: 0,
            notbol: false,
            noteol: false,
        }
    };
    Ok(first)
}

/// [`run`]'s result from what the search found: on a match the capture
/// pairs that fit ([`fill_ovector`]) and the match's facts; on a partial
/// match pair 0 is the attempt's start and the subject's end (if two
/// slots fit) and nothing else is written; with no match nothing is
/// written.
#[inline(always)]
fn report(
    found: SearchResult,
    state: &MatchState,
    ovector: &mut [usize],
    subject_len: usize,
) -> (r: Result<MatchReport, MatchError>)
    requires
        found.result matches Some(Found::Match(_)) ==> slots_within(state.slots@, subject_len as int),
        found.result matches Some(Found::Partial(hit)) ==> hit.at <= subject_len,
    ensures
        r matches Err(e) ==> e.offset == 0,
        r matches Err(e) ==> e.code == INTERNAL,
        final(ovector)@.len() == old(ovector)@.len(),
        ov_within(old(ovector)@, final(ovector)@, subject_len as int),
        found.result is None ==> final(ovector)@ == old(ovector)@ && (r matches Ok(m) && m.status
            == MatchStatus::NoMatch),
        found.result matches Some(Found::Partial(hit)) ==> (hit.at <= subject_len ==> (r matches Ok(m)
            && m.status == MatchStatus::Partial && m.startchar == hit.at && m.rightchar == subject_len)
            && (old(ovector)@.len() >= 2 ==> final(ovector)@ == old(ovector)@.update(0, hit.at).update(
            1,
            subject_len as usize,
        )) && (old(ovector)@.len() < 2 ==> final(ovector)@ == old(ovector)@)),
        r matches Ok(m) && m.status == MatchStatus::Matched ==> found.result matches Some(
            Found::Match(_),
        ),
        found.result matches Some(Found::Match(hit)) ==> (r matches Ok(m) ==> m.startchar == hit.at),
{
    match found.result {
        Some(Found::Match(hit)) => {
            let captures = match fill_ovector(state.slots.as_slice(), ovector, subject_len) {
                Ok(c) => c,
                Err(code) => return Err(fail(code)),
            };
            Ok(MatchReport {
                status: MatchStatus::Matched,
                captures,
                mark: state.mark(),
                startchar: hit.at,
                leftchar: hit.inspected.left,
                rightchar: if hit.inspected.right > hit.end {
                    hit.inspected.right
                } else {
                    hit.end
                },
            })
        },
        Some(Found::Partial(hit)) => {
            if ovector.len() >= 2 {
                write_pair(ovector, 0, [hit.at, subject_len]);
            }
            Ok(MatchReport {
                status: MatchStatus::Partial,
                captures: 0,
                mark: found.nomatch_mark,
                startchar: hit.at,
                leftchar: hit.inspected.left,
                rightchar: subject_len,
            })
        },
        None => Ok(MatchReport {
            status: MatchStatus::NoMatch,
            captures: 0,
            mark: found.nomatch_mark,
            startchar: 0,
            leftchar: 0,
            rightchar: 0,
        }),
    }
}

/// `partial.map(Found::Partial)`.
// Verus does not specify `Option::map` with a variant constructor.
#[allow(clippy::manual_map)]
fn found_partial(partial: Option<Hit>) -> (r: Option<Found>)
    ensures
        partial matches Some(h) ==> r == Some(Found::Partial(h)),
        partial is None ==> r is None,
{
    match partial {
        Some(h) => Some(Found::Partial(h)),
        None => None,
    }
}

impl<U: CodeUnit> Search<'_, U> {
    /// Runs the bumpalong loop over `first` and, with `MATCH_INVALID_UTF`,
    /// over each later fragment while nothing matches. `attempt` runs one
    /// VM attempt. Each fragment ends further on than the one before, so
    /// the loop ends.
    ///
    /// WB3: every attempt starts later than the one before, so the search
    /// makes at most one attempt per position of the subject and one at
    /// its end, and their work keeps the tally within its bound.
    ///
    /// WB4: the start scans before the attempts cover at most seven units
    /// per position of the subject, and five, which `spent` counts.
    #[inline(always)]
    fn run_with<A: Attempt<U>>(
        &self,
        first: Fragment,
        attempt: &mut A,
        cut: &mut Option<SearchResult>,
        Tracked(spent): Tracked<&mut Ghost<int>>,
    ) -> (r: Result<SearchResult, i32>)
        requires
            first.end <= self.subject@.len(),
            old(attempt).inv(self.subject@),
            self.anchored ==> self.prefilter is None,
            *old(cut) is None,
        ensures
            // #1751: a callout's PCRE2_ERROR_PARTIAL ended the search
            // (`Search::bumpalong`): the call answers `cut`, no match or the
            // partial match recorded before it, rather than the error.
            *final(cut) is Some ==> r == Err::<SearchResult, i32>(codes::ERROR_PARTIAL),
            *final(cut) matches Some(s) ==> !(s.result matches Some(Found::Match(_))),
            *final(cut) matches Some(s) ==> (s.result matches Some(Found::Partial(h)) ==> h.at <= self.subject@.len()),
            final(spent)@ <= old(spent)@ + 7 * self.subject@.len() + 5,
            final(attempt).wb() == old(attempt).wb(),
            old(attempt).tally().bounded(old(attempt).wb()) ==> final(attempt).tally().bounded(old(attempt).wb()),
            final(attempt).tally().attempts <= old(attempt).tally().attempts + self.subject@.len() + 1,
            final(attempt).inv(self.subject@),
            final(attempt).fixed() == old(attempt).fixed(),
            self.anchored && !self.allow_invalid ==> forall|p: int|
                #[trigger] final(attempt).tried().contains(p) ==> old(attempt).tried().contains(p) || p == first.start,
            r matches Ok(SearchResult { result: Some(Found::Match(_)), .. }) ==> final(attempt).slots_ok(
                self.subject@.len() as int,
            ),
            final(attempt).program() == old(attempt).program(),
            r matches Ok(SearchResult { result: Some(Found::Match(hit)), .. }) ==> final(attempt).witnessed(
                self.subject@,
                self.partial,
                hit.at as int,
                hit.end as int,
            ),
            r matches Ok(SearchResult { result: Some(Found::Partial(h)), .. }) ==> h.at <= self.subject@.len(),
            // SR1: outside `PCRE2_MATCH_INVALID_UTF` the search is its first
            // fragment's, which answers as `search_c`.
            r is Ok && !self.allow_invalid && self.refines(
                first,
                old(attempt).covered(),
                old(attempt).spec_may_range(),
                old(attempt).program(),
            ) ==> self.as_search_c(first, old(attempt).program(), final(attempt).slots(), Ok(r->Ok_0.result)),
            // SO1 stage 3, likewise.
            r is Ok && !self.allow_invalid && self.refines_opt(
                first,
                old(attempt).covered(),
                old(attempt).spec_may_range(),
                old(attempt).program(),
            ) ==> self.as_first_c(first, old(attempt).program(), final(attempt).slots(), Ok(r->Ok_0.result)),
            // SO1 stage 3 with facts checked over the program (route B'):
            // its premise is discharged.
            r is Ok && !self.allow_invalid && self.refines_checked(
                first,
                old(attempt).covered(),
                old(attempt).spec_may_range(),
                old(attempt).program(),
            ) ==> self.as_first_c(first, old(attempt).program(), final(attempt).slots(), Ok(r->Ok_0.result)),
    {
        proof {
            if self.refines_checked(first, attempt.covered(), attempt.spec_may_range(), attempt.program()) {
                lemma_refines_checked(self, first, attempt.covered(), attempt.spec_may_range(), attempt.program());
            }
        }
        let mut found = SearchResult { result: None, nomatch_mark: None, exhausted: false };
        let mut fragment = first;
        // Where the required code unit was last found; upstream keeps it
        // across fragments.
        let mut req_found = None;
        // WB3: a fragment after the first, which starts after every start
        // attempted before it.
        let ghost mut later = false;
        let ghost spent0 = spent@;
        loop
            invariant
                fragment.end <= self.subject@.len(),
                *cut is None,
                // WB4: six units per position before the fragment, besides
                // how far the required unit's scan moved on.
                spent0 == old(spent)@,
                !later ==> spent@ == spent0 && req_found is None,
                later ==> spent@ <= spent0 + 6 * fragment.start + req_mark(req_found),
                req_found matches Some(f) ==> f < self.subject@.len(),
                attempt.wb() == old(attempt).wb(),
                old(attempt).tally().bounded(old(attempt).wb()) ==> attempt.tally().bounded(old(attempt).wb()),
                !later ==> fragment == first && attempt.tally().attempts == old(attempt).tally().attempts,
                later ==> fragment.start < fragment.end && attempt.tally().attempts <= old(attempt).tally().attempts
                    + fragment.start,
                attempt.inv(self.subject@),
                attempt.fixed() == old(attempt).fixed(),
                !self.allow_invalid ==> fragment == first && attempt.tried() == old(attempt).tried(),
                !self.allow_invalid ==> *attempt == *old(attempt),
                attempt.program() == old(attempt).program(),
                self.anchored ==> self.prefilter is None,
                self.refines_checked(
                    first,
                    old(attempt).covered(),
                    old(attempt).spec_may_range(),
                    old(attempt).program(),
                ) ==> self.refines_opt(first, old(attempt).covered(), old(attempt).spec_may_range(), old(attempt).program()),
            decreases self.subject@.len() - fragment.end,
        {
            found.exhausted = false;
            let ghost spent1 = spent@;
            let ghost req1 = req_found;
            let mut ended = None;
            let res = self.bumpalong(
                fragment,
                attempt,
                &mut found.nomatch_mark,
                &mut req_found,
                &mut found.exhausted,
                &mut ended,
                Tracked(spent),
            );
            // #1751: a callout's PCRE2_ERROR_PARTIAL ended the fragment's
            // search with what it had found. Under `MATCH_INVALID_UTF` that
            // is the fragment's answer, as upstream's `ENDLOOP` takes it, so
            // a fragment before the end goes on to the next; otherwise it is
            // the call's, which `cut` carries.
            let res = match ended {
                Some(f) => {
                    if self.allow_invalid {
                        Ok(f)
                    } else {
                        *cut = Some(SearchResult { result: f, nomatch_mark: found.nomatch_mark, exhausted: false });
                        res
                    }
                },
                None => res,
            };
            proof {
                lemma_fragment_scans(
                    spent@,
                    spent0,
                    spent1,
                    later,
                    fragment.start as int,
                    fragment.end as int,
                    self.subject@.len() as int,
                    req1,
                    req_found,
                );
            }
            found.result = res?;
            if matches!(found.result, Some(Found::Match(_))) || !self.allow_invalid
                || fragment.end >= self.subject.len() {
                return Ok(found);
            }
            // A no-match (COMMIT included) or a partial match in a fragment
            // that ends before the subject goes on to the next fragment, as
            // upstream does; a partial match is reported only at the end
            // of the subject.
            found.result = None;
            match next_fragment(self.subject, fragment.end) {
                Some(f) => {
                    fragment = f;
                    proof {
                        later = true;
                    }
                },
                None => return Ok(found),
            }
        }
    }

    /// [`Search::run_with`] for the tests, which count no scan work, with
    /// the answer a callout's PCRE2_ERROR_PARTIAL leaves taken as
    /// [`run_inner`] takes it.
    #[cfg(test)]
    fn run_uncounted<A: Attempt<U>>(&self, first: Fragment, attempt: &mut A) -> Result<SearchResult, i32>
        requires
            first.end <= self.subject@.len(),
            old(attempt).inv(self.subject@),
            self.anchored ==> self.prefilter is None,
    {
        let tracked mut spent = Ghost(0int);
        let mut cut = None;
        let r = self.run_with(first, attempt, &mut cut, Tracked(&mut spent));
        match cut {
            Some(f) => Ok(f),
            None => r,
        }
    }

    /// The start-position loop within one fragment. Every attempt starts
    /// inside the fragment, at or after its start, and each one after the
    /// last: the loop ends, after at most one attempt per start (WB3).
    #[inline(always)]
    #[verifier::spinoff_prover]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    // Eight parameters: `ended` carries a callout's PCRE2_ERROR_PARTIAL
    // answer out beside the error, which an `Ok` would make SR1 state (#1751).
    #[allow(clippy::too_many_arguments)]
    fn bumpalong<A: Attempt<U>>(
        &self,
        fragment: Fragment,
        attempt: &mut A,
        nomatch_mark: &mut Option<u32>,
        req_found: &mut Option<usize>,
        exhausted: &mut bool,
        ended: &mut Option<Option<Found>>,
        Tracked(spent): Tracked<&mut Ghost<int>>,
    ) -> (r: Result<Option<Found>, i32>)
        requires
            old(attempt).inv(self.subject@),
            self.anchored ==> self.prefilter is None,
            *old(ended) is None,
        ensures
            // #1751: a callout's PCRE2_ERROR_PARTIAL ended the search, which
            // answers what it had found: the partial match it recorded, or
            // none.
            *final(ended) is Some ==> r == Err::<Option<Found>, i32>(codes::ERROR_PARTIAL),
            *final(ended) matches Some(f) ==> !(f matches Some(Found::Match(_))),
            *final(ended) matches Some(Some(Found::Partial(h))) ==> fragment.start <= h.at <= fragment.end
                && fragment.end <= self.subject@.len(),
            // WB4: the start scans cover at most five units per position
            // of the fragment, and four, besides what the required code
            // unit's scan moves on.
            fragment.start <= fragment.end ==> scans_done(
                final(spent)@,
                old(spent)@,
                fragment.start as int,
                fragment.end as int,
                *final(req_found),
                *old(req_found),
            ),
            fragment.start > fragment.end ==> final(spent)@ == old(spent)@ && *final(req_found) == *old(req_found),
            final(attempt).wb() == old(attempt).wb(),
            old(attempt).tally().bounded(old(attempt).wb()) ==> final(attempt).tally().bounded(old(attempt).wb()),
            fragment.start <= fragment.end ==> final(attempt).tally().attempts <= old(attempt).tally().attempts
                + fragment.end - fragment.start + 1,
            fragment.start > fragment.end ==> final(attempt).tally().attempts == old(attempt).tally().attempts,
            final(attempt).inv(self.subject@),
            final(attempt).fixed() == old(attempt).fixed(),
            self.anchored ==> forall|p: int|
                #[trigger] final(attempt).tried().contains(p) ==> old(attempt).tried().contains(p) || p == fragment.start,
            r matches Ok(Some(Found::Match(hit))) ==> fragment.start <= hit.at <= fragment.end,
            r matches Ok(Some(Found::Partial(hit))) ==> fragment.start <= hit.at <= fragment.end,
            r matches Ok(Some(Found::Match(_))) ==> final(attempt).slots_ok(self.subject@.len() as int),
            final(attempt).program() == old(attempt).program(),
            r matches Ok(Some(Found::Match(hit))) ==> final(attempt).witnessed(
                self.subject@,
                self.partial,
                hit.at as int,
                hit.end as int,
            ),
            r matches Ok(Some(Found::Partial(_))) ==> fragment.end <= self.subject@.len(),
            final(attempt).covered() == old(attempt).covered(),
            // SR1: the plain search answers as `search_c`, the search spec.
            r is Ok && self.refines(
                fragment,
                old(attempt).covered(),
                old(attempt).spec_may_range(),
                old(attempt).program(),
            ) ==> self.as_search_c(fragment, old(attempt).program(), final(attempt).slots(), r),
            // SO1 stage 3: with the start-of-match optimizations, and their
            // facts as a premise, the search answers its first match.
            r is Ok && self.refines_opt(
                fragment,
                old(attempt).covered(),
                old(attempt).spec_may_range(),
                old(attempt).program(),
            ) ==> self.as_first_c(fragment, old(attempt).program(), final(attempt).slots(), r),
    {
        proof {
            // WB4: no scan yet.
            lemma_scans_none(spent@, fragment.start as int, fragment.end as int, *req_found);
        }
        let ghost plain = self.refines(
            fragment,
            old(attempt).covered(),
            old(attempt).spec_may_range(),
            old(attempt).program(),
        );
        let ghost optr = self.refines_opt(
            fragment,
            old(attempt).covered(),
            old(attempt).spec_may_range(),
            old(attempt).program(),
        );
        let ghost prog = old(attempt).program();
        let ghost v = self.search_view(fragment);
        proof {
            reveal(Search::refines);
            reveal(Search::refines_opt);
            assert(plain ==> self.plain_scan() && self.plain_search(fragment.end as int) && old(attempt).covered()
                && !old(attempt).spec_may_range() && self.utf == prog.utf);
            assert(optr ==> self.stage3_scan() && !self.crlf_advance && self.prefilter is None && self.boundary is None
                && self.bumpalong_limit >= fragment.end && old(attempt).covered() && !old(attempt).spec_may_range()
                && self.utf == prog.utf && self.facts_hold(fragment, prog) && (self.start_opt.first is Some
                && !self.anchored ==> !prog.utf));
        }
        units_len(self.subject);
        let end = fragment.end;
        let subject = match self.subject.get(..end) {
            Some(s) => s,
            None => return Err(INTERNAL),
        };
        let flags = ExecFlags {
            notbol: self.flags.notbol || fragment.notbol,
            noteol: self.flags.noteol || fragment.noteol,
            ..self.flags
        };
        let bounds = Bounds {
            end: Some(end),
            floor: fragment.floor,
            partial: self.partial,
            empty_partial: self.empty_partial,
        };
        let mut at = fragment.start;
        if at > end || fragment.floor > at {
            return Err(INTERNAL);
        }
        // The first attempt that reached the end (upstream's
        // `match_partial`).
        let mut partial: Option<Hit> = None;
        // Where each case of a caseless first code unit was last found
        // (`end`: not found); upstream's `memchr_found_first_cu`, per
        // fragment.
        let mut first_found = (None, None);
        let mut memory = prefilter::Memory::empty();
        // Where upstream's scans already pick start positions (a first
        // code unit, a start bitmap or the start of a line), the prefilter
        // starts after the first failed attempt, so that attempt, and a
        // limit it reaches, are as without it.
        let opt = &self.start_opt;
        let mut prefilter = if opt.first.is_none() && opt.bitmap.is_none() && !opt.startline {
            self.prefilter
        } else {
            None
        };
        // A leading `\b` decides failures here once an attempt has failed
        // ([`Boundary`]): before the optimizations where they would stop
        // at every unit of a word (a start bitmap of more than three units,
        // or none), so they run once per word; otherwise at the positions
        // their scans and the prefilter find.
        let mut boundary: Option<Boundary<'_>> = None;
        let early = opt.first.is_none() && !opt.startline && matches!(opt.bitmap_units, BitmapUnits::Ranges(_) | BitmapUnits::Many)
            && self.prefilter.is_none();
        // Whether the loop goes from each failed start to the next unit, to
        // the end of the subject: what the backtracking JIT's search
        // (`Attempt::range`) does. Under an offset limit the loop stops
        // short of the end, while the search's first-unit skip reads on to
        // the end before it compares a start with its last one, so such a
        // call runs its few starts one attempt at a time. Under
        // `PCRE2_MATCH_INVALID_UTF` only a fragment that runs to the end
        // takes it: the lazy first fragment, while its end is unknown, or
        // the last (#835).
        let mut search_whole = attempt.may_range() && !self.anchored && !self.firstline && !self.crlf_advance && matches!(
            self.partial,
            PartialMode::Off,
        ) && end == self.subject.len() && self.bumpalong_limit >= end;
        // The start the VM takes where the search stopped short (none yet).
        let mut vm_at = usize::MAX;
        // FIRSTLINE: the first line's end, once a scan has walked it.
        let mut line: Option<usize> = None;
        // WB4: the start the walk that found it began from.
        let ghost mut line_from = fragment.start as int;
        let ghost spent0 = spent@;
        let ghost req_old = *req_found;
        // WB4: the start up to which the loop's bound is kept.
        let ghost mut kept_at = at as int;
        proof {
            lemma_scans_begin(subject@, self.newline, self.utf, at as int, req_old, spent0);
            lemma_specs_from_start(self, fragment, prog, plain, optr);
            assert(plain || optr ==> subject@ == v.s);
        }
        loop
            invariant
                end == fragment.end,
                fragment.start <= at <= end,
                // WB4: four units per position passed, besides how far the
                // first line's end and the required unit's scan moved on.
                scans_kept(
                    subject@,
                    self.newline,
                    self.utf,
                    fragment.start as int,
                    kept_at,
                    line,
                    line_from,
                    *req_found,
                    req_old,
                    spent@,
                    spent0,
                ),
                kept_at <= at,
                *ended is None,
                subject@.len() == end,
                partial matches Some(h) ==> fragment.start <= h.at <= end,
                prefilter::memory_within(memory, end as int),
                end <= isize::MAX,
                end <= self.subject@.len(),
                // WB3: one attempt at most per start passed.
                attempt.wb() == old(attempt).wb(),
                old(attempt).tally().bounded(old(attempt).wb()) ==> attempt.tally().bounded(old(attempt).wb()),
                attempt.tally().attempts <= old(attempt).tally().attempts + (at - fragment.start),
                attempt.inv(self.subject@),
                attempt.fixed() == old(attempt).fixed(),
                self.anchored ==> at == fragment.start && attempt.tried() == old(attempt).tried() && prefilter is None
                    && boundary is None,
                search_whole ==> !self.anchored && end == self.subject@.len(),
                bounds.partial == self.partial,
                attempt.program() == old(attempt).program(),
                attempt.covered() == old(attempt).covered(),
                // SR1 and SO1 stage 3; what the search and its specs need
                // that does not change is known from before the loop
                // (`loop_isolation(false)`).
                plain || optr ==> !search_whole && prefilter is None && boundary is None,
                plain || optr ==> specs_from(self, fragment, prog, plain, optr, at as int),
            decreases end - at,
        {
            // Nested: Verus does not support `let` chains.
            #[allow(clippy::collapsible_if)]
            if early {
                if let Some(b) = boundary {
                    at = self.past_boundary_failures(b, subject, at, fragment.floor);
                }
            }
            let ghost before = at;
            let (scanned, req_now, line_now) = self.optimize(
                subject,
                at,
                &mut first_found,
                *req_found,
                line,
                Ghost(fragment.start as int),
                Ghost(kept_at),
                Ghost(line_from),
                Ghost(req_old),
                Ghost(spent0),
                Tracked(spent),
            );
            *req_found = req_now;
            line = line_now;
            at = match scanned {
                Start::At(at) => at,
                Start::Stop => {
                    proof {
                        if plain || optr {
                            // SO1 stage 3: no start the stop rules out matches.
                            lemma_after_optimize(
                                self,
                                fragment,
                                prog,
                                attempt.slots(),
                                plain,
                                optr,
                                before as int,
                                Start::Stop,
                            );
                        }
                    }
                    // Unanchored, each way the scans stop rules out the
                    // rest of the subject.
                    *exhausted = !self.anchored;
                    return Ok(found_partial(partial));
                },
            };
            proof {
                // WB4: what the loop keeps holds past the start picked.
                line_from = walked_from(subject@, self.newline, self.utf, line, line_from, before as int);
                kept_at = at + 1;
                if plain || optr {
                    // SO1 stage 3: the first code unit's scan skipped only
                    // starts it rules out, outside UTF mode.
                    lemma_after_optimize(
                        self,
                        fragment,
                        prog,
                        attempt.slots(),
                        plain,
                        optr,
                        before as int,
                        Start::At(at),
                    );
                }
            }
            if at > self.bumpalong_limit {
                *exhausted = true;
                return Ok(found_partial(partial));
            }
            if let Some(pf) = prefilter {
                match self.prefilter_skip(pf, subject, at, &mut memory) {
                    Some(to) => {
                        if to > at {
                            at = to;
                            continue;
                        }
                    },
                    None => {
                        // No match starts from here to the end. Where a first
                        // code unit, a bitmap or the start-of-line rule picks
                        // the positions, a later fragment's first attempt runs
                        // before the prefilter; it would fail, and is not made
                        // (ABI-004).
                        *exhausted = true;
                        return Ok(found_partial(partial));
                    },
                }
            }
            #[allow(clippy::collapsible_if)]
            if !early {
                if let Some(b) = boundary {
                    let to = self.past_boundary_failures(b, subject, at, fragment.floor);
                    if to > at {
                        at = to;
                        continue;
                    }
                }
            }
            // The backtracking JIT's search (BT-F), once, from the first
            // start the scans pick: every start from there to the last the
            // loop would try. The scans' skips are starts the gate rules
            // out (`Gate::sound_for`), where no attempt matches; the
            // loop's other moves (the CRLF advance, FIRSTLINE, fragments,
            // partial matching) leave it to the VM.
            // A search that stopped short (#835: its code bailed at a unit at
            // or above 0x80) leaves the VM the start it names (`vm_at`), and
            // the search goes native again from the next start the loop takes.
            if search_whole && at != vm_at {
                match self.search_range(attempt, at, end, flags, &bounds) {
                    Ranged::Done(found) => return Ok(found),
                    Ranged::Resume(to) => {
                        vm_at = to;
                        if to > at {
                            at = to;
                            continue;
                        }
                    },
                    Ranged::Vm => search_whole = false,
                }
            }
            let input = Input { subject: self.subject, start_offset: self.start_offset, at, flags };
            let tried = attempt.attempt(&input, &bounds);
            proof {
                if plain || optr {
                    // SR1: the attempt's answer is the state model's at `at`.
                    lemma_search_view(self, fragment, input, bounds);
                    lemma_after_attempt(
                        self,
                        fragment,
                        prog,
                        attempt.slots(),
                        plain,
                        optr,
                        input,
                        bounds,
                        tried.outcome,
                        vm::spec::next_start(v.s, prog.utf, at as int),
                    );
                }
            }
            let outcome = tried.outcome;
            let mark = tried.mark;
            if tried.inspected.hit_end && partial.is_none() {
                partial = Some(Hit { at, end, inspected: tried.inspected });
            }
            let next = match outcome {
                Outcome::Match { end, .. } => {
                    return Ok(Some(Found::Match(Hit { at, end, inspected: tried.inspected })));
                },
                Outcome::Skip { to } if to > at => to,
                Outcome::NoMatch | Outcome::Prune | Outcome::Skip { .. } => {
                    prefilter = self.prefilter;
                    boundary = self.boundary;
                    self.next_char(subject, at)
                },
                Outcome::Commit | Outcome::Partial { .. } => {
                    if mark.is_some() {
                        *nomatch_mark = mark;
                    }
                    if matches!(outcome, Outcome::Partial { .. }) && partial.is_none() {
                        // A partial outcome always comes with `hit_end`.
                        return Err(INTERNAL);
                    }
                    return Ok(found_partial(partial));
                },
                Outcome::Error(code) => {
                    // #1751: a callout's PCRE2_ERROR_PARTIAL (the one way
                    // an attempt errs with it) stops the search, which
                    // then answers as at its end, as upstream's interpreter
                    // does (`ENDLOOP`): the partial match recorded so far,
                    // or none. The code still comes back as an error, with
                    // that answer in `ended`, for the caller to give.
                    if code == codes::ERROR_PARTIAL {
                        if mark.is_some() {
                            *nomatch_mark = mark;
                        }
                        *ended = Some(found_partial(partial));
                    }
                    return Err(code);
                },
            };
            if mark.is_some() {
                *nomatch_mark = mark;
            }
            // FIRSTLINE: a match must start at or before the first newline.
            if self.firstline && self.newline_at(subject, at) {
                return Ok(found_partial(partial));
            }
            let ghost prev = at;
            at = next;
            if self.anchored || at > end {
                proof {
                    if plain || optr {
                        assert(at == vm::spec::next_start(v.s, prog.utf, prev as int));
                    }
                }
                return Ok(found_partial(partial));
            }
            at = self.crlf_skip(subject, at);
            proof {
                assert(prev < at);
                if plain || optr {
                    // SR1: past a failed attempt, the spec goes on from the
                    // next character, where the loop does.
                    assert(at == vm::spec::next_start(v.s, prog.utf, prev as int));
                }
            }
        }
    }

    /// The backtracking JIT's search from `at` (BT-F, [`Attempt::range`]) to
    /// the last start the loop would try: [`Ranged::Done`] with the loop's
    /// answer, a match or none, when the attempts took it;
    /// [`Ranged::Resume`] with the start the VM goes on from when the search
    /// stopped short (#835). Out of line, so the loop stays as small as
    /// without it.
    #[inline(never)]
    fn search_range<A: Attempt<U>>(
        &self,
        attempt: &mut A,
        at: usize,
        end: usize,
        flags: ExecFlags,
        bounds: &Bounds,
    ) -> (r: Ranged)
        requires
            old(attempt).inv(self.subject@),
            at <= end <= self.subject@.len(),
            at <= self.bumpalong_limit,
        ensures
            final(attempt).wb() == old(attempt).wb(),
            final(attempt).tally() == old(attempt).tally(),
            final(attempt).inv(self.subject@),
            final(attempt).fixed() == old(attempt).fixed(),
            final(attempt).program() == old(attempt).program(),
            r is Vm ==> final(attempt).tried() == old(attempt).tried(),
            final(attempt).covered() == old(attempt).covered(),
            r matches Ranged::Done(Some(Found::Match(hit))) ==> at <= hit.at <= end && final(attempt).slots_ok(
                self.subject@.len() as int,
            ) && final(attempt).witnessed(self.subject@, bounds.partial, hit.at as int, hit.end as int),
            r matches Ranged::Done(f) ==> !(f matches Some(Found::Partial(_))),
            r matches Ranged::Resume(to) ==> at <= to <= self.subject@.len(),
    {
        let hi = if self.bumpalong_limit < end {
            self.bumpalong_limit
        } else {
            end
        };
        let input = Input { subject: self.subject, start_offset: self.start_offset, at, flags };
        match attempt.range(&input, bounds, hi) {
            Some((q, tried)) => match tried.outcome {
                Outcome::Match { end: e, .. } => Ranged::Done(Some(Found::Match(Hit { at: q, end: e, inspected: tried.inspected }))),
                Outcome::Skip { to } => Ranged::Resume(to),
                _ => Ranged::Done(None),
            },
            None => Ranged::Vm,
        }
    }

    /// The first position from `at` on where the boundary `b` does not
    /// fail ([`Boundary::fails_at`]), or where the loop would not go on to
    /// the next unit after a failed attempt (a CR the CRLF advance steps
    /// past, or continuation units after it). Each position before it
    /// fails at once if the optimizations pick it, and both they and a
    /// failed attempt there go on to the next unit, so the optimizations
    /// running from the position returned find what they would have found
    /// running from each of those (the search is neither anchored nor
    /// `FIRSTLINE`, and the unit at a position keeps the next one within
    /// the fragment).
    #[inline]
    fn past_boundary_failures(&self, b: Boundary<'_>, subject: &[U], at: usize, floor: usize) -> (r: usize)
        requires
            at <= subject@.len(),
        ensures
            at <= r <= subject@.len(),
    {
        let mut at = at;
        let ghost from = at;
        while b.fails_at(subject, at, floor)
            invariant
                from <= at <= subject@.len(),
            decreases subject@.len() - at,
        {
            let next = self.crlf_skip(subject, self.next_char(subject, at));
            if next != at + 1 {
                break;
            }
            at = next;
        }
        at
    }

    /// Where the loop goes on from `at` after asking the prefilter: `at`
    /// to attempt there, a later position to run upstream's optimizations
    /// from, or `None` when no match starts at `at` or later. Out of line,
    /// so the loop stays as small as without a prefilter.
    #[inline(never)]
    fn prefilter_skip(
        &self,
        pf: &Prefilter,
        subject: &[U],
        at: usize,
        memory: &mut prefilter::Memory,
    ) -> (r: Option<usize>)
        requires
            at <= subject@.len(),
            prefilter::memory_within(*old(memory), subject@.len() as int),
        ensures
            r matches Some(to) ==> to <= subject@.len(),
            prefilter::memory_within(*final(memory), subject@.len() as int),
    {
        // Only the 8-bit library has a prefilter (`run_inner`).
        let Some(bytes) = as_bytes(subject) else {
            return Some(at);
        };
        let candidate = pf.candidate(bytes, at, self.unchecked_utf, memory)?;
        if candidate == at {
            return Some(at);
        }
        let to = self.restart(subject, candidate);
        Some(
            if to > at {
                to
            } else {
                // `at` is the CR of the CRLF whose LF the candidate is: fail
                // here without an attempt.
                self.crlf_skip(subject, self.next_char(subject, at))
            },
        )
    }

    /// The CRLF advance: after a CR, a start position one character on
    /// skips the LF (`at` is at most the end of `subject`).
    #[inline]
    fn crlf_skip(&self, subject: &[U], at: usize) -> (r: usize)
        ensures
            at <= r,
            !self.crlf_advance ==> r == at,
            r == at || (r == at + 1 && at > 0),
            at <= subject@.len() ==> r <= subject@.len(),
    {
        if self.crlf_advance && at > self.start_offset && at < subject.len() && unit(subject, at - 1)
            == Some(CR) && unit(subject, at) == Some(LF) {
            at + 1
        } else {
            at
        }
    }

    /// Where the loop goes on when the prefilter found that no match
    /// starts before `candidate` (after the current position): the first
    /// position at or after it that is not a continuation unit, or the CR
    /// before it when it is the LF of a CRLF (the loop fails at the CR
    /// without an attempt and the CRLF advance skips the LF, as it would
    /// after an attempt at the CR). Positions the loop would not reach
    /// from an earlier one are never reached from this one either.
    fn restart(&self, subject: &[U], candidate: usize) -> (r: usize)
        requires
            candidate <= subject@.len(),
        ensures
            r <= subject@.len(),
    {
        let mut at = candidate;
        units_len(subject);
        if self.utf {
            while is_cont(subject, at)
                invariant
                    candidate <= at <= subject@.len(),
                    subject@.len() <= isize::MAX,
                decreases subject@.len() - at,
            {
                at += 1;
            }
        }
        if at > candidate || self.crlf_skip(subject, at) == at {
            at
        } else {
            at - 1
        }
    }

    /// [`StartScan::optimize_line`] for this search, from the bumpalong
    /// loop ([`Search::bumpalong`]) over a fragment from `start`. WB4: what
    /// the loop keeps up to `kept` ([`scans_kept`]) it keeps past where
    /// the scans leave the search, and the fragment's bound holds
    /// ([`scans_done`]). It takes where the required code unit was found
    /// and the first line's end, and returns them with the start: a
    /// search loop's proof that reads them back from mutable references
    /// costs more than its limit.
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    fn optimize(
        &self,
        subject: &[U],
        at: usize,
        first_found: &mut (Option<usize>, Option<usize>),
        req_found: Option<usize>,
        line: Option<usize>,
        Ghost(start): Ghost<int>,
        Ghost(kept): Ghost<int>,
        Ghost(from): Ghost<int>,
        Ghost(req0): Ghost<Option<usize>>,
        Ghost(spent0): Ghost<int>,
        Tracked(spent): Tracked<&mut Ghost<int>>,
    ) -> (r: (Start, Option<usize>, Option<usize>))
        requires
            at <= subject@.len(),
            kept <= at,
            scans_kept(subject@, self.newline, self.utf, start, kept, line, from, req_found, req0, old(spent)@, spent0),
        ensures
            r.0 matches Start::At(a) ==> at <= a <= subject@.len(),
            r.0 matches Start::At(a) ==> (self.anchored ==> a == at),
            self.plain_scan() ==> r.0 == Start::At(at),
            // SO1 stage 3, as `StartScan::optimize` states it.
            self.stage3_scan() ==> scan_sound(self.start_opt, subject@, self.anchored, at as int, r.0),
            // WB4.
            r.0 matches Start::At(a) ==> scans_kept(
                subject@,
                self.newline,
                self.utf,
                start,
                a + 1,
                r.2,
                walked_from(subject@, self.newline, self.utf, r.2, from, at as int),
                r.1,
                req0,
                final(spent)@,
                spent0,
            ),
            scans_done(final(spent)@, spent0, start, subject@.len() as int, r.1, req0),
    {
        let mut req_found = req_found;
        let mut line = line;
        let ghost line0 = line;
        let ghost req1 = req_found;
        let ghost spent1 = spent@;
        proof {
            lemma_scans_before(
                subject@,
                self.newline,
                self.utf,
                start,
                kept,
                at as int,
                line0,
                from,
                req1,
                req0,
                spent1,
                spent0,
            );
        }
        let r = self.scan().optimize_line(
            subject,
            self.subject,
            at,
            first_found,
            &mut req_found,
            &mut line,
            Ghost(start),
            Tracked(spent),
        );
        proof {
            reveal(scan_step);
            lemma_scans_after(
                subject@,
                self.newline,
                self.utf,
                start,
                kept,
                at as int,
                r,
                line0,
                line,
                from,
                req1,
                req_found,
                req0,
                spent1,
                spent@,
                spent0,
            );
        }
        (r, req_found, line)
    }

    /// [`StartScan::stage3`] for this search's scan.
    spec fn stage3_scan(&self) -> bool {
        &&& self.partial == PartialMode::Off
        &&& !self.firstline
        &&& !self.start_opt.startline
        &&& (self.start_opt.bitmap is Some ==> self.anchored)
    }

    /// SO1 stage 3 covers a search over `fragment` as SR1 layer 1 does
    /// ([`Search::refines`]), but with the start-of-match optimizations
    /// [`StartScan::stage3`] covers: a first code unit, a start bitmap when
    /// anchored, a minimum length and a required code unit. The facts are
    /// a premise ([`Search::facts_hold`]); outside UTF mode, or anchored,
    /// the first code unit's scan may skip starts. Opaque, as
    /// [`Search::refines`] is.
    #[verifier::opaque]
    spec fn refines_opt(&self, fragment: Fragment, covered: bool, may_range: bool, prog: Program<U>) -> bool {
        &&& self.opt_scope(fragment, covered, may_range, prog)
        &&& self.facts_hold(fragment, prog)
    }

    /// The searches [`Search::refines_opt`] speaks of, its premise aside.
    spec fn opt_scope(&self, fragment: Fragment, covered: bool, may_range: bool, prog: Program<U>) -> bool {
        &&& self.stage3_scan()
        &&& !self.crlf_advance
        &&& self.prefilter is None
        &&& self.boundary is None
        &&& self.bumpalong_limit >= fragment.end
        &&& covered
        &&& !may_range
        &&& self.utf == prog.utf
        &&& (self.start_opt.first is Some && !self.anchored ==> !prog.utf)
    }

    /// [`Search::refines_opt`] with its premise discharged (SO1 route B'):
    /// a specified program, over which the search's facts are checked
    /// ([`StartOpt::checked_for`], [`StartOpt::from_program`]'s). Opaque,
    /// as [`Search::refines_opt`] is.
    #[verifier::opaque]
    spec fn refines_checked(&self, fragment: Fragment, covered: bool, may_range: bool, prog: Program<U>) -> bool {
        &&& self.opt_scope(fragment, covered, may_range, prog)
        &&& vm::spec::specified_c(prog)
        &&& self.start_opt.checked_for(prog)
    }

    /// The premise of SO1 stage 3 (verus/theorems/SO1.md): no start of the
    /// fragment where the state model's attempt matches is one the search's
    /// facts rule out ([`StartOpt::ruled`]). Opaque: only the stop and skip
    /// lemmas read it.
    #[verifier::opaque]
    spec fn facts_hold(&self, fragment: Fragment, prog: Program<U>) -> bool {
        forall|q: int|
            0 <= q <= fragment.end && #[trigger] vm::exec::matches_c(prog, self.search_view(fragment), q)
                ==> !self.start_opt.ruled(self.search_view(fragment).s, q)
    }

    /// What SO1 stage 3 states of a search over `fragment` by attempts of
    /// `prog` that answered `r` and left the capture slots `slots`: a match
    /// is the first match `first_c` names, at the same start, with its end
    /// and slots (pair 0 written over them); no match, or a partial match,
    /// is where `first_c` names none.
    #[verifier::opaque]
    spec fn as_first_c(
        &self,
        fragment: Fragment,
        prog: Program<U>,
        slots: Seq<Option<usize>>,
        r: Result<Option<Found>, i32>,
    ) -> bool {
        let f = vm::exec::first_c(
            prog,
            self.search_view(fragment),
            self.anchored,
            fragment.start as int,
            fragment.end as int,
        );
        &&& r matches Ok(Some(Found::Match(hit))) ==> f matches Some((q, (s, e, sl))) && q == hit.at && e == hit.end
            && vm::exec::slots_c(slots) == sl.update(0, Some(s)).update(1, Some(e))
        &&& r matches Ok(None) ==> f is None
        &&& r matches Ok(Some(Found::Partial(_))) ==> f is None
    }

    /// No start-of-match optimization moves or stops this search
    /// ([`StartScan::plain`]).
    spec fn plain_scan(&self) -> bool {
        &&& !self.firstline
        &&& self.start_opt.first is None
        &&& self.start_opt.bitmap is None
        &&& !self.start_opt.startline
        &&& self.start_opt.min_length == 0
        &&& self.start_opt.req is None
    }

    /// The search over a fragment that ends at `end` is the one
    /// `vm::exec::search_c` states (SR1, layer 1): anchored or not, without
    /// FIRSTLINE, the CRLF advance, partial matching, the prefilter, the
    /// boundary skip or any start-of-match optimization, and with no
    /// offset limit before `end`.
    spec fn plain_search(&self, end: int) -> bool {
        &&& self.plain_scan()
        &&& !self.crlf_advance
        &&& self.prefilter is None
        &&& self.boundary is None
        &&& self.partial == PartialMode::Off
        &&& self.bumpalong_limit >= end
    }

    /// SR1 layer 1 covers a search over `fragment` by attempts that are
    /// `covered` (they answer as the state model), take no search in one go
    /// (`may_range`), and run `prog`, whose UTF mode is the search's.
    /// Opaque: the search loop carries what it needs of it as invariants.
    #[verifier::opaque]
    spec fn refines(&self, fragment: Fragment, covered: bool, may_range: bool, prog: Program<U>) -> bool {
        &&& self.plain_search(fragment.end as int)
        &&& covered
        &&& !may_range
        &&& self.utf == prog.utf
    }

    /// What SR1 layer 1 states of a search over `fragment` by attempts of
    /// `prog` that answered `r` and left the capture slots `slots`: a match
    /// is `search_c`'s first, at the same start, with its end and slots
    /// (pair 0 written over them); no match, or a partial match, is where
    /// `search_c` finds none.
    #[verifier::opaque]
    spec fn as_search_c(
        &self,
        fragment: Fragment,
        prog: Program<U>,
        slots: Seq<Option<usize>>,
        r: Result<Option<Found>, i32>,
    ) -> bool {
        let sp = vm::exec::search_c(
            prog,
            self.search_view(fragment),
            self.anchored,
            fragment.start as int,
            fragment.end as int,
        );
        &&& r matches Ok(Some(Found::Match(hit))) ==> sp matches Some(Some((q, (s, e, sl)))) && q == hit.at && e
            == hit.end && vm::exec::slots_c(slots) == sl.update(0, Some(s)).update(1, Some(e))
        &&& r matches Ok(None) ==> sp == Some(None::<(int, vm::spec::Found)>)
        &&& r matches Ok(Some(Found::Partial(_))) ==> sp == Some(None::<(int, vm::spec::Found)>)
    }

    /// The attempt view each attempt of [`Search::bumpalong`] over
    /// `fragment` runs over in the state model (`start_view` with no match
    /// start): the subject cut at the fragment's end.
    spec fn search_view(&self, fragment: Fragment) -> vm::spec::AttemptView<U> {
        let whole = self.subject@;
        let end = fragment.end as int;
        vm::spec::AttemptView {
            s: whole.subrange(0, end),
            whole,
            floor: fragment.floor as int,
            true_end: whole.len() as int,
            notbol: self.flags.notbol || fragment.notbol,
            noteol: self.flags.noteol || fragment.noteol || end < whole.len(),
            notempty: self.flags.notempty,
            notempty_atstart: self.flags.notempty_atstart,
            endanchored: self.flags.endanchored,
            start_offset: self.start_offset as int,
            start: 0,
            in_scs: false,
            end,
        }
    }

    /// What the start-of-match optimizations need of this search.
    fn scan(&self) -> (r: StartScan<U>)
        ensures
            r.utf == self.utf && r.newline == self.newline && r.anchored == self.anchored,
            r.firstline == self.firstline && r.opt == self.start_opt,
            r.partial == !(self.partial is Off),
    {
        StartScan {
            start_offset: self.start_offset,
            utf: self.utf,
            anchored: self.anchored,
            firstline: self.firstline,
            newline: self.newline,
            partial: !matches!(self.partial, PartialMode::Off),
            opt: self.start_opt,
        }
    }

    fn next_char(&self, subject: &[U], at: usize) -> (r: usize)
        ensures
            at < subject@.len() ==> at < r <= subject@.len(),
            r >= at,
            at < usize::MAX ==> r > at,
            at < usize::MAX ==> r == crate::vm::spec::next_start(subject@, self.utf, at as int),
    {
        self.scan().next_char(subject, at)
    }

    /// No other attempt follows one at `at` at the same position, even
    /// after a `(*SKIP:NAME)` that finds no mark (upstream's re-run): the
    /// search is anchored, or `PCRE2_FIRSTLINE` stops at a newline there
    /// (`vm::MatchState`, #244).
    fn no_rerun(&self, at: usize, bounds: &Bounds) -> bool {
        let end = bounds.end.unwrap_or(self.subject.len());
        self.anchored || (self.firstline && match self.subject.get(..end) {
            Some(s) => self.newline_at(s, at),
            None => false,
        })
    }

    fn newline_at(&self, subject: &[U], at: usize) -> bool {
        self.scan().newline_at(subject, at)
    }
}

/// The start-of-match optimizations of one search, shared by the VM's
/// bumpalong loop ([`Search`]) and the DFA's (`dfa::DfaPattern::dfa_match`),
/// as upstream's `pcre2_match` and `pcre2_dfa_match` share them.
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct StartScan<U = u8> {
    /// The caller's start offset: the start-of-line skip only moves an
    /// attempt after it.
    pub(crate) start_offset: usize,
    pub(crate) utf: bool,
    pub(crate) anchored: bool,
    /// `PCRE2_FIRSTLINE` (and not anchored).
    pub(crate) firstline: bool,
    pub(crate) newline: Newline,
    /// Partial matching: a missing first unit does not end the search, and
    /// the minimum length and required unit are not checked.
    pub(crate) partial: bool,
    pub(crate) opt: StartOpt<U>,
}

/// The value of unit `i`, if there is one.
// A match, not `Option::map` with a closure, which the proof would need a
// contract for.
#[allow(clippy::manual_map)]
fn unit<U: CodeUnit>(subject: &[U], i: usize) -> (r: Option<u32>)
    ensures
        i < subject@.len() ==> r == Some(subject@[i as int].spec_value()),
        i >= subject@.len() ==> r is None,
{
    match subject.get(i) {
        Some(u) => Some(u.value()),
        None => None,
    }
}

/// What SO1 stage 3 states of the start-of-match optimizations' answer
/// `r` from `at` in the window `s` (`StartScan::optimize`): each start they
/// skip, and each a stop rules out (only `at` when anchored, else every
/// one from `at` to the end), is one the facts rule out
/// ([`StartOpt::ruled`]); only the first code unit's scan skips. Opaque,
/// so its quantifiers stay out of the search loop's proof.
#[verifier::opaque]
pub(crate) open spec fn scan_sound<U: CodeUnit>(opt: StartOpt<U>, s: Seq<U>, anchored: bool, at: int, r: Start) -> bool {
    &&& r matches Start::At(a) ==> forall|q: int| at <= q < a ==> #[trigger] opt.ruled(s, q)
    &&& r matches Start::At(a) ==> (a > at ==> opt.first is Some)
    &&& r is Stop ==> opt.ruled(s, at)
    &&& !anchored ==> (r is Stop ==> forall|q: int| at <= q <= s.len() ==> #[trigger] opt.ruled(s, q))
}

/// What the search loop keeps of the search specs (SR1, SO1 stage 3):
/// from where it stands, `at`, they answer as from the fragment's start;
/// `search_c` for the plain search, `first_c` for one with the start-of-
/// match optimizations. Opaque, so the loop's proof carries one atom.
#[verifier::opaque]
spec fn specs_from<U: CodeUnit>(s: &Search<'_, U>, fragment: Fragment, prog: Program<U>, plain: bool, optr: bool, at: int) -> bool {
    let v = s.search_view(fragment);
    let e = fragment.end as int;
    &&& plain ==> vm::exec::search_c(prog, v, s.anchored, fragment.start as int, e) == vm::exec::search_c(
        prog,
        v,
        s.anchored,
        at,
        e,
    )
    &&& optr ==> vm::exec::first_c(prog, v, s.anchored, fragment.start as int, e) == vm::exec::first_c(
        prog,
        v,
        s.anchored,
        at,
        e,
    )
}

/// [`specs_from`] at the fragment's start.
proof fn lemma_specs_from_start<U: CodeUnit>(s: &Search<'_, U>, fragment: Fragment, prog: Program<U>, plain: bool, optr: bool)
    ensures
        specs_from(s, fragment, prog, plain, optr, fragment.start as int),
{
    reveal(specs_from);
}

/// [`specs_from`] carried past a failed attempt at `prev` to the next
/// start `nx`, where the specs go on, or past the skipped starts from
/// `prev` to `nx` (SO1 stage 3, [`lemma_skip_first_c`]).
proof fn lemma_specs_from_next<U: CodeUnit>(
    s: &Search<'_, U>,
    fragment: Fragment,
    prog: Program<U>,
    plain: bool,
    optr: bool,
    prev: int,
    nx: int,
)
    requires
        specs_from(s, fragment, prog, plain, optr, prev),
        plain ==> vm::exec::search_c(prog, s.search_view(fragment), s.anchored, prev, fragment.end as int)
            == vm::exec::search_c(prog, s.search_view(fragment), s.anchored, nx, fragment.end as int),
        optr ==> vm::exec::first_c(prog, s.search_view(fragment), s.anchored, prev, fragment.end as int)
            == vm::exec::first_c(prog, s.search_view(fragment), s.anchored, nx, fragment.end as int),
    ensures
        specs_from(s, fragment, prog, plain, optr, nx),
{
    reveal(specs_from);
}

/// SR1 and SO1 stage 3: a search over `fragment` that stands at `at`,
/// where the search specs answer as from the fragment's start, and finds
/// no match there and none after, answers no match, or a partial match, as
/// the specs do.
proof fn lemma_answers_none<U: CodeUnit>(
    s: &Search<'_, U>,
    fragment: Fragment,
    prog: Program<U>,
    slots: Seq<Option<usize>>,
    at: int,
    plain: bool,
    optr: bool,
)
    requires
        specs_from(s, fragment, prog, plain, optr, at),
        plain ==> vm::exec::search_c(prog, s.search_view(fragment), s.anchored, at, fragment.end as int) == Some(
            None::<(int, vm::spec::Found)>,
        ),
        optr ==> vm::exec::first_c(prog, s.search_view(fragment), s.anchored, at, fragment.end as int) is None,
    ensures
        answered_none(s, fragment, prog, slots, plain, optr),
{
    reveal(specs_from);
    reveal(Search::as_search_c);
    reveal(Search::as_first_c);
}

/// The view an attempt of the search over `fragment` runs over in the
/// state model is the search's ([`Search::search_view`]).
proof fn lemma_search_view<U: CodeUnit>(s: &Search<'_, U>, fragment: Fragment, input: Input<'_, U>, bounds: Bounds)
    requires
        fragment.end <= s.subject@.len(),
        input.subject@ == s.subject@,
        input.start_offset == s.start_offset,
        input.flags.notbol == (s.flags.notbol || fragment.notbol),
        input.flags.noteol == (s.flags.noteol || fragment.noteol),
        input.flags.notempty == s.flags.notempty,
        input.flags.notempty_atstart == s.flags.notempty_atstart,
        input.flags.endanchored == s.flags.endanchored,
        bounds.end == Some(fragment.end),
        bounds.floor == fragment.floor,
    ensures
        vm::exec::start_view(input, bounds, 0) == s.search_view(fragment),
{
}

/// The search specs' account of a search over `fragment` that answers
/// no match, or a partial match (SR1, SO1 stage 3).
spec fn answered_none<U: CodeUnit>(
    s: &Search<'_, U>,
    fragment: Fragment,
    prog: Program<U>,
    slots: Seq<Option<usize>>,
    plain: bool,
    optr: bool,
) -> bool {
    &&& plain ==> s.as_search_c(fragment, prog, slots, Ok(None))
    &&& plain ==> forall|h: Hit| #[trigger] s.as_search_c(fragment, prog, slots, Ok(Some(Found::Partial(h))))
    &&& optr ==> s.as_first_c(fragment, prog, slots, Ok(None))
    &&& optr ==> forall|h: Hit| #[trigger] s.as_first_c(fragment, prog, slots, Ok(Some(Found::Partial(h))))
}

/// The search loop's step through the start-of-match optimizations from
/// `before` (SR1, SO1 stage 3): a stop is a search with no match, and a
/// start `a` they move to keeps the specs' answer.
proof fn lemma_after_optimize<U: CodeUnit>(
    s: &Search<'_, U>,
    fragment: Fragment,
    prog: Program<U>,
    slots: Seq<Option<usize>>,
    plain: bool,
    optr: bool,
    before: int,
    r: Start,
)
    requires
        plain || optr,
        0 <= before <= fragment.end <= s.subject@.len(),
        specs_from(s, fragment, prog, plain, optr, before),
        plain ==> r == Start::At(before as usize),
        optr ==> s.facts_hold(fragment, prog) && (s.start_opt.first is Some && !s.anchored ==> !prog.utf)
            && scan_sound(s.start_opt, s.search_view(fragment).s, s.anchored, before, r),
        r matches Start::At(a) ==> before <= a <= fragment.end && (s.anchored ==> a == before),
    ensures
        r is Stop ==> answered_none(s, fragment, prog, slots, plain, optr),
        r matches Start::At(a) ==> specs_from(s, fragment, prog, plain, optr, a as int),
{
    match r {
        Start::Stop => {
            lemma_stop_first_c(s, fragment, prog, before);
            lemma_answers_none(s, fragment, prog, slots, before, plain, optr);
        },
        Start::At(a) => {
            if a > before {
                lemma_skip_first_c(s, fragment, prog, before, a);
                lemma_specs_from_next(s, fragment, prog, plain, optr, before, a as int);
            }
        },
    }
}

/// The search loop's step through one attempt at `input.at` (SR1, SO1
/// stage 3): a match is the specs' answer; after no match, an anchored
/// search, or one whose next start `nx` is past the fragment, answers none,
/// and any other goes on at `nx` with the specs' answer kept. Outside
/// partial matching the attempt answers nothing else but an error.
proof fn lemma_after_attempt<U: CodeUnit>(
    s: &Search<'_, U>,
    fragment: Fragment,
    prog: Program<U>,
    slots: Seq<Option<usize>>,
    plain: bool,
    optr: bool,
    input: Input<'_, U>,
    bounds: Bounds,
    outcome: Outcome,
    nx: int,
)
    requires
        plain || optr,
        vm::exec::ran_c(prog, input, bounds, outcome, slots),
        vm::exec::start_view(input, bounds, 0) == s.search_view(fragment),
        bounds.partial == PartialMode::Off,
        fragment.start <= input.at <= fragment.end,
        specs_from(s, fragment, prog, plain, optr, input.at as int),
        nx == vm::spec::next_start(s.search_view(fragment).s, prog.utf, input.at as int),
    ensures
        outcome is Match || outcome is NoMatch || outcome is Error,
        outcome matches Outcome::Match { end, .. } ==> (plain ==> forall|i: Inspected| #[trigger]
            s.as_search_c(fragment, prog, slots, Ok(Some(Found::Match(Hit { at: input.at, end, inspected: i })))))
            && (optr ==> forall|i: Inspected| #[trigger]
            s.as_first_c(fragment, prog, slots, Ok(Some(Found::Match(Hit { at: input.at, end, inspected: i }))))),
        outcome is NoMatch && (s.anchored || nx > fragment.end) ==> answered_none(s, fragment, prog, slots, plain, optr),
        outcome is NoMatch && !s.anchored && nx <= fragment.end ==> specs_from(s, fragment, prog, plain, optr, nx),
{
    let v = s.search_view(fragment);
    vm::exec::lemma_ran_answer_c(prog, input, bounds, outcome, slots);
    vm::exec::lemma_search_step_c(prog, v, s.anchored, input.at as int, fragment.end as int);
    if let Outcome::Match { end, .. } = outcome {
        lemma_answers_match(s, fragment, prog, slots, input.at, end, plain, optr);
    }
    if outcome is NoMatch {
        if s.anchored || nx > fragment.end {
            lemma_answers_none(s, fragment, prog, slots, input.at as int, plain, optr);
        } else {
            // The next start is past this one.
            vm::spec::lemma_across_ge(v.s, input.at as int + 1);
            lemma_specs_from_next(s, fragment, prog, plain, optr, input.at as int, nx);
        }
    }
}

/// SR1 and SO1 stage 3: a search over `fragment` that stands at `at`,
/// where the search specs answer as from the fragment's start, and whose
/// attempt there matches with the state model's answer, answers that
/// match, as the specs do.
proof fn lemma_answers_match<U: CodeUnit>(
    s: &Search<'_, U>,
    fragment: Fragment,
    prog: Program<U>,
    slots: Seq<Option<usize>>,
    at: usize,
    end: usize,
    plain: bool,
    optr: bool,
)
    requires
        fragment.start <= at <= fragment.end,
        specs_from(s, fragment, prog, plain, optr, at as int),
        vm::exec::answer_c(prog, s.search_view(fragment), at as int) matches Some(Some((st, e, sl))) && e == end
            && vm::exec::slots_c(slots) == sl.update(0, Some(st)).update(1, Some(e)),
    ensures
        plain ==> forall|i: Inspected| #[trigger]
            s.as_search_c(fragment, prog, slots, Ok(Some(Found::Match(Hit { at, end, inspected: i })))),
        optr ==> forall|i: Inspected| #[trigger]
            s.as_first_c(fragment, prog, slots, Ok(Some(Found::Match(Hit { at, end, inspected: i })))),
{
    reveal(specs_from);
    reveal(Search::as_search_c);
    reveal(Search::as_first_c);
    vm::exec::lemma_search_step_c(prog, s.search_view(fragment), s.anchored, at as int, fragment.end as int);
}

/// SO1 stage 3 (route B'): a search whose facts are checked over a
/// specified program meets the premise of [`Search::refines_opt`]
/// ([`lemma_facts_checked`]).
proof fn lemma_refines_checked<U: CodeUnit>(
    s: &Search<'_, U>,
    fragment: Fragment,
    covered: bool,
    may_range: bool,
    prog: Program<U>,
)
    requires
        fragment.end <= s.subject@.len(),
        s.refines_checked(fragment, covered, may_range, prog),
    ensures
        s.refines_opt(fragment, covered, may_range, prog),
{
    reveal(Search::refines_checked);
    reveal(Search::refines_opt);
    lemma_facts_checked(s, fragment, prog);
}

/// SO1 stage 3, the premise discharged by the checked facts: when every
/// fact of the search is checked over the program
/// ([`StartOpt::checked_for`], as [`StartOpt::from_program`] makes them):
/// its minimum length (`min_holds`), its start bitmap (`starts_hold`),
/// its first code unit (`first_holds`) and its required code unit
/// (`req_holds`), the last two sharing no unit, no start the facts rule
/// out has a match ([`Search::facts_hold`]). WT1 makes each match a path
/// of the program (`lemma_answer_c_matched`), which the checked facts
/// speak of. With a first code unit the required one is looked for from
/// the unit after the start, which a match's required unit is past when
/// it is not the first unit's. Where the two pairs share a unit
/// (`(a){2,3}`, `a.*a`), [`StartOpt::from_program`] keeps the first code
/// unit and drops the required one.
proof fn lemma_facts_checked<U: CodeUnit>(s: &Search<'_, U>, fragment: Fragment, prog: Program<U>)
    requires
        vm::spec::specified_c(prog),
        fragment.end <= s.subject@.len(),
        s.start_opt.checked_for(prog),
    ensures
        s.facts_hold(fragment, prog),
{
    reveal(Search::facts_hold);
    let v = s.search_view(fragment);
    assert forall|q: int|
        0 <= q <= fragment.end && #[trigger] vm::exec::matches_c(prog, s.search_view(fragment), q) implies !s.start_opt.ruled(
        s.search_view(fragment).s,
        q,
    ) by {
        vm::exec::lemma_answer_c_matched(prog, v, q);
        let e = vm::exec::answer_c(prog, v, q)->Some_0->Some_0.1;
        assert(matched(&prog, v.s, q, e));
        if let Some((a, b)) = s.start_opt.first {
            let f = (a.spec_value() as u8, b.spec_value() as u8);
            assert(q < v.s.len() && pair_has(f, wt_unit(v.s, q)));
            U::lemma_value_injective(v.s[q], a);
            U::lemma_value_injective(v.s[q], b);
            assert(v.s[q] == a || v.s[q] == b);
        }
        if let Some((a, b)) = s.start_opt.req {
            let p = (a.spec_value() as u8, b.spec_value() as u8);
            assert(vm::starts::req_between(p, v.s, q, e));
            let k = choose|k: int| q <= k < e && pair_has(p, #[trigger] wt_unit(v.s, k));
            U::lemma_value_injective(v.s[k], a);
            U::lemma_value_injective(v.s[k], b);
            assert(v.s[k] == a || v.s[k] == b);
            if s.start_opt.first is Some {
                assert(k != q);
            }
        }
    }
}

/// SO1 stage 3: a stop of the start-of-match optimizations at `at`, which
/// rules out `at` and, unanchored, every later start of the fragment,
/// leaves no first match: under the facts' premise, no start it rules out
/// matches.
proof fn lemma_stop_first_c<U: CodeUnit>(s: &Search<'_, U>, fragment: Fragment, prog: Program<U>, at: int)
    requires
        s.facts_hold(fragment, prog),
        fragment.end <= s.subject@.len(),
        0 <= at <= fragment.end,
        scan_sound(s.start_opt, s.search_view(fragment).s, s.anchored, at, Start::Stop),
    ensures
        vm::exec::first_c(prog, s.search_view(fragment), s.anchored, at, fragment.end as int) is None,
{
    let v = s.search_view(fragment);
    reveal(Search::facts_hold);
    reveal(scan_sound);
    assert(!vm::exec::matches_c(prog, v, at));
    if !s.anchored {
        assert forall|q: int| at <= q <= fragment.end implies !#[trigger] vm::exec::matches_c(prog, v, q) by {
            assert(s.start_opt.ruled(v.s, q));
        }
    }
    vm::exec::lemma_first_c_none(prog, v, s.anchored, at, fragment.end as int);
}

/// SO1 stage 3: the first code unit's scan, unanchored and outside UTF
/// mode, skips from `at` to `a` only starts it rules out, so under the
/// facts' premise the first match from `at` is the one from `a`.
proof fn lemma_skip_first_c<U: CodeUnit>(
    s: &Search<'_, U>,
    fragment: Fragment,
    prog: Program<U>,
    at: int,
    a: usize,
)
    requires
        s.facts_hold(fragment, prog),
        s.start_opt.first is Some && !s.anchored ==> !prog.utf,
        s.anchored ==> a == at,
        fragment.end <= s.subject@.len(),
        0 <= at < a <= fragment.end,
        scan_sound(s.start_opt, s.search_view(fragment).s, s.anchored, at, Start::At(a)),
    ensures
        vm::exec::first_c(prog, s.search_view(fragment), s.anchored, at, fragment.end as int)
            == vm::exec::first_c(prog, s.search_view(fragment), s.anchored, a as int, fragment.end as int),
{
    let v = s.search_view(fragment);
    reveal(Search::facts_hold);
    reveal(scan_sound);
    assert forall|q: int| at <= q < a implies !#[trigger] vm::exec::matches_c(prog, v, q) by {
        assert(s.start_opt.ruled(v.s, q));
    }
    vm::exec::lemma_first_c_skip(prog, v, at, a as int, fragment.end as int);
}

/// SO1 stage 3: the first code unit's scan over the window `s` from
/// `from` (`hay`, the rest of the window) rules out each start it passes
/// and, finding nothing, every start from `from` to the window's end.
proof fn lemma_first_scan_ruled<U: CodeUnit>(
    opt: StartOpt<U>,
    s: Seq<U>,
    hay: Seq<U>,
    from: int,
    a: U,
    b: U,
    found: Option<usize>,
)
    requires
        opt.first == Some((a, b)),
        0 <= from <= s.len(),
        hay == s.subrange(from, s.len() as int),
        found matches Some(i) ==> i < hay.len(),
        found matches Some(i) ==> forall|j: int| 0 <= j < i ==> hay[j] != a && hay[j] != b,
        found is None ==> forall|j: int| 0 <= j < hay.len() ==> hay[j] != a && hay[j] != b,
    ensures
        found matches Some(i) ==> forall|q: int| from <= q < from + i ==> #[trigger] opt.ruled(s, q),
        found is None ==> forall|q: int| from <= q <= s.len() ==> #[trigger] opt.ruled(s, q),
{
    if let Some(i) = found {
        assert forall|q: int| from <= q < from + i implies #[trigger] opt.ruled(s, q) by {
            assert(hay[q - from] != a && hay[q - from] != b);
            assert(s[q] == hay[q - from]);
        }
    } else {
        assert forall|q: int| from <= q <= s.len() implies #[trigger] opt.ruled(s, q) by {
            if q < s.len() {
                assert(hay[q - from] != a && hay[q - from] != b);
                assert(s[q] == hay[q - from]);
            }
        }
    }
}

/// SO1 stage 3: a required code unit's scan from `p` (one past `at` when
/// there is a first code unit) that finds none rules out every start from
/// `at` on.
proof fn lemma_req_scan_ruled<U: CodeUnit>(opt: StartOpt<U>, s: Seq<U>, hay: Seq<U>, at: int, p: int, a: U, b: U)
    requires
        opt.req == Some((a, b)),
        0 <= at <= s.len(),
        p == at + (if opt.first is Some {
            1int
        } else {
            0int
        }),
        p <= s.len() ==> hay == s.subrange(p, s.len() as int),
        p > s.len() ==> hay.len() == 0,
        forall|j: int| 0 <= j < hay.len() ==> hay[j] != a && hay[j] != b,
    ensures
        forall|q: int| at <= q ==> #[trigger] opt.ruled(s, q),
{
    assert forall|q: int| at <= q implies #[trigger] opt.ruled(s, q) by {
        let f = if opt.first is Some {
            1int
        } else {
            0int
        };
        assert forall|j: int| q + f <= j < s.len() implies !(s[j] == a || s[j] == b) by {
            assert(s[j] == hay[j - p]);
        }
    }
}

/// A newline starts at `q` of `s` under the convention `nl`
/// ([`StartScan::newline_at`]).
pub(crate) open spec fn nl_at<U: CodeUnit>(s: Seq<U>, nl: Newline, utf: bool, q: int) -> bool {
    crate::vm::spec::newline_at_spec(s, nl, utf, q) is Some
}

/// `e` ends the line that runs from `from` in `s`: the first newline at or
/// after `from`, or the end of `s` when there is none. One position at
/// most ends it ([`lemma_line_end_unique`]), so a walk from `from` and an
/// earlier one that went past `from` without a newline find the same end.
/// Opaque, so its quantifier stays out of the search loops' proofs
/// ([`lemma_line_kept`]).
#[verifier::opaque]
pub(crate) open spec fn line_end_at<U: CodeUnit>(s: Seq<U>, nl: Newline, utf: bool, from: int, e: int) -> bool {
    &&& 0 <= from <= e <= s.len()
    &&& e == s.len() || nl_at(s, nl, utf, e)
    &&& forall|q: int| from <= q < e ==> !#[trigger] nl_at(s, nl, utf, q)
}

/// WB4: one past the first line's end FIRSTLINE keeps
/// ([`StartScan::optimize_line`]), or `lo` before it walks the line.
pub(crate) open spec fn line_mark(line: Option<usize>, lo: int) -> int {
    match line {
        Some(e) => e + 1,
        None => lo,
    }
}

/// WB4: one past where the required code unit was last found, or 0.
pub(crate) open spec fn req_mark(req_found: Option<usize>) -> int {
    match req_found {
        Some(f) => f + 1,
        None => 0,
    }
}

/// WB4: where the scans leave the search, `end` when they stop it.
pub(crate) open spec fn stop_at(r: Start, end: int) -> int {
    match r {
        Start::At(a) => a as int,
        Start::Stop => end,
    }
}

/// WB4, the bumpalong loop's bound ([`Search::bumpalong`]): from `spent0`
/// at the fragment's start `start`, at most four units per position up
/// to `at`, besides how far the first line's end (`m`, [`line_mark`]) and
/// the required unit's scan (`r` from `r0`, [`req_mark`]) moved on.
/// Opaque, so the loop's proof carries one atom.
#[verifier::opaque]
pub(crate) open spec fn scans_upto(spent: int, spent0: int, start: int, at: int, m: int, r: int, r0: int) -> bool {
    spent <= spent0 + 4 * (at - start) + (m - start) + (r - r0)
}

/// WB4, a fragment's bound ([`Search::bumpalong`]): five units per
/// position from `start` to `end`, and four, besides how far the required
/// unit's scan moved on. Opaque, as [`scans_upto`].
#[verifier::opaque]
pub(crate) open spec fn scans_within(spent: int, spent0: int, start: int, end: int, r: int, r0: int) -> bool {
    spent <= spent0 + 5 * (end - start) + 4 + (r - r0)
}

/// WB4, a fragment's scans from `start` to `end` ([`Search::bumpalong`]):
/// [`scans_within`] for `spent` from `spent0`, and where the required
/// unit was found (`req`, from `req0`) moved on only, to inside the
/// fragment. Opaque, as [`scans_upto`].
#[verifier::opaque]
pub(crate) open spec fn scans_done(spent: int, spent0: int, start: int, end: int, req: Option<usize>, req0: Option<
    usize,
>) -> bool {
    &&& scans_within(spent, spent0, start, end, req_mark(req), req_mark(req0))
    &&& req_mark(req0) <= req_mark(req)
    &&& req == req0 || (req matches Some(f) && f < end)
}

/// WB4, what one call of the start scans from `at` over `s` leaves ([`Search::optimize`], [`StartScan::optimize_line`]): the first
/// line's end it keeps (`line0` to `line1`, [`line_end_at`]), where the
/// required unit was found (`req0` to `req1`), and the units it covered
/// (`spent0` to `spent1`), with the fragment's start `lo`. Opaque, so a
/// search loop's proof carries one atom.
#[verifier::opaque]
pub(crate) open spec fn scan_step<U: CodeUnit>(
    s: Seq<U>,
    nl: Newline,
    utf: bool,
    at: int,
    lo: int,
    r: Start,
    line0: Option<usize>,
    line1: Option<usize>,
    req0: Option<usize>,
    req1: Option<usize>,
    spent0: int,
    spent1: int,
) -> bool {
    &&& line1 matches Some(e) ==> line_end_at(s, nl, utf, at, e as int) || (line1 == line0 && e < at)
    &&& req_mark(req0) <= req_mark(req1)
    &&& req1 == req0 || (req1 matches Some(f) && f < s.len())
    &&& spent1 <= spent0 + (stop_at(r, s.len() as int) - at) + (line_mark(line1, lo) - line_mark(line0, lo)) + (
    req_mark(req1) - req_mark(req0)) + 3
}

/// WB4, what the bumpalong loop over `s` keeps ([`Search::bumpalong`])
/// from the fragment's start `start` to `at`: [`scans_upto`] for `spent`
/// from `spent0`, the first line's end `line` a walk from `from` found,
/// and where the required unit was found, from `req0` on. Opaque, as
/// [`scan_step`].
#[verifier::opaque]
pub(crate) open spec fn scans_kept<U: CodeUnit>(
    s: Seq<U>,
    nl: Newline,
    utf: bool,
    start: int,
    at: int,
    line: Option<usize>,
    from: int,
    req: Option<usize>,
    req0: Option<usize>,
    spent: int,
    spent0: int,
) -> bool {
    &&& scans_upto(spent, spent0, start, at, line_mark(line, start), req_mark(req), req_mark(req0))
    &&& line matches Some(e) ==> line_end_at(s, nl, utf, from, e as int)
    &&& start <= from <= at
    &&& req_mark(req0) <= req_mark(req)
    &&& req == req0 || (req matches Some(f) && f < s.len())
}

/// Where the walk that found the first line's end `line` began, after a
/// call of the start scans from `before` (the call's walk, if it made
/// one). Opaque, as [`scan_step`].
#[verifier::opaque]
pub(crate) open spec fn walked_from<U: CodeUnit>(
    s: Seq<U>,
    nl: Newline,
    utf: bool,
    line: Option<usize>,
    from: int,
    before: int,
) -> int {
    if line matches Some(e) && line_end_at(s, nl, utf, before, e as int) {
        before
    } else {
        from
    }
}

/// WB4: a fragment's bound holds before any scan. A lemma, not a
/// revealing `assert` in [`Search::bumpalong`]: that one costs the loop's
/// proof more than its limit.
proof fn lemma_scans_none(spent: int, start: int, end: int, req: Option<usize>)
    ensures
        start <= end ==> scans_done(spent, spent, start, end, req, req),
{
    reveal(scans_done);
    reveal(scans_within);
}

/// WB4: the bumpalong loop starts with no scan.
proof fn lemma_scans_begin<U: CodeUnit>(s: Seq<U>, nl: Newline, utf: bool, start: int, req: Option<usize>, spent: int)
    requires
        0 <= start,
    ensures
        scans_kept(s, nl, utf, start, start, None, start, req, req, spent, spent),
{
    reveal(scans_kept);
    reveal(scans_upto);
}

/// WB4: from what the bumpalong loop keeps at its start `top`, a call of
/// the start scans from `at` (past the leading boundary's failures) meets
/// [`Search::optimize`]'s needs.
proof fn lemma_scans_before<U: CodeUnit>(
    s: Seq<U>,
    nl: Newline,
    utf: bool,
    start: int,
    top: int,
    at: int,
    line: Option<usize>,
    from: int,
    req: Option<usize>,
    req0: Option<usize>,
    spent: int,
    spent0: int,
)
    requires
        scans_kept(s, nl, utf, start, top, line, from, req, req0, spent, spent0),
        top <= at,
    ensures
        start <= at,
        line matches Some(e) ==> e < at || line_end_at(s, nl, utf, at, e as int),
{
    reveal(scans_kept);
    lemma_line_kept(s, nl, utf, line, from, at);
}

/// WB4: one pass of the bumpalong loop's scans, from the loop's start
/// `top` (`before` past the leading boundary's failures) to `a` (the end
/// of `s` when they stop the search, `r`), keeps what the loop keeps for
/// any later start, and the fragment's bound.
proof fn lemma_scans_after<U: CodeUnit>(
    s: Seq<U>,
    nl: Newline,
    utf: bool,
    start: int,
    top: int,
    before: int,
    r: Start,
    line0: Option<usize>,
    line1: Option<usize>,
    from: int,
    req1: Option<usize>,
    req2: Option<usize>,
    req0: Option<usize>,
    spent1: int,
    spent2: int,
    spent0: int,
)
    requires
        scans_kept(s, nl, utf, start, top, line0, from, req1, req0, spent1, spent0),
        scan_step(s, nl, utf, before, start, r, line0, line1, req1, req2, spent1, spent2),
        top <= before <= stop_at(r, s.len() as int) <= s.len(),
    ensures
        scans_kept(
            s,
            nl,
            utf,
            start,
            stop_at(r, s.len() as int) + 1,
            line1,
            walked_from(s, nl, utf, line1, from, before),
            req2,
            req0,
            spent2,
            spent0,
        ),
        scans_done(spent2, spent0, start, s.len() as int, req2, req0),
{
    reveal(scans_done);
    reveal(scans_kept);
    reveal(scan_step);
    reveal(walked_from);
    reveal(scans_upto);
    reveal(scans_within);
    if let Some(e) = line1 {
        if line_end_at(s, nl, utf, before, e as int) {
            lemma_line_kept(s, nl, utf, line1, before, before);
        } else {
            lemma_line_kept(s, nl, utf, line1, from, from);
        }
    }
}

/// WB4: the scans of one fragment ([`Search::run_with`]), from `s` to `e`
/// of a subject of `n` units, keep the search's bound: six units per
/// position before the next fragment, and seven over the subject.
#[allow(clippy::too_many_arguments)]
proof fn lemma_fragment_scans(
    spent: int,
    spent0: int,
    spent1: int,
    later: bool,
    s: int,
    e: int,
    n: int,
    req0: Option<usize>,
    req1: Option<usize>,
)
    requires
        0 <= e <= n,
        0 <= s,
        !later ==> spent1 == spent0 && req0 is None,
        later ==> spent1 <= spent0 + 6 * s + req_mark(req0) && s < e,
        s <= e ==> scans_done(spent, spent1, s, e, req1, req0),
        s > e ==> spent == spent1 && req1 == req0,
        req0 matches Some(f) ==> f < n,
    ensures
        spent <= spent0 + 6 * e + 4 + req_mark(req1),
        spent <= spent0 + 7 * n + 5,
        req1 matches Some(f) ==> f < n,
{
    reveal(scans_done);
    reveal(scans_within);
}

/// One position at most ends the line from `from` ([`line_end_at`]).
proof fn lemma_line_end_unique<U: CodeUnit>(s: Seq<U>, nl: Newline, utf: bool, from: int, e1: int, e2: int)
    requires
        line_end_at(s, nl, utf, from, e1),
        line_end_at(s, nl, utf, from, e2),
    ensures
        e1 == e2,
{
    reveal(line_end_at);
    if e1 < e2 {
        assert(!nl_at(s, nl, utf, e1));
    } else if e2 < e1 {
        assert(!nl_at(s, nl, utf, e2));
    }
}

/// The first line's end a search loop keeps (`line`, found by a walk from
/// `from`) is still the end of the line from a later start `at`, unless
/// `at` is past it, and lies inside `s`.
pub(crate) proof fn lemma_line_kept<U: CodeUnit>(
    s: Seq<U>,
    nl: Newline,
    utf: bool,
    line: Option<usize>,
    from: int,
    at: int,
)
    requires
        line matches Some(e) ==> line_end_at(s, nl, utf, from, e as int),
        from <= at,
    ensures
        line matches Some(e) ==> (e < at || line_end_at(s, nl, utf, at, e as int)) && e <= s.len(),
{
    reveal(line_end_at);
}

/// UTF mode: every unit `j` from `p` to where `across_char` stops
/// continues a character.
proof fn lemma_across_cont<U: CodeUnit>(s: Seq<U>, p: int, j: int)
    requires
        0 <= p <= j < crate::vm::spec::across_char_spec(s, p),
    ensures
        0 <= j < s.len(),
        s[j].spec_continuation(),
    decreases s.len() - p,
{
    if 0 <= p < s.len() && s[p].spec_continuation() && U::WIDTH == Width::W8 && j > p {
        lemma_across_cont(s, p + 1, j);
    }
}

/// UTF mode: no newline starts at a unit that continues a character.
proof fn lemma_cont_not_newline<U: CodeUnit>(s: Seq<U>, nl: Newline, q: int)
    requires
        0 <= q < s.len(),
        s[q].spec_continuation(),
    ensures
        !nl_at(s, nl, true, q),
{
    reveal(crate::vm::spec::newline_at_spec);
    U::lemma_unit_ascii(s[q]);
    if U::spec_unicode_newline_at(s, q, true) is Some {
        U::lemma_newline_in_char(s, q);
    }
}

/// One step of FIRSTLINE's walk ([`StartScan::optimize_line`]) from `t0`,
/// where no newline starts, to `t`, the next character: no newline
/// starts from `from` to `t` either, as the units the step passes
/// continue the character at `t0`.
proof fn lemma_walk_step<U: CodeUnit>(s: Seq<U>, nl: Newline, utf: bool, from: int, t0: int, t: int)
    requires
        0 <= from <= t0 < s.len(),
        forall|q: int| from <= q < t0 ==> !#[trigger] nl_at(s, nl, utf, q),
        !nl_at(s, nl, utf, t0),
        t == if utf {
            crate::vm::spec::across_char_spec(s, t0 + 1)
        } else {
            t0 + 1
        },
    ensures
        forall|q: int| from <= q < t ==> !#[trigger] nl_at(s, nl, utf, q),
{
    if utf {
        assert forall|q: int| from <= q < t implies !#[trigger] nl_at(s, nl, utf, q) by {
            if q > t0 {
                lemma_across_cont(s, t0 + 1, q);
                lemma_cont_not_newline(s, nl, q);
            }
        }
    }
}

impl<U: CodeUnit> StartScan<U> {
    /// No start-of-match optimization moves or stops a search: no first
    /// unit, start bitmap, start-of-line rule, minimum length, required
    /// unit or FIRSTLINE (the plain search `vm::exec::search_c` states,
    /// SR1).
    pub(crate) open spec fn plain(&self) -> bool {
        &&& !self.firstline
        &&& self.opt.first is None
        &&& self.opt.bitmap is None
        &&& !self.opt.startline
        &&& self.opt.min_length == 0
        &&& self.opt.req is None
    }

    /// The scans SO1 stage 3 covers (verus/theorems/SO1.md): no partial
    /// matching, FIRSTLINE or start-of-line rule, and the start bitmap only
    /// as an anchored search's check. They skip or stop only where
    /// [`StartOpt::ruled`] rules the start out.
    pub(crate) open spec fn stage3(&self) -> bool {
        &&& !self.partial
        &&& !self.firstline
        &&& !self.opt.startline
        &&& (self.opt.bitmap is Some ==> self.anchored)
    }

    /// [`StartScan::optimize_line`] for a caller that keeps no first
    /// line's end between attempts and counts no scan work.
    #[inline(always)]
    pub(crate) fn optimize(
        &self,
        subject: &[U],
        whole: &[U],
        at: usize,
        first_found: &mut (Option<usize>, Option<usize>),
        req_found: &mut Option<usize>,
    ) -> (r: Start)
        requires
            at <= subject@.len(),
        ensures
            r matches Start::At(a) ==> at <= a <= subject@.len(),
            self.plain() ==> r == Start::At(at),
            r matches Start::At(a) ==> (self.anchored ==> a == at),
            // SO1 stage 3.
            self.stage3() ==> scan_sound(self.opt, subject@, self.anchored, at as int, r),
    {
        let mut line = None;
        let tracked mut spent = Ghost(0int);
        self.optimize_line(subject, whole, at, first_found, req_found, &mut line, Ghost(0), Tracked(&mut spent))
    }

    /// FIRSTLINE: the end of the first line from `at`
    /// ([`StartScan::optimize_line`]), from `line` while it is at or after
    /// `at`, else walked and kept in `line`. WB4: `spent` grows by at most
    /// how far [`line_mark`] moves on.
    #[inline(always)]
    fn first_line_end(
        &self,
        subject: &[U],
        at: usize,
        line: &mut Option<usize>,
        Ghost(lo): Ghost<int>,
        Tracked(spent): Tracked<&mut Ghost<int>>,
    ) -> (r: usize)
        requires
            at <= subject@.len(),
            lo <= at,
            *old(line) matches Some(e) ==> e < at || line_end_at(subject@, self.newline, self.utf, at as int, e as int),
        ensures
            *final(line) == Some(r),
            at <= r <= subject@.len(),
            line_end_at(subject@, self.newline, self.utf, at as int, r as int),
            // A walk from `at` finds `r`.
            forall|t: int| #[trigger] line_end_at(subject@, self.newline, self.utf, at as int, t) ==> t == r,
            *old(line) matches Some(e) && at <= e ==> *final(line) == *old(line),
            final(spent)@ <= old(spent)@ + line_mark(*final(line), lo) - line_mark(*old(line), lo),
    {
        let end = subject.len();
        units_len(subject);
        // Nested: Verus does not support `let` chains.
        #[allow(clippy::collapsible_if)]
        if let Some(e) = *line {
            if e >= at {
                // The end an earlier attempt's walk found, which this one's
                // would find again.
                proof {
                    reveal(line_end_at);
                    assert forall|t: int| #[trigger]
                        line_end_at(subject@, self.newline, self.utf, at as int, t) implies t == e by {
                        lemma_line_end_unique(subject@, self.newline, self.utf, at as int, t, e as int);
                    }
                }
                return e;
            }
        }
        let ghost s0 = spent@;
        let mut t = at;
        while t < end && !self.newline_at(subject, t)
            invariant
                at <= t <= end,
                end == subject@.len(),
                end <= isize::MAX,
                forall|q: int| at <= q < t ==> !#[trigger] nl_at(subject@, self.newline, self.utf, q),
                spent@ <= s0 + (t - at),
            decreases end - t,
        {
            let ghost t0 = t;
            t = self.next_char(subject, t);
            #[cfg(test)]
            tests::note_walk_step();
            proof {
                lemma_walk_step(subject@, self.newline, self.utf, at as int, t0 as int, t as int);
                *spent = Ghost(spent@ + 1);
            }
        }
        proof {
            *spent = Ghost(spent@ + 1);
            reveal(line_end_at);
            assert forall|u: int| #[trigger] line_end_at(subject@, self.newline, self.utf, at as int, u) implies u == t by {
                lemma_line_end_unique(subject@, self.newline, self.utf, at as int, u, t as int);
            }
        }
        *line = Some(t);
        t
    }

    /// [`StartScan::optimize_line`] for the tests, which count no scan
    /// work.
    #[cfg(test)]
    pub(crate) fn optimize_cached(
        &self,
        subject: &[U],
        at: usize,
        first_found: &mut (Option<usize>, Option<usize>),
        req_found: &mut Option<usize>,
        line: &mut Option<usize>,
    ) -> Start
        requires
            at <= subject@.len(),
            *old(line) matches Some(e) ==> e < at || line_end_at(subject@, self.newline, self.utf, at as int, e as int),
    {
        let tracked mut spent = Ghost(0int);
        self.optimize_line(subject, subject, at, first_found, req_found, line, Ghost(0), Tracked(&mut spent))
    }

    /// The start-of-match optimizations before an attempt at `at` in
    /// `subject` (which ends at the fragment's end, a prefix of `whole`,
    /// the caller's subject); see the module comment. `req_found` carries
    /// upstream's memory of where the required code unit was found from
    /// one attempt to the next (`None` at the start of a search). An
    /// attempt never moves back, nor past the end.
    ///
    /// Under FIRSTLINE, `line` carries the end of the first line from one
    /// attempt to the next (`None` at the start of a fragment): the first
    /// newline at or after an earlier attempt's start, which is the first
    /// newline at or after this one's while this one starts at or before
    /// it ([`line_end_at`]), so the line is walked once per fragment, not
    /// once per attempt.
    ///
    /// WB4: `spent` counts the units the scans cover. It grows by at most
    /// how far the attempt moves on (to the end, when the scans stop the
    /// search), how far the first line's end and the required unit's
    /// position move on ([`line_mark`] from `lo`, the fragment's start,
    /// and [`req_mark`]), and 3.
    ///
    /// The scans use `memchr` as upstream does (#184). A caseless first
    /// code unit is one `memchr2` for both cases, so upstream's memory of
    /// where each case was found (`memchr_found_first_cu`, `_first_found`
    /// here, which callers still pass) is not needed: the remembered
    /// position of a case is always its first occurrence at or after the
    /// start, or the end of the scan when it has none, so the earlier of
    /// the two is what `memchr2` finds.
    // Nested `if`s, not let chains, which Verus does not support.
    #[allow(clippy::collapsible_if, clippy::too_many_arguments)]
    // Inlined into the start-position loop: called beside it, out of line,
    // its code and the loop's cost i-cache misses on arm64 (about 5% on
    // the backreference workloads, #468's bench). Taking the loop out of
    // `run_inner` instead cost a call per match (5% on lookbehind-holmes).
    #[inline(always)]
    #[verifier::spinoff_prover]
    pub(crate) fn optimize_line(
        &self,
        subject: &[U],
        whole: &[U],
        at: usize,
        _first_found: &mut (Option<usize>, Option<usize>),
        req_found: &mut Option<usize>,
        line: &mut Option<usize>,
        Ghost(lo): Ghost<int>,
        Tracked(spent): Tracked<&mut Ghost<int>>,
    ) -> (r: Start)
        requires
            at <= subject@.len(),
            lo <= at,
            *old(line) matches Some(e) ==> e < at || line_end_at(subject@, self.newline, self.utf, at as int, e as int),
        ensures
            r matches Start::At(a) ==> at <= a <= subject@.len(),
            self.plain() ==> r == Start::At(at),
            r matches Start::At(a) ==> (self.anchored ==> a == at),
            // SO1 stage 3.
            self.stage3() ==> scan_sound(self.opt, subject@, self.anchored, at as int, r),
            // The first line's end, walked at most once per fragment.
            !self.firstline ==> *final(line) == *old(line),
            self.firstline ==> (*final(line) matches Some(e) && line_end_at(
                subject@,
                self.newline,
                self.utf,
                at as int,
                e as int,
            )),
            *old(line) matches Some(e) && at <= e ==> *final(line) == *old(line),
            // WB4.
            req_mark(*old(req_found)) <= req_mark(*final(req_found)),
            *final(req_found) == *old(req_found) || (*final(req_found) matches Some(f) && f < subject@.len()),
            final(spent)@ <= old(spent)@ + (stop_at(r, subject@.len() as int) - at) + (line_mark(*final(line), lo)
                - line_mark(*old(line), lo)) + (req_mark(*final(req_found)) - req_mark(*old(req_found))) + 3,
    {
        proof {
            reveal(scan_sound);
        }
        let ghost at0 = at;
        let ghost s0 = spent@;
        let ghost l0 = *line;
        let ghost r0 = *req_found;
        let mut at = at;
        let opt = &self.opt;
        let end = subject.len();
        let partial = self.partial;
        units_len(subject);
        // FIRSTLINE: the scans for a first unit stop at the first newline.
        let scan_end = if self.firstline {
            self.first_line_end(subject, at, line, Ghost(lo), Tracked(spent))
        } else {
            end
        };
        let scan = match subject.get(..scan_end) {
            Some(s) => s,
            None => subject,
        };
        proof {
            assert(scan@.len() == scan_end);
            if !self.firstline {
                assert(scan@ =~= subject@);
            }
            U::lemma_eq_spec();
        }
        let ghost s1 = spent@;
        if self.anchored {
            if opt.first.is_some() || opt.bitmap.is_some() {
                proof {
                    *spent = Ghost(spent@ + 1);
                }
                let ok = match scan.get(at) {
                    Some(c) => {
                        let c = *c;
                        proof {
                            assert(c == subject@[at as int]) by {
                                if !self.firstline {
                                    assert(scan@[at as int] == subject@[at as int]);
                                }
                            }
                        }
                        (match opt.first {
                            Some((a, b)) => c == a || c == b,
                            None => false,
                        }) || (match opt.bitmap {
                            Some(bits) => in_bitmap_wide(&bits, c.value()),
                            None => false,
                        })
                    },
                    None => false,
                };
                if !ok {
                    return Start::Stop;
                }
            }
        } else if let Some((a, b)) = opt.first {
            let hay: &[U] = match scan.get(at..) {
                Some(h) => h,
                None => &[],
            };
            let found = find_either(hay, a, b);
            proof {
                if !self.firstline {
                    assert(hay@ =~= subject@.subrange(at as int, subject@.len() as int));
                    lemma_first_scan_ruled(*opt, subject@, hay@, at as int, a, b, found);
                }
                assert(hay@.len() == scan_end - at);
                // WB4: the units up to the one found, or all of them.
                *spent = Ghost(
                    spent@ + match found {
                        Some(i) => i + 1,
                        None => hay@.len() as int,
                    },
                );
            }
            at = match found {
                Some(i) => at + i,
                None => scan_end,
            };
            // Not found: no match, unless matching partially (a lookbehind
            // can match partially without the first unit) or FIRSTLINE
            // stopped the scan before the end (a match may start with the
            // newline's first unit).
            if !partial && at >= end {
                return Start::Stop;
            }
        } else if opt.startline {
            if at > self.start_offset {
                // A one-unit newline outside UTF mode: the attempt is just after
                // the first newline from `at - 1`, which `memchr` finds (the loop
                // below steps a character at a time).
                let mut scanned = false;
                if !self.utf {
                    if let Some(nl) = one_unit_newline(self.newline) {
                        if let Some(bytes) = as_bytes(scan) {
                            let ghost ab = at;
                            at = line_after(bytes, at, nl);
                            proof {
                                // WB4: the units from the one before `at`
                                // to the newline found.
                                *spent = Ghost(spent@ + (at - ab) + 1);
                            }
                            scanned = true;
                        }
                    }
                }
                if !scanned {
                    let ghost sb = spent@;
                    let ghost ab = at;
                    while at < scan_end && !self.newline_before(whole, at)
                        invariant
                            at0 <= ab <= at <= scan_end,
                            scan_end <= end,
                            scan@.len() == scan_end,
                            end == subject@.len(),
                            spent@ <= sb + (at - ab),
                        decreases scan_end - at,
                    {
                        at = self.next_char(scan, at);
                        proof {
                            *spent = Ghost(spent@ + 1);
                        }
                    }
                    proof {
                        *spent = Ghost(spent@ + 1);
                    }
                }
                proof {
                    // The CRLF check below.
                    *spent = Ghost(spent@ + 1);
                }
                if matches!(self.newline, Newline::Any | Newline::AnyCrLf) && at < scan_end {
                    if at > 0 && unit(subject, at - 1) == Some(CR) && unit(subject, at) == Some(
                        LF,
                    ) {
                        at += 1;
                    }
                }
            }
        } else if let Some(bits) = &opt.bitmap {
            let hay: &[U] = match scan.get(at..) {
                Some(h) => h,
                None => &[],
            };
            let found = find_in_bitmap(hay, bits, opt.bitmap_units);
            proof {
                assert(hay@.len() == scan_end - at);
                // WB4: the units up to the one found, or all of them.
                *spent = Ghost(
                    spent@ + match found {
                        Some(i) => i + 1,
                        None => hay@.len() as int,
                    },
                );
            }
            at = match found {
                Some(i) => at + i,
                None => scan_end,
            };
            if !partial && at >= end {
                return Start::Stop;
            }
        }
        proof {
            // WB4: the scans so far.
            assert(spent@ <= s1 + (at - at0) + 2);
            assert(at <= end);
        }
        let r = self.check_rest(subject, at, req_found, Tracked(spent));
        proof {
            if self.stage3() && r is Stop {
                assert forall|q: int| at0 <= q <= subject@.len() implies #[trigger] opt.ruled(subject@, q) by {
                    if q >= at {
                        assert(opt.ruled(subject@, q));
                    }
                }
            }
        }
        r
    }

    /// [`StartScan::optimize_line`]'s checks after the scans that pick
    /// `at`: the minimum length and the required code unit, which stop the
    /// search or keep `at`. WB4: `spent` grows by at most how far the
    /// required unit's scan moves on, the rest of the subject when the
    /// search stops, and 1.
    #[inline(always)]
    fn check_rest(
        &self,
        subject: &[U],
        at: usize,
        req_found: &mut Option<usize>,
        Tracked(spent): Tracked<&mut Ghost<int>>,
    ) -> (r: Start)
        requires
            at <= subject@.len(),
        ensures
            r matches Start::At(a) ==> a == at,
            self.opt.min_length == 0 && self.opt.req is None ==> r == Start::At(at),
            self.stage3() ==> (r is Stop ==> forall|q: int|
                at <= q <= subject@.len() ==> #[trigger] self.opt.ruled(subject@, q)),
            req_mark(*old(req_found)) <= req_mark(*final(req_found)),
            *final(req_found) == *old(req_found) || (*final(req_found) matches Some(f) && f < subject@.len()),
            final(spent)@ <= old(spent)@ + (stop_at(r, subject@.len() as int) - at) + (req_mark(*final(req_found))
                - req_mark(*old(req_found))) + 1,
    {
        let ghost r0 = *req_found;
        let opt = &self.opt;
        let end = subject.len();
        units_len(subject);
        proof {
            U::lemma_eq_spec();
        }
        // Disabled for partial matching.
        if self.partial {
            return Start::At(at);
        }
        let check_length = end.saturating_sub(at);
        if check_length < opt.min_length {
            return Start::Stop;
        }
        // The required unit, searched for after the first code unit.
        let p = at.saturating_add(
            if opt.first.is_some() {
                1
            } else {
                0
            },
        );
        let req_limit = self.req_limit();
        if let Some((a, b)) = opt.req {
            let ahead = match *req_found {
                Some(found) => p > found,
                None => true,
            };
            if ahead && check_length < req_limit {
                let hay: &[U] = match subject.get(p..) {
                    Some(h) => h,
                    None => &[],
                };
                // Upstream looks for one case, then the other, and
                // remembers whichever it found; `memchr2` remembers the
                // earlier one. The search stops at the same attempts
                // either way: it is skipped only while the remembered
                // position, a unit of either case, is still ahead, and
                // then the unit is present.
                let found = find_either(hay, a, b);
                proof {
                    if found is None {
                        lemma_req_scan_ruled(*opt, subject@, hay@, at as int, p as int, a, b);
                    }
                    assert(p <= end ==> hay@.len() == end - p);
                    assert(p > end ==> hay@.len() == 0);
                    // WB4: the units up to the one found, or all of them;
                    // the scan starts past where the unit was found before.
                    assert(req_mark(r0) <= p);
                    *spent = Ghost(
                        spent@ + match found {
                            Some(i) => i + 1,
                            None => hay@.len() as int,
                        },
                    );
                }
                match found {
                    Some(i) => *req_found = Some(p + i),
                    None => return Start::Stop,
                }
            }
        }
        Start::At(at)
    }

    /// A newline ends just before `at` (upstream's `WAS_NEWLINE`).
    /// The rest of the subject from which the required code unit is not
    /// searched for (upstream's `REQ_CU_MAX`, times 1000 unanchored).
    fn req_limit(&self) -> (r: usize)
        ensures
            r <= 5_000_000,
    {
        if self.anchored {
            req_cu_max::<U>()
        } else {
            req_cu_max::<U>() * 1000
        }
    }

    /// `was_newline` over the whole subject: the character before `at`
    /// takes units from past the fragment's end, as upstream's
    /// `WAS_NEWLINE` does.
    fn newline_before(&self, whole: &[U], at: usize) -> (r: bool)
        ensures
            r == crate::vm::spec::was_newline_spec(whole@, at as int, self.newline, self.utf),
    {
        vm::exec::was_newline(whole, at, self.newline, self.utf)
    }

    /// One character on from `at`: one unit, plus continuation units in
    /// UTF mode (upstream's `ACROSSCHAR`, `vm::exec::across_char`).
    fn next_char(&self, subject: &[U], at: usize) -> (r: usize)
        ensures
            at < subject@.len() ==> at < r <= subject@.len(),
            r >= at,
            at < usize::MAX ==> r > at,
            at < usize::MAX ==> r == crate::vm::spec::next_start(subject@, self.utf, at as int),
            at < usize::MAX ==> r == if self.utf {
                crate::vm::spec::across_char_spec(subject@, at + 1)
            } else {
                at + 1
            },
    {
        let next = at.saturating_add(1);
        units_len(subject);
        proof {
            assert(next == if at < usize::MAX { at + 1 } else { at as int });
        }
        if self.utf {
            vm::exec::across_char(subject, next)
        } else {
            next
        }
    }

    /// A newline starts at `at` (upstream's `IS_NEWLINE`).
    fn newline_at(&self, subject: &[U], at: usize) -> (r: bool)
        ensures
            r ==> at < subject@.len(),
            r == nl_at(subject@, self.newline, self.utf, at as int),
    {
        proof {
            reveal(crate::vm::spec::newline_at_spec);
        }
        units_len(subject);
        let Some(c) = unit(subject, at) else {
            return false;
        };
        match self.newline {
            Newline::Lf => c == LF,
            Newline::Cr => c == CR,
            Newline::Nul => c == 0,
            Newline::CrLf => c == CR && unit(subject, at.saturating_add(1)) == Some(LF),
            Newline::AnyCrLf => c == LF || c == CR,
            Newline::Any => {
                matches!(c, LF | 0x0b | 0x0c | CR) || U::unicode_newline_at(
                    subject,
                    at,
                    self.utf,
                ).is_some()
            },
        }
    }
}
/// Group `g`'s pair of the ovector `ov` is whole, and either unset (both
/// `UNSET`) or inside a subject of `len` code units (OV1). Its start may
/// exceed its end: `\K` in a lookahead moves pair 0's start past the
/// match's end (with `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK`).
pub open spec fn pair_within(ov: Seq<usize>, g: int, len: int) -> bool {
    &&& 0 <= g
    &&& 2 * g + 1 < ov.len()
    &&& ((ov[2 * g] == UNSET && ov[2 * g + 1] == UNSET) || (ov[2 * g] <= len && ov[2 * g + 1]
        <= len))
}

/// The ovector `new` is `old` with only whole pairs written, each
/// [`pair_within`] the subject (OV1).
pub open spec fn ov_within(old: Seq<usize>, new: Seq<usize>, len: int) -> bool {
    &&& new.len() == old.len()
    &&& forall|i: int| 0 <= i < new.len() && #[trigger] new[i] != old[i] ==> pair_within(new, i / 2, len)
}

/// `code` is a limit error: the match, depth or heap limit's. A call
/// that returns one has written nothing to the ovector (TI1,
/// [`run_with_prefilter`]).
pub open spec fn limit_error(code: i32) -> bool {
    code == codes::ERROR_MATCHLIMIT || code == codes::ERROR_DEPTHLIMIT || code == codes::ERROR_HEAPLIMIT
}

/// Whether `code` is a [`limit_error`].
pub(crate) fn is_limit_error(code: i32) -> (r: bool)
    ensures
        r == limit_error(code),
{
    code == codes::ERROR_MATCHLIMIT || code == codes::ERROR_DEPTHLIMIT || code == codes::ERROR_HEAPLIMIT
}

/// [`ov_within`] chains: writing within the subject after writing within
/// it is writing within it.
pub proof fn lemma_ov_within_chain(a: Seq<usize>, b: Seq<usize>, c: Seq<usize>, len: int)
    requires
        ov_within(a, b, len),
        ov_within(b, c, len),
    ensures
        ov_within(a, c, len),
{
    assert forall|i: int| 0 <= i < c.len() && #[trigger] c[i] != a[i] implies pair_within(c, i / 2, len) by {
        let g = i / 2;
        if c[i] == b[i] {
            assert(pair_within(b, g, len));
            if c[2 * g] != b[2 * g] {
                assert(pair_within(c, (2 * g) / 2, len));
            } else if c[2 * g + 1] != b[2 * g + 1] {
                assert(pair_within(c, (2 * g + 1) / 2, len));
            }
        }
    }
}

/// The value of ovector slot `i` after a match: the slot pair of group
/// `i / 2` when both its ends are set, `UNSET` otherwise.
spec fn slot_value(slots: Seq<Option<usize>>, i: int) -> usize {
    let g = i / 2;
    match (slots[2 * g], slots[2 * g + 1]) {
        (Some(s), Some(e)) => if i % 2 == 0 { s } else { e },
        _ => UNSET,
    }
}

/// Group `g`'s pair is set in `slots`.
spec fn pair_set(slots: Seq<Option<usize>>, g: int) -> bool {
    slots[2 * g] is Some && slots[2 * g + 1] is Some
}

/// Where slot `i` falls relative to group `g`'s pair `2g, 2g + 1`.
proof fn lemma_half(i: int, g: int)
    requires
        0 <= i,
        0 <= g,
    ensures
        i / 2 < g ==> i < 2 * g,
        i / 2 == g ==> i == 2 * g || i == 2 * g + 1,
        i / 2 > g ==> i >= 2 * g + 2,
        (i == 2 * g || i == 2 * g + 1) ==> i / 2 == g,
{
}

/// The slots as pairs, a trailing odd slot left out
/// (`slots.as_chunks::<2>().0`, specified by cg-pcre2-unicode's S-vu11).
#[inline(always)]
fn as_pairs(slots: &[Option<usize>]) -> (r: &[[Option<usize>; 2]])
    ensures
        r@.len() == slots@.len() / 2,
        forall|g: int| #![trigger r@[g]] 0 <= g < r@.len() ==> r@[g]@[0] == slots@[2 * g] && r@[g]@[1] == slots@[2 * g + 1],
{
    slots.as_chunks::<2>().0
}

/// Writes `value` to `ovector[at..at + 2]` (`ovector.get_mut(at..at + 2)`,
/// then `copy_from_slice`, against vstd's contracts for both).
#[inline(always)]
fn write_pair(ovector: &mut [usize], at: usize, value: [usize; 2])
    requires
        at + 2 <= old(ovector)@.len(),
    ensures
        final(ovector)@ == old(ovector)@.update(at as int, value@[0]).update(at + 1, value@[1]),
{
    proof {
        vstd::slice::axiom_spec_len(&*ovector);
    }
    if let Some(out) = ovector.get_mut(at..at + 2) {
        out.copy_from_slice(&value);
    }
}

/// Writes the capture pairs that fit in `ovector` (`UNSET` for a group
/// whose start or end is unset) and returns the highest set group plus
/// one. Slots 0 and 1 are the reported start and the end, as the VM left
/// them. Slot `i` of the ovector is written exactly when its pair is one
/// of the slots' and fits whole; nothing else changes. Every slot is unset
/// or at most `len`, the subject's length (the VM's attempts ensure it,
/// OV1 stage 2), so whatever the result, every pair written is unset or
/// inside the subject (OV1, DR1).
// `len` is read only by the contract.
#[allow(unused_variables)]
fn fill_ovector(slots: &[Option<usize>], ovector: &mut [usize], len: usize) -> (r: Result<u32, i32>)
    requires
        slots_within(slots@, len as int),
    ensures
        r matches Err(c) ==> c == INTERNAL,
        final(ovector)@.len() == old(ovector)@.len(),
        ov_within(old(ovector)@, final(ovector)@, len as int),
        r is Ok ==> forall|i: int| 0 <= i < old(ovector)@.len() ==> #[trigger] final(ovector)@[i] == (
            if i / 2 < slots@.len() / 2 && 2 * (i / 2) + 2 <= old(ovector)@.len() {
                slot_value(slots@, i)
            } else {
                old(ovector)@[i]
            }),
        r matches Ok(n) ==> 1 <= n <= slots@.len() / 2 && pair_set(slots@, n - 1)
            && forall|g: int| n <= g < slots@.len() / 2 ==> !pair_set(slots@, g),
{
    let mut captures = 0usize;
    let pairs = as_pairs(slots);
    let mut group = 0;
    while group < pairs.len()
        invariant
            slots_within(slots@, len as int),
            pairs@.len() == slots@.len() / 2,
            forall|g: int| #![trigger pairs@[g]] 0 <= g < pairs@.len() ==> pairs@[g]@[0] == slots@[2 * g] && pairs@[g]@[1] == slots@[2 * g + 1],
            ovector@.len() == ovector.len(),
            slots@.len() == slots.len(),
            group <= pairs@.len(),
            ovector@.len() == old(ovector)@.len(),
            captures <= group,
            captures > 0 ==> pair_set(slots@, captures - 1),
            forall|g: int| captures <= g < group ==> !pair_set(slots@, g),
            forall|i: int| 0 <= i < old(ovector)@.len() ==> #[trigger] ovector@[i] == (
                if i / 2 < group && 2 * (i / 2) + 2 <= old(ovector)@.len() {
                    slot_value(slots@, i)
                } else {
                    old(ovector)@[i]
                }),
            forall|g: int| 0 <= g < group && #[trigger] pair_set(slots@, g) ==> slots@[2 * g]->0 <= len
                && slots@[2 * g + 1]->0 <= len,
            ov_within(old(ovector)@, ovector@, len as int),
        decreases pairs@.len() - group,
    {
        let pair = pairs[group];
        let s = pair[0];
        let e = pair[1];
        let ghost before = ovector@;
        let ghost captures0 = captures;
        proof {
            assert(2 * group + 1 < slots@.len());
            assert(slot_within(slots@[2 * group as int], len as int));
            assert(slot_within(slots@[2 * group + 1], len as int));
        }
        let value = match (s, e) {
            (Some(s), Some(e)) => {
                captures = match group.checked_add(1) {
                    Some(c) => c,
                    None => return Err(INTERNAL),
                };
                [s, e]
            },
            _ => [UNSET, UNSET],
        };
        let at = match group.checked_mul(2) {
            Some(a) => a,
            None => return Err(INTERNAL),
        };
        if at.saturating_add(2) <= ovector.len() {
            write_pair(ovector, at, value);
        }
        proof {
            assert forall|i: int| 0 <= i < old(ovector)@.len() implies #[trigger] ovector@[i] == (
                if i / 2 < group + 1 && 2 * (i / 2) + 2 <= old(ovector)@.len() {
                    slot_value(slots@, i)
                } else {
                    old(ovector)@[i]
                }) by {
                lemma_half(i, group as int);
                assert(before[i] == (if i / 2 < group && 2 * (i / 2) + 2 <= old(ovector)@.len() {
                    slot_value(slots@, i)
                } else {
                    old(ovector)@[i]
                }));
            }
            assert forall|g: int| captures <= g < group + 1 implies !pair_set(slots@, g) by {
                if g < group {
                    assert(captures0 <= g);
                }
            }
            assert forall|i: int|
                0 <= i < ovector@.len() && #[trigger] ovector@[i] != old(ovector)@[i] implies pair_within(
                ovector@,
                i / 2,
                len as int,
            ) by {
                let g = i / 2;
                lemma_half(i, g);
                lemma_half(2 * g, g);
                lemma_half(2 * g + 1, g);
                assert(ovector@[2 * g] != old(ovector)@[2 * g] || ovector@[2 * g + 1] != old(ovector)@[2 * g + 1]
                    || ovector@[i] == old(ovector)@[i]);
            }
        }
        group += 1;
    }
    if captures == 0 {
        // Group 0 is always set after a match.
        return Err(INTERNAL);
    }
    match u32::try_from(captures) {
        Ok(c) => Ok(c),
        Err(_) => Err(INTERNAL),
    }
}

/// [`fill_ovector`] for a match the lean entry's native search found
/// (BT-E, `vm::exec::exec_lean_range`): the groups written straight from the
/// native block's slot words, with the start and the end, as
/// [`fill_ovector`] writes `slots`, the ghost sequence the search's match
/// proof is of (`vm::bt::match_words`), whose slots are those words.
// `len` is read only by the contract. The block is `vm::bt`'s `Vec`, as its
// contracts view it, and a slot word cast to `usize` is a position within
// the subject (`slots_within`).
#[allow(unused_variables, clippy::ptr_arg, clippy::cast_possible_truncation)]
#[inline(always)]
fn fill_ovector_block(
    block: &Vec<u64>,
    nslots: usize,
    start: usize,
    end: usize,
    ovector: &mut [usize],
    len: usize,
    Ghost(slots): Ghost<Seq<Option<usize>>>,
) -> (r: Result<u32, i32>)
    requires
        slots.len() == nslots,
        block@.len() > crate::linear::native::btenc::V0 + nslots,
        slots_within(slots, len as int),
        forall|j: int| 0 <= j < nslots ==> #[trigger] slots[j] == vm::bt::slot_val(
            j,
            start,
            end,
            block@[crate::linear::native::btenc::V0 + j],
        ),
    ensures
        final(ovector)@.len() == old(ovector)@.len(),
        ov_within(old(ovector)@, final(ovector)@, len as int),
        r is Ok ==> forall|i: int| 0 <= i < old(ovector)@.len() ==> #[trigger] final(ovector)@[i] == (
            if i / 2 < slots.len() / 2 && 2 * (i / 2) + 2 <= old(ovector)@.len() {
                slot_value(slots, i)
            } else {
                old(ovector)@[i]
            }),
        r matches Ok(n) ==> 1 <= n <= slots.len() / 2 && pair_set(slots, n - 1)
            && forall|g: int| n <= g < slots.len() / 2 ==> !pair_set(slots, g),
{
    let v0 = crate::linear::native::btenc::V0 as usize;
    let mut captures = 0usize;
    let pairs = nslots / 2;
    let blen = block.len();
    let mut group = 0;
    while group < pairs
        invariant
            slots_within(slots, len as int),
            slots.len() == nslots,
            pairs == nslots / 2,
            block@.len() > v0 + nslots,
            blen == block@.len(),
            v0 == crate::linear::native::btenc::V0,
            forall|j: int| 0 <= j < nslots ==> #[trigger] slots[j] == vm::bt::slot_val(j, start, end, block@[v0 + j]),
            ovector@.len() == ovector.len(),
            group <= pairs,
            ovector@.len() == old(ovector)@.len(),
            captures <= group,
            captures > 0 ==> pair_set(slots, captures - 1),
            forall|g: int| captures <= g < group ==> !pair_set(slots, g),
            forall|i: int| 0 <= i < old(ovector)@.len() ==> #[trigger] ovector@[i] == (
                if i / 2 < group && 2 * (i / 2) + 2 <= old(ovector)@.len() {
                    slot_value(slots, i)
                } else {
                    old(ovector)@[i]
                }),
            ov_within(old(ovector)@, ovector@, len as int),
        decreases pairs - group,
    {
        let ghost before = ovector@;
        let ghost captures0 = captures;
        proof {
            assert(2 * group + 1 < nslots);
            assert(slot_within(slots[2 * group as int], len as int));
            assert(slot_within(slots[2 * group + 1], len as int));
        }
        let (s, e) = if group == 0 {
            (Some(start), Some(end))
        } else {
            let ws = block[v0 + 2 * group];
            let we = block[v0 + 2 * group + 1];
            (
                if ws == u64::MAX {
                    None
                } else {
                    Some(ws as usize)
                },
                if we == u64::MAX {
                    None
                } else {
                    Some(we as usize)
                },
            )
        };
        proof {
            assert(slots[2 * group as int] == vm::bt::slot_val(2 * group, start, end, block@[v0 + 2 * group]));
            assert(slots[2 * group + 1] == vm::bt::slot_val(2 * group + 1, start, end, block@[v0 + 2 * group + 1]));
            assert(s == slots[2 * group as int]);
            assert(e == slots[2 * group + 1]);
        }
        let value = match (s, e) {
            (Some(s), Some(e)) => {
                captures = group + 1;
                [s, e]
            },
            _ => [UNSET, UNSET],
        };
        let at = 2 * group;
        if at + 2 <= ovector.len() {
            write_pair(ovector, at, value);
        }
        proof {
            assert forall|i: int| 0 <= i < old(ovector)@.len() implies #[trigger] ovector@[i] == (
                if i / 2 < group + 1 && 2 * (i / 2) + 2 <= old(ovector)@.len() {
                    slot_value(slots, i)
                } else {
                    old(ovector)@[i]
                }) by {
                lemma_half(i, group as int);
                assert(before[i] == (if i / 2 < group && 2 * (i / 2) + 2 <= old(ovector)@.len() {
                    slot_value(slots, i)
                } else {
                    old(ovector)@[i]
                }));
            }
            assert forall|g: int| captures <= g < group + 1 implies !pair_set(slots, g) by {
                if g < group {
                    assert(captures0 <= g);
                }
            }
            assert forall|i: int|
                0 <= i < ovector@.len() && #[trigger] ovector@[i] != old(ovector)@[i] implies pair_within(
                ovector@,
                i / 2,
                len as int,
            ) by {
                let g = i / 2;
                lemma_half(i, g);
                lemma_half(2 * g, g);
                lemma_half(2 * g + 1, g);
                assert(ovector@[2 * g] != old(ovector)@[2 * g] || ovector@[2 * g + 1] != old(ovector)@[2 * g + 1]
                    || ovector@[i] == old(ovector)@[i]);
            }
        }
        group += 1;
    }
    if captures == 0 {
        // Group 0 is always set after a match.
        return Err(INTERNAL);
    }
    match u32::try_from(captures) {
        Ok(c) => Ok(c),
        Err(_) => Err(INTERNAL),
    }
}



/// Sets unit `c`'s bit in a start bitmap (bit 255 for a unit above 255,
/// as [`in_bitmap_wide`] tests).
fn set_unit(bits: &mut [u8; 32], c: u32) {
    let b = u8::try_from(c).unwrap_or(u8::MAX);
    let i = (b / 8) as usize;
    proof {
        assert(b & 7 < 8) by (bit_vector);
    }
    if i < 32 {
        bits[i] |= 1u8 << (b & 7);
    }
}

/// The start-of-match checks that rule a call out before either engine
/// runs, made once per pattern at compile. A ruled-out call is no match,
/// as the first [`Search::optimize`] of [`run_inner`]'s search would find
/// (`Start::Stop`), or, for the lead, as the attempt would. Only the checks
/// that cost a few compares are kept: the scan for an unanchored pattern's
/// first unit costs about what the engine's own scan after it does, so it
/// stays with the search. The required unit's scan is kept too
/// ([`Gate::check_required`]), for the calls a profile picks
/// (`engine::exec_in`, design 9): there the engine would walk the subject first.
///
/// The caller ([`Regex::match_at`](crate::regex::Regex::match_at)) has
/// already checked the arguments as `check_args` does. Left to the search:
/// partial matching, which skips the checks. A UTF pattern's subject check
/// comes first, as upstream's does: a call the checks rule out has its
/// subject checked as `check_args` would, and goes to the search, which
/// reports the error, when that check fails ([`Gate::rejects`]).
///
/// Each fact is checked over the compiled program at compile
/// ([`Gate::new`]), so a call the gate rules out has no match an attempt
/// of the VM could report ([`Gate::rules_out`], verus/theorems/SO1.md).
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
// In this order: the checks a call makes first share a line (#1290).
#[repr(C)]
pub(crate) struct Gate<U = u8> {
    /// Any check applies, and a call it rules out needs no subject check:
    /// no heap limit of the pattern's own below the default, a program the
    /// checks of [`Gate::new`] cover (verus/theorems/SO1.md), and no
    /// `utf_check`. Only this is tested on the path of a pattern without
    /// one, so that path is the same as before UTF patterns had a gate.
    pub(crate) on: bool,
    /// The pattern is anchored at compile (`facts.anchored` or
    /// `PCRE2_ANCHORED`), so a match starts at the start; never for a UTF
    /// pattern with `PCRE2_MATCH_INVALID_UTF`, whose anchored search starts
    /// at the first valid fragment.
    pub(crate) anchored: bool,
    /// The pattern is anchored at compile as upstream's `REQ_CU_MAX` bound
    /// counts it (`facts.anchored` or `PCRE2_ANCHORED`): `anchored`, and
    /// under `PCRE2_MATCH_INVALID_UTF` too, where `anchored` is not.
    /// (libpcre2 10.49 reports `PCRE2_ERROR_MATCHLIMIT` for `a.*z` under
    /// ANCHORED, UTF and MATCH_INVALID_UTF on 100 `a`, `\xff` and 5,000 `a`
    /// with a match limit of 1: it does not scan the 5,000-unit fragment for
    /// `z`.)
    pub(crate) req_anchored: bool,
    /// The minimum length: a call with fewer units after the start has
    /// none from any later start either.
    pub(crate) min_length: usize,
    /// For an anchored pattern, the units a match can start with: the
    /// first code unit and its other case, or else the start bitmap. As
    /// for the bitmap, a unit above 255 tests bit 255, which only lets
    /// more calls through.
    pub(crate) starts: Option<[u8; 32]>,
    /// The pattern's leading literal run (8-bit patterns; [`Lead`]), when
    /// skipping the attempt is unobservable. Upstream makes the attempt; at
    /// a subject that does not fit the run, it fails inside the run with no
    /// backtracking, so only a limit that trips within those few match
    /// calls, or a callout or verb, could show it. So there is no lead with
    /// callouts or verbs, or with a limit of the pattern's own, and the
    /// caller's limits are checked per call: below [`LEAD_LIMIT`], the
    /// attempt is made. (libpcre2 10.49 reports `PCRE2_ERROR_MATCHLIMIT`
    /// for `^/api/v1/` at `/zzz/xxxxxxxx` with a match limit of 1.)
    pub(crate) lead: Lead,
    pub(crate) _unit: core::marker::PhantomData<U>,
    /// The required code unit and its other case ([`StartOpt::req`]), for
    /// [`Gate::check_required`]: `None` under a heap limit of the pattern's
    /// own below the default, as for `on`.
    pub(crate) req: Option<(U, U)>,
    /// For a UTF pattern without `PCRE2_MATCH_INVALID_UTF`, whose calls
    /// check their subject unless `PCRE2_NO_UTF_CHECK` says not to, when
    /// the checks apply (`on` is then false): the pattern's longest
    /// lookbehind, which the check reads back over.
    pub(crate) utf_check: Option<u32>,
    /// For a UTF pattern without `PCRE2_MATCH_INVALID_UTF`, whose calls
    /// check their subject unless `PCRE2_NO_UTF_CHECK` says not to: the
    /// pattern's longest lookbehind, which the subject check a call
    /// [`Gate::check_required`] rules out makes first reads back over,
    /// whether or not the other checks apply (#1882). Last, so the fields
    /// before it keep their offsets: only a call without the unit reads it.
    pub(crate) req_utf_check: Option<u32>,
}

impl<U: CodeUnit> Gate<U> {
    /// The checks apply: directly (`on`), or after a UTF subject's check
    /// (`utf_check`).
    pub(crate) open spec fn applies(&self) -> bool {
        self.on || self.utf_check is Some
    }

    /// What [`Gate::new`] checked of the program `p` it was made for
    /// (verus/theorems/SO1.md): when the checks apply, `p` is one the
    /// witness invariant covers (no recursion, and lookarounds, a positive
    /// `(*scan_substring:)` included, whose bodies keep control inside
    /// them), and each
    /// fact the gate rules a call out with holds of every path of `p`'s
    /// automaton to "matched": every match consumes at least
    /// `min_length` units, an anchored match's first unit is in `starts`,
    /// and its first units fit the lead.
    pub(crate) open spec fn sound_for(&self, p: Program<U>) -> bool {
        self.applies() ==> {
            &&& wt_prog(&p)
            &&& min_holds(&p, self.min_length as int)
            &&& (self.starts matches Some(b) ==> starts_hold(&p, b))
            &&& self.lead.len <= LEAD_MAX
            &&& lead_holds(&p, self.lead.units@.subrange(0, self.lead.len as int))
        }
    }

    /// No attempt over `s` at `start`, or at any later start when the gate
    /// is not anchored, of a program the gate holds for can report a match
    /// (verus/theorems/SO1.md).
    pub(crate) open spec fn rules_out(&self, s: Seq<U>, start: int) -> bool {
        forall|p: Program<U>, at: int, e: int|
            #[trigger] self.sound_for(p) && start <= at <= s.len() && (self.anchored ==> at == start) ==> !#[trigger] matched(
                &p,
                s,
                at,
                e,
            )
    }

    /// The gate of a pattern with these facts and start-of-match facts, the
    /// lead of its leading literal run (`engine::lead_of`), and `quiet`: no
    /// callouts and no verbs.
    ///
    /// Each fact is checked over the program's automaton
    /// (`vm::starts`, verus/theorems/SO1.md) and dropped when the check
    /// fails; the minimum length is the smaller of the study's and the
    /// checked one. A program the witness invariant does not cover, one
    /// with recursion or with a lookaround whose body control can leave,
    /// gets no gate.
    // A `match` that keeps the checked bitmap, not `Option::filter`, whose
    // closure Verus does not specify.
    #[allow(clippy::manual_filter)]
    pub(crate) fn new(
        facts: &PatternFacts,
        prog: &VerifiedProgram<U>,
        start_opt: &StartOpt<U>,
        lead: Lead,
        quiet: bool,
    ) -> (r: Gate<U>)
        ensures
            r.sound_for(prog.program()),
            r.lead.words_ok(),
    {
        let p = prog.as_program();
        let compile_anchored = facts.anchored || p.compile_options & ANCHORED != 0;
        // Under MATCH_INVALID_UTF an anchored search starts at the first valid
        // fragment, which can be past the start offset (`abc` anchored on
        // `\x80abc` matches at 1), so the gate checks such a pattern as an
        // unanchored one: `rules_out` then covers every later start.
        let anchored = compile_anchored && !(p.utf && p.compile_options & MATCH_INVALID_UTF != 0);
        let own_limits = facts.match_limit.is_some() || facts.depth_limit.is_some() || facts.heap_limit.is_some();
        // A heap limit of the pattern's own below the default lowers the
        // call's limit as a caller's does (`rejects`), so it turns the gate
        // off too.
        let own_heap_low = match facts.heap_limit {
            Some(h) => h < crate::defaults::HEAP_LIMIT,
            None => false,
        };
        // A program the witness invariant covers, whose minimum length
        // is checked (`min_dist` settles on every program but one with
        // more back edges than its passes allow).
        let checked = !own_heap_low && vm::starts::wt_check(p);
        // A minimum length of 0 holds of every program: no pass needed.
        let dist = if !checked {
            None
        } else if start_opt.min_length == 0 {
            proof {
                vm::starts::lemma_min_zero(p);
            }
            Some(0)
        } else {
            vm::starts::min_dist(p)
        };
        let (on, min_length) = match dist {
            Some(m) => (true, if m < start_opt.min_length {
                m
            } else {
                start_opt.min_length
            }),
            None => (false, 0),
        };
        proof {
            if let Some(m) = dist {
                vm::starts::lemma_min_weaker(p, m as int, min_length as int);
            }
        }
        let candidate = if !on || !anchored {
            None
        } else {
            match start_opt.first {
                Some((a, b)) => {
                    let mut bits = [0u8; 32];
                    set_unit(&mut bits, a.value());
                    set_unit(&mut bits, b.value());
                    Some(bits)
                },
                None => start_opt.bitmap,
            }
        };
        let starts = match candidate {
            Some(bits) => if vm::starts::starts_check(p, &bits) {
                Some(bits)
            } else {
                None
            },
            None => None,
        };
        let lead = if on && quiet && !own_limits && matches!(U::WIDTH, Width::W8) && lead.len
            <= LEAD_MAX && vm::starts::lead_check(p, lead.prefix()) {
            lead.seal()
        } else {
            Lead::empty()
        };
        let (on, utf_check) = if on && p.utf && p.compile_options & MATCH_INVALID_UTF == 0 {
            (false, Some(facts.max_lookbehind))
        } else {
            (on, None)
        };
        // A UTF pattern without MATCH_INVALID_UTF keeps the unit with the
        // subject check that a call the unit rules out makes first
        // (`req_utf_check`), whether or not the other checks apply (#1882:
        // a program they do not cover, such as one with recursion, also
        // turns away a subject without the unit before either engine).
        let req = if own_heap_low {
            None
        } else {
            start_opt.req
        };
        let req_utf_check = if p.utf && p.compile_options & MATCH_INVALID_UTF == 0 {
            Some(facts.max_lookbehind)
        } else {
            None
        };
        Gate {
            on,
            min_length,
            anchored,
            starts,
            _unit: core::marker::PhantomData,
            lead,
            req,
            req_anchored: compile_anchored,
            utf_check,
            req_utf_check,
        }
    }

    /// The required code unit's check for a call at `start`, as the
    /// search's first start-of-match check makes it
    /// ([`StartScan::optimize`], upstream's `req_cu` check before its first
    /// attempt): `Some(true)` when neither case of the unit is in the
    /// subject from `start`, `Some(false)` when one is, and `None` when the
    /// check does not apply. It applies when the gate has the unit, the
    /// call does not match partially (which skips the check), its heap
    /// limit is the default or above (as for [`Gate::rejects`]), and the
    /// rest of the subject is shorter than upstream's `REQ_CU_MAX` bound
    /// for the call's anchoring ([`StartScan::req_limit`]). The search's
    /// scans all start at or after `start`, so on `Some(true)` the first
    /// one stops it before any attempt: no callout, limit or mark can show,
    /// and the call is no match. The unit is not one of the facts
    /// [`Gate::new`] checks over the program (verus/theorems/SO1.md): it is
    /// the study's, which the search's own check trusts as well (SO1's
    /// stage 3). The linear engine keeps the unit only where
    /// `vm::starts::req_check` confirms it over the program
    /// (`Linear::prove_required`), so its check does not rest on it.
    ///
    /// A UTF subject is checked before any start-of-match check, as
    /// upstream's is: a call without the unit checks its subject as
    /// `check_args` would (`req_utf_check`, unless `PCRE2_NO_UTF_CHECK`), and
    /// when that check fails the check does not apply, so the engines
    /// report the error. A call with the unit checks it once, in the
    /// engines. Under `PCRE2_MATCH_INVALID_UTF` there is no error, and a
    /// rest without the unit leaves every fragment of it without one;
    /// each fragment is no longer than the rest, so upstream scans each
    /// one for the unit wherever the rest is under the bound.
    // (`match` for `?`: the verified code is written in the forms Verus specifies.)
    #[allow(clippy::question_mark)]
    // Nested `if`s, not a let chain, which Verus does not support.
    #[allow(clippy::collapsible_if)]
    #[inline(always)]
    pub(crate) fn check_required(&self, subject: &[U], start: usize, options: &MatchOptions) -> (r: Option<bool>)
        ensures
            r is Some ==> self.req is Some && start <= subject@.len(),
            r is Some ==> options.options & (PARTIAL_HARD | PARTIAL_SOFT) == 0,
            r is Some ==> options.limits.heap_limit >= crate::defaults::HEAP_LIMIT,
    {
        let (a, b) = match self.req {
            Some(pair) => pair,
            None => return None,
        };
        let opts = options.options;
        if opts & (PARTIAL_HARD | PARTIAL_SOFT) != 0 || options.limits.heap_limit < crate::defaults::HEAP_LIMIT {
            return None;
        }
        // (`subject.get(start..)`.)
        let hay: &[U] = match vm::exec::suffix(subject, start) {
            Some(h) => h,
            None => return None,
        };
        let limit = if self.req_anchored || opts & ANCHORED != 0 {
            req_cu_max::<U>()
        } else {
            req_cu_max::<U>() * 1000
        };
        if hay.len() >= limit {
            return None;
        }
        if find_either(hay, a, b).is_some() {
            return Some(false);
        }
        if let Some(lookbehind) = self.req_utf_check {
            if opts & NO_UTF_CHECK == 0 && check_subject(subject, start, lookbehind, false).is_err() {
                return None;
            }
        }
        Some(true)
    }

    /// Whether the checks rule out every match of a call at `start`: no
    /// attempt of the program the gate was made for at `start`, or at any
    /// later start when the pattern is not anchored, reports a match
    /// ([`Gate::rules_out`], verus/theorems/SO1.md).
    ///
    /// A heap limit below the build's default, the caller's here or the
    /// pattern's own `(*LIMIT_HEAP=)` at compile, turns the gate off:
    /// upstream sizes its frames against the heap limit before its
    /// start-of-match checks, so a lowered limit can report
    /// `PCRE2_ERROR_HEAPLIMIT` on a call these checks would rule out.
    ///
    /// A UTF pattern's call checks its subject first, as upstream's does
    /// before any start-of-match check: a call the checks rule out whose
    /// subject fails the check goes to the search, which reports the error.
    /// The check runs only on that path, so a call the checks let through
    /// checks its subject once, in the search. That path is out of line
    /// ([`Gate::rejects_utf`]) and entered only when `on` is false, so a
    /// pattern without a subject check tests `on` alone, as it would with
    /// no UTF path at all.
    #[inline(always)]
    pub(crate) fn rejects(&self, subject: &[U], start: usize, options: &MatchOptions) -> (r: bool)
        requires
            self.lead.words_ok(),
        ensures
            r ==> self.rules_out(subject@, start as int),
    {
        if !self.on {
            return match self.utf_check {
                Some(lookbehind) => self.rejects_utf(subject, start, options, lookbehind),
                None => false,
            };
        }
        self.checks_rule_out(subject, start, options)
    }

    /// [`Gate::rejects`] for a UTF pattern whose calls check their subject:
    /// the checks, then, for a call they rule out, the subject's check.
    #[inline(never)]
    fn rejects_utf(&self, subject: &[U], start: usize, options: &MatchOptions, lookbehind: u32) -> (r: bool)
        requires
            self.lead.words_ok(),
            self.applies(),
        ensures
            r ==> self.rules_out(subject@, start as int),
    {
        if !self.checks_rule_out(subject, start, options) {
            return false;
        }
        options.options & NO_UTF_CHECK != 0 || check_subject(subject, start, lookbehind, false).is_ok()
    }

    /// The checks of [`Gate::rejects`], before a UTF subject's check.
    // Nested `if`s, not a let chain, which Verus does not support.
    #[allow(clippy::collapsible_if)]
    #[inline(always)]
    fn checks_rule_out(&self, subject: &[U], start: usize, options: &MatchOptions) -> (r: bool)
        requires
            self.lead.words_ok(),
            self.applies(),
        ensures
            r ==> self.rules_out(subject@, start as int) && start <= subject@.len(),
    {
        if options.options & (PARTIAL_HARD | PARTIAL_SOFT) != 0
            || options.limits.heap_limit < crate::defaults::HEAP_LIMIT
        {
            return false;
        }
        // (`subject.get(start..)`.)
        let hay: &[U] = match vm::exec::suffix(subject, start) {
            Some(h) => h,
            None => return false,
        };
        if hay.len() < self.min_length {
            proof {
                assert forall|p: Program<U>, at: int, e: int|
                    #[trigger] self.sound_for(p) && start <= at <= subject@.len() && (self.anchored ==> at
                        == start) implies !#[trigger] matched(&p, subject@, at, e) by {
                    if matched(&p, subject@, at, e) {
                        assert(at + self.min_length <= e <= subject@.len());
                    }
                }
            }
            return true;
        }
        if !self.anchored {
            // An unanchored pattern: no start in the rest of the subject
            // fits the lead, which upstream's attempts there would each
            // find inside the run (its start-of-match scan for the first
            // unit skips some of them; each attempt's match calls are
            // counted from 0, so the default limits cannot trip). Only on a
            // short rest (`LEAD_SCAN_MAX`), where the engine's setup costs
            // more than the scan: on a long one, the engine's own prefilter
            // scans faster, and a lead found late would be scanned twice.
            if self.lead.len > 0 && hay.len() <= LEAD_SCAN_MAX {
                let limits = &options.limits;
                if limits.match_limit >= crate::defaults::MATCH_LIMIT && limits.depth_limit
                    >= crate::defaults::DEPTH_LIMIT {
                    if let Some(bytes) = as_bytes(hay) {
                        let found = self.lead.occurs(bytes);
                        proof {
                            if !found {
                                self.lemma_lead_absent_rules_out(subject@, start as int, hay@, bytes@);
                            }
                        }
                        return !found;
                    }
                }
            }
            return false;
        }
        if let Some(bits) = &self.starts {
            match hay.first() {
                Some(c) => if !in_bitmap_wide(bits, c.value()) {
                    proof {
                        assert(hay@[0] == subject@[start as int]);
                        assert forall|p: Program<U>, at: int, e: int|
                            #[trigger] self.sound_for(p) && start <= at <= subject@.len() && (self.anchored ==> at
                                == start) implies !#[trigger] matched(&p, subject@, at, e) by {
                            if matched(&p, subject@, at, e) {
                                assert(wide_has(*bits, wt_unit(subject@, start as int)));
                            }
                        }
                    }
                    return true;
                },
                None => {
                    proof {
                        assert forall|p: Program<U>, at: int, e: int|
                            #[trigger] self.sound_for(p) && start <= at <= subject@.len() && (self.anchored ==> at
                                == start) implies !#[trigger] matched(&p, subject@, at, e) by {
                            if matched(&p, subject@, at, e) {
                                assert(start < subject@.len());
                            }
                        }
                    }
                    return true;
                },
            }
        }
        if self.lead.len == 0 {
            return false;
        }
        self.lead_rules_out(subject, start, options)
    }

    /// Whether the pattern's leading literal run rules out every match of a
    /// call at `start` ([`Gate::rules_out`]): an anchored, 8-bit pattern
    /// with a checked lead, no partial matching, a heap limit at the build's
    /// default or above, match and depth limits of at least [`LEAD_LIMIT`]
    /// (the defaults when the lead skips a lookbehind, [`Lead::behind`]),
    /// and a subject that does not start with the lead at `start`: the lead
    /// part of [`Gate::rejects`], on its own, for an entry that skips the
    /// rest of the gate. False whenever one of those does not hold.
    ///
    /// Only an `on` gate: a UTF pattern whose calls check their subject
    /// first takes the whole gate ([`Gate::rejects`]).
    #[inline(always)]
    pub(crate) fn rejects_lead(&self, subject: &[U], start: usize, options: &MatchOptions) -> (r: bool)
        requires
            self.lead.words_ok(),
        ensures
            r ==> self.rules_out(subject@, start as int),
    {
        self.on && self.lead_rules_out(subject, start, options)
    }

    /// [`Gate::rejects_lead`] where the checks apply, before a UTF
    /// subject's check.
    // Nested `if`s, not a let chain, which Verus does not support.
    #[allow(clippy::collapsible_if)]
    #[inline(always)]
    fn lead_rules_out(&self, subject: &[U], start: usize, options: &MatchOptions) -> (r: bool)
        requires
            self.lead.words_ok(),
            self.applies(),
        ensures
            r ==> self.rules_out(subject@, start as int),
    {
        let limits = &options.limits;
        if self.lead.len == 0 || !self.anchored || options.options & (PARTIAL_HARD | PARTIAL_SOFT) != 0
            || limits.heap_limit < crate::defaults::HEAP_LIMIT || limits.match_limit < LEAD_LIMIT
            || limits.depth_limit < LEAD_LIMIT {
            return false;
        }
        // A lead that skips a lookbehind holds at the default limits only:
        // upstream's attempt charges each lookbehind a match call and a frame
        // of depth, so a lowered limit can trip inside the run.
        if self.lead.behind && (limits.match_limit < crate::defaults::MATCH_LIMIT || limits.depth_limit
            < crate::defaults::DEPTH_LIMIT) {
            return false;
        }
        // (`subject.get(start..)`.)
        let hay: &[U] = match vm::exec::suffix(subject, start) {
            Some(h) => h,
            None => return false,
        };
        if let Some(bytes) = as_bytes(hay) {
            let fit = self.lead.fits(bytes);
            proof {
                if !fit {
                    self.lemma_lead_rules_out(subject@, start as int, hay@, bytes@);
                }
            }
            return !fit;
        }
        false
    }

    /// A subject whose rest from `start` (`hay`, as `bytes`) fits the lead
    /// at no position has no match an attempt at any start from `start`
    /// reports.
    proof fn lemma_lead_absent_rules_out(&self, s: Seq<U>, start: int, hay: Seq<U>, bytes: Seq<u8>)
        requires
            0 <= start <= s.len(),
            hay == s.subrange(start, s.len() as int),
            bytes.len() == hay.len(),
            forall|i: int| 0 <= i < hay.len() ==> bytes[i] as u32 == #[trigger] hay[i].spec_value(),
            self.applies(),
            0 < self.lead.len,
            forall|q: int| 0 <= q <= bytes.len() ==> !#[trigger] self.lead.spec_fits(bytes.subrange(q, bytes.len() as int)),
        ensures
            self.rules_out(s, start),
    {
        let lead = self.lead.units@.subrange(0, self.lead.len as int);
        assert forall|p: Program<U>, at: int, e: int|
            #[trigger] self.sound_for(p) && start <= at <= s.len() && (self.anchored ==> at == start) implies !#[trigger] matched(
                &p,
                s,
                at,
                e,
            ) by {
            if matched(&p, s, at, e) {
                let q = at - start;
                let rest = bytes.subrange(q, bytes.len() as int);
                assert(at + lead.len() <= s.len());
                assert forall|i: int| 0 <= i < self.lead.len && i < LEAD_MAX implies #[trigger] self.lead.spec_fits_at(rest, i) by {
                    assert(lead[i] == self.lead.units@[i]);
                    assert(pair_has(lead[i], wt_unit(s, at + i)));
                    assert(hay[q + i] == s[at + i]);
                    assert(rest[i] == bytes[q + i]);
                }
                assert(self.lead.spec_fits(rest));
                assert(!self.lead.spec_fits(bytes.subrange(q, bytes.len() as int)));
            }
        }
    }

    /// A subject whose rest from `start` (`hay`, as `bytes`) does not fit
    /// the lead has no match an anchored attempt at `start` reports.
    proof fn lemma_lead_rules_out(&self, s: Seq<U>, start: int, hay: Seq<U>, bytes: Seq<u8>)
        requires
            self.anchored,
            0 <= start <= s.len(),
            hay == s.subrange(start, s.len() as int),
            bytes.len() == hay.len(),
            forall|i: int| 0 <= i < hay.len() ==> bytes[i] as u32 == #[trigger] hay[i].spec_value(),
            self.applies(),
            !self.lead.spec_fits(bytes),
        ensures
            self.rules_out(s, start),
    {
        let lead = self.lead.units@.subrange(0, self.lead.len as int);
        let i = choose|i: int| !(0 <= i < self.lead.len && i < LEAD_MAX ==> #[trigger] self.lead.spec_fits_at(bytes, i));
        assert forall|p: Program<U>, at: int, e: int|
            #[trigger] self.sound_for(p) && start <= at <= s.len() && (self.anchored ==> at == start) implies !#[trigger] matched(
                &p,
                s,
                at,
                e,
            ) by {
            if matched(&p, s, at, e) && self.applies() {
                assert(at + lead.len() <= s.len());
                assert(lead[i] == self.lead.units@[i]);
                assert(pair_has(lead[i], wt_unit(s, at + i)));
                assert(hay[i] == s[start + i]);
            }
        }
    }
}

impl<U> Default for Gate<U> {
    fn default() -> Gate<U> {
        Gate {
            on: false,
            min_length: 0,
            anchored: false,
            starts: None,
            _unit: core::marker::PhantomData,
            lead: Lead::empty(),
            req: None,
            req_anchored: false,
            utf_check: None,
            req_utf_check: None,
        }
    }
}

/// The most leading units a [`Lead`] holds.
pub(crate) const LEAD_MAX: usize = 32;

/// The lead's 8-position chunks ([`Lead::fits`] compares one per word).
pub(crate) const LEAD_CHUNKS: usize = LEAD_MAX / 8;

/// Byte `j` of the little-endian word `w`.
pub(crate) open spec fn byte_of(w: u64, j: int) -> u64 {
    (w >> ((8 * j) as u64)) & 0xff
}

/// A word's mask and wanted bytes encode lead position `pair` (when
/// `inlead`): an exact unit (mask 0, the unit), a pair that differs only in
/// bit 5 (mask 0x20, the unit with bit 5 set), or, past the lead, a byte
/// every unit matches (0xff, 0xff).
pub(crate) open spec fn encodes(pair: (u8, u8), inlead: bool, mb: u64, vb: u64) -> bool {
    if inlead {
        ||| (mb == 0 && vb == pair.0 as u64 && pair.0 == pair.1)
        ||| (mb == 0x20 && pair.0 ^ pair.1 == 0x20u8 && vb == (pair.0 | 0x20u8) as u64)
    } else {
        mb == 0xff && vb == 0xff
    }
}

/// `r` is `b0..b7`, little-endian: one argument per byte, each with its
/// own postcondition.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn pack8(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8) -> (r: u64)
    ensures
        byte_of(r, 0) == b0 as u64,
        byte_of(r, 1) == b1 as u64,
        byte_of(r, 2) == b2 as u64,
        byte_of(r, 3) == b3 as u64,
        byte_of(r, 4) == b4 as u64,
        byte_of(r, 5) == b5 as u64,
        byte_of(r, 6) == b6 as u64,
        byte_of(r, 7) == b7 as u64,
{
    let (c0, c1, c2, c3, c4, c5, c6, c7) = (b0 as u64, b1 as u64, b2 as u64, b3 as u64, b4 as u64, b5 as u64, b6 as u64, b7 as u64);
    let r = c0 | (c1 << 8u64) | (c2 << 16u64) | (c3 << 24u64) | (c4 << 32u64) | (c5 << 40u64) | (c6 << 48u64) | (c7 << 56u64);
    proof {
        assert(
            (r >> 0u64) & 0xff == c0 && (r >> 8u64) & 0xff == c1 && (r >> 16u64) & 0xff == c2 && (r >> 24u64) & 0xff == c3
                && (r >> 32u64) & 0xff == c4 && (r >> 40u64) & 0xff == c5 && (r >> 48u64) & 0xff == c6 && (r >> 56u64) & 0xff == c7
        ) by (bit_vector)
            requires
                c0 < 256 && c1 < 256 && c2 < 256 && c3 < 256 && c4 < 256 && c5 < 256 && c6 < 256 && c7 < 256,
                r == c0 | (c1 << 8u64) | (c2 << 16u64) | (c3 << 24u64) | (c4 << 32u64) | (c5 << 40u64) | (c6 << 48u64) | (c7 << 56u64),
        ;
    }
    r
}

/// [`word_at`] as one load: `u64::from_le_bytes` of the 8 units, which the
/// lead check runs on every anchored call.
///
/// Trusted (verus/theorems/SO1.md, S-so1-1): `from_le_bytes`, which Verus
/// does not specify; the unit test `word_le_is_word_at` holds it to the
/// verified [`word_at`].
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn word_le(hay: &[u8], at: usize) -> (r: u64)
    requires
        at + 8 <= hay@.len(),
    ensures
        forall|j: int| 0 <= j < 8 ==> #[trigger] byte_of(r, j) == hay@[at + j] as u64,
{
    let mut b = [0u8; 8];
    b.copy_from_slice(&hay[at..at + 8]);
    u64::from_le_bytes(b)
}

/// `(w | m) == v` exactly when it holds byte by byte.
proof fn lemma_word_bytes(w: u64, m: u64, v: u64)
    ensures
        ((w | m) == v) == (forall|j: int| 0 <= j < 8 ==> (#[trigger] byte_of(w, j) | byte_of(m, j)) == byte_of(v, j)),
{
    assert(((w | m) == v) == (
        ((w >> 0u64) & 0xff | (m >> 0u64) & 0xff) == (v >> 0u64) & 0xff
        && ((w >> 8u64) & 0xff | (m >> 8u64) & 0xff) == (v >> 8u64) & 0xff
        && ((w >> 16u64) & 0xff | (m >> 16u64) & 0xff) == (v >> 16u64) & 0xff
        && ((w >> 24u64) & 0xff | (m >> 24u64) & 0xff) == (v >> 24u64) & 0xff
        && ((w >> 32u64) & 0xff | (m >> 32u64) & 0xff) == (v >> 32u64) & 0xff
        && ((w >> 40u64) & 0xff | (m >> 40u64) & 0xff) == (v >> 40u64) & 0xff
        && ((w >> 48u64) & 0xff | (m >> 48u64) & 0xff) == (v >> 48u64) & 0xff
        && ((w >> 56u64) & 0xff | (m >> 56u64) & 0xff) == (v >> 56u64) & 0xff
    )) by (bit_vector);
    let all = forall|j: int| 0 <= j < 8 ==> (#[trigger] byte_of(w, j) | byte_of(m, j)) == byte_of(v, j);
    if (w | m) == v {
        assert forall|j: int| 0 <= j < 8 implies (#[trigger] byte_of(w, j) | byte_of(m, j)) == byte_of(v, j) by {
            if j == 0 {} else if j == 1 {} else if j == 2 {} else if j == 3 {} else if j == 4 {} else if j == 5 {} else if j == 6 {} else {}
        }
    }
    if all {
        assert((byte_of(w, 0) | byte_of(m, 0)) == byte_of(v, 0));
        assert((byte_of(w, 1) | byte_of(m, 1)) == byte_of(v, 1));
        assert((byte_of(w, 2) | byte_of(m, 2)) == byte_of(v, 2));
        assert((byte_of(w, 3) | byte_of(m, 3)) == byte_of(v, 3));
        assert((byte_of(w, 4) | byte_of(m, 4)) == byte_of(v, 4));
        assert((byte_of(w, 5) | byte_of(m, 5)) == byte_of(v, 5));
        assert((byte_of(w, 6) | byte_of(m, 6)) == byte_of(v, 6));
        assert((byte_of(w, 7) | byte_of(m, 7)) == byte_of(v, 7));
    }
}

/// A byte's masked compare is its lead position's test.
proof fn lemma_byte_test(pair: (u8, u8), inlead: bool, mb: u64, vb: u64, x: u8)
    requires
        encodes(pair, inlead, mb, vb),
    ensures
        ((x as u64 | mb) == vb) == (inlead ==> pair_has(pair, x as u32)),
{
    let (a, b, c) = (pair.0, pair.1, x);
    if inlead {
        if mb == 0 {
            assert((c as u64 | 0u64) == c as u64) by (bit_vector);
        } else {
            assert(((c as u64 | 0x20u64) == (a | 0x20u8) as u64) == (c == a || c == b)) by (bit_vector)
                requires
                    a ^ b == 0x20u8,
            ;
        }
    } else {
        assert((c as u64 | 0xffu64) == 0xffu64) by (bit_vector);
    }
}

/// The match limit and depth limit an anchored attempt that fails inside
/// the lead uses in libpcre2 10.49: the first match call and the one for
/// the pattern's branch, with nothing to backtrack into. `^/api/v1/users/`
/// at `/api/v1/orders/12` trips both limits at 1 and neither at 2, as do
/// a 16-unit and a caseless lead. A call whose limits are at least this
/// gets upstream's no match from the gate.
pub(crate) const LEAD_LIMIT: u32 = 2;

/// The longest rest of a subject the gate scans for an unanchored
/// pattern's lead ([`Gate::rejects`]). GNU grep -P matches a line per
/// call, about 40 bytes on a source tree; git grep -P matches a whole
/// file, where `memchr` for a frequent first unit is slower than the
/// engine's prefilter.
pub(crate) const LEAD_SCAN_MAX: usize = 256;

/// The units every match of a pattern starts with, one position at a
/// time: at each of the first `len` positions, the unit is `a` or `b`
/// (the same unit when only one is possible, the two cases of a letter
/// when it is caseless). It is the pattern's leading literal run
/// (`engine::lead_of`): literal and caseless-literal items at the head of
/// the pattern, with nothing before or among them but zero-width anchors.
/// Nothing in the run can backtrack, so an attempt at a subject that does
/// not fit it fails inside the run with no backtracking, within
/// [`LEAD_LIMIT`] match calls and depth, which the gate requires per call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
// In this order: what a short lead's check reads comes first (#1290).
#[repr(C)]
pub(crate) struct Lead {
    pub(crate) len: usize,
    /// The chunk is compared a word at a time; otherwise a unit at a time.
    pub(crate) wide: [bool; LEAD_CHUNKS],
    /// The run skips a lookbehind (`engine::lead_of`), whose attempt
    /// upstream charges match calls and depth of its own, so the gate
    /// holds only at the default limits ([`Gate::rejects_lead`]).
    pub(crate) behind: bool,
    /// Per chunk of 8 positions, when `wide`: the bytes a subject word,
    /// or-ed with `mask`, must equal ([`Lead::seal`], [`encodes`]).
    pub(crate) want: [u64; LEAD_CHUNKS],
    pub(crate) mask: [u64; LEAD_CHUNKS],
    pub(crate) units: [(u8, u8); LEAD_MAX],
    /// The position [`Lead::occurs`] searches for with `memchr`: the one
    /// whose units are least common in text ([`rare_position`]), so fewer
    /// candidates reach the compare. Below `len` and [`LEAD_MAX`] once
    /// sealed; `occurs` takes position 0 otherwise.
    pub(crate) rare: usize,
}

impl Lead {
    /// No leading units.
    pub(crate) fn empty() -> (r: Lead)
        ensures
            r.len == 0,
            r.words_ok(),
            forall|i: int| 0 <= i < LEAD_MAX ==> #[trigger] r.units@[i] == (0u8, 0u8),
            forall|i: int| 0 <= i < LEAD_CHUNKS ==> #[trigger] r.want@[i] == 0,
            forall|i: int| 0 <= i < LEAD_CHUNKS ==> #[trigger] r.mask@[i] == 0,
            forall|i: int| 0 <= i < LEAD_CHUNKS ==> !(#[trigger] r.wide@[i]),
            !r.behind,
            r.rare == 0,
    {
        Lead { len: 0, units: [(0, 0); LEAD_MAX], want: [0; LEAD_CHUNKS], mask: [0; LEAD_CHUNKS], wide: [false; LEAD_CHUNKS], behind: false, rare: 0 }
    }

    /// Each chunk compared a word at a time encodes its positions.
    pub(crate) open spec fn words_ok(&self) -> bool {
        forall|k: int, j: int|
            0 <= k < LEAD_CHUNKS && 0 <= j < 8 && self.wide@[k] ==> encodes(
                self.units@[8 * k + j],
                8 * k + j < self.len,
                byte_of(self.mask@[k], j),
                #[trigger] byte_of(self.want@[k], j),
            )
    }

    /// The lead with each chunk that can be compared a word at a time
    /// encoded: every position an exact unit or a pair that differs only
    /// in bit 5.
    pub(crate) fn seal(self) -> (r: Lead)
        ensures
            r.len == self.len,
            r.units == self.units,
            r.words_ok(),
    {
        let mut out = Lead { len: self.len, units: self.units, want: [0; LEAD_CHUNKS], mask: [0; LEAD_CHUNKS], wide: [false; LEAD_CHUNKS], behind: self.behind, rare: 0 };
        out.rare = rare_position(&self.units, self.len);
        let mut k: usize = 0;
        while k < LEAD_CHUNKS
            invariant
                k <= LEAD_CHUNKS,
                out.len == self.len,
                out.units == self.units,
                out.words_ok(),
                forall|q: int| k <= q < LEAD_CHUNKS ==> !(#[trigger] out.wide@[q]),
            decreases LEAD_CHUNKS - k,
        {
            let mut mb = [0u8; 8];
            let mut vb = [0u8; 8];
            let mut ok = true;
            let mut j: usize = 0;
            while j < 8
                invariant
                    j <= 8,
                    k < LEAD_CHUNKS,
                    ok ==> forall|q: int| 0 <= q < j ==> encodes(
                        self.units@[8 * k + q],
                        8 * k + q < self.len,
                        #[trigger] mb@[q] as u64,
                        vb@[q] as u64,
                    ),
                decreases 8 - j,
            {
                let p = 8 * k + j;
                if p >= self.len {
                    mb[j] = 0xff;
                    vb[j] = 0xff;
                } else {
                    let (a, b) = self.units[p];
                    if a == b {
                        mb[j] = 0;
                        vb[j] = a;
                    } else if a ^ b == 0x20 {
                        mb[j] = 0x20;
                        vb[j] = a | 0x20;
                    } else {
                        ok = false;
                    }
                }
                j += 1;
            }
            if ok {
                let m = pack8(mb[0], mb[1], mb[2], mb[3], mb[4], mb[5], mb[6], mb[7]);
                let v = pack8(vb[0], vb[1], vb[2], vb[3], vb[4], vb[5], vb[6], vb[7]);
                let ghost before = out;
                out.mask[k] = m;
                out.want[k] = v;
                out.wide[k] = true;
                proof {
                    assert forall|kk: int, jj: int|
                        0 <= kk < LEAD_CHUNKS && 0 <= jj < 8 && out.wide@[kk] implies encodes(
                            out.units@[8 * kk + jj],
                            8 * kk + jj < out.len,
                            byte_of(out.mask@[kk], jj),
                            #[trigger] byte_of(out.want@[kk], jj),
                        ) by {
                        if kk == k {
                            assert(byte_of(m, jj) == mb@[jj] as u64);
                            assert(byte_of(v, jj) == vb@[jj] as u64);
                        } else {
                            assert(before.wide@[kk]);
                            assert(out.want@[kk] == before.want@[kk]);
                        }
                    }
                }
            }
            k += 1;
        }
        out
    }

    /// `l1` is `l0` with a position that allows `a` or `b` appended.
    pub(crate) open spec fn pushed(l0: Lead, l1: Lead, a: u8, b: u8) -> bool {
        &&& l1.len == l0.len + 1
        &&& l1.units@ == l0.units@.update(l0.len as int, (a, b))
        &&& forall|i: int| 0 <= i < LEAD_CHUNKS ==> !(#[trigger] l1.wide@[i])
        &&& l1.want == l0.want
        &&& l1.mask == l0.mask
        &&& l1.behind == l0.behind
        &&& l1.rare == l0.rare
    }

    /// Appends a position that allows `a` or `b`; false when the lead is
    /// full.
    pub(crate) fn push(&mut self, a: u8, b: u8) -> (r: bool)
        ensures
            r == (old(self).len < LEAD_MAX),
            !r ==> *final(self) == *old(self),
            r ==> Lead::pushed(*old(self), *final(self), a, b),
    {
        if self.len >= LEAD_MAX {
            return false;
        }
        self.units[self.len] = (a, b);
        self.len += 1;
        self.wide = [false; LEAD_CHUNKS];
        true
    }

    /// `hay` starts with units the lead allows (at its first [`LEAD_MAX`]
    /// positions).
    pub(crate) open spec fn spec_fits(&self, hay: Seq<u8>) -> bool {
        forall|i: int| 0 <= i < self.len && i < LEAD_MAX ==> #[trigger] self.spec_fits_at(hay, i)
    }

    /// Unit `i` of `hay` is one the lead allows at position `i`.
    pub(crate) open spec fn spec_fits_at(&self, hay: Seq<u8>, i: int) -> bool {
        i < hay.len() && pair_has(self.units@[i], hay[i] as u32)
    }

    /// The lead's positions, `len` of them.
    fn prefix(&self) -> (r: &[(u8, u8)])
        requires
            self.len <= LEAD_MAX,
        ensures
            r@ == self.units@.subrange(0, self.len as int),
    {
        vstd::slice::slice_subrange(self.units.as_slice(), 0, self.len)
    }

    /// [`Lead::fits`] out of line, for [`Lead::occurs`]. Inlined there,
    /// the unrolled compare of all 32 positions loads the lead's units in
    /// occurs' prologue, about 90 instructions on every call, where most
    /// calls find no candidate to compare.
    #[inline(never)]
    fn fits_at_candidate(&self, hay: &[u8]) -> (r: bool)
        requires
            self.words_ok(),
        ensures
            r == self.spec_fits(hay@),
    {
        self.fits(hay)
    }

    /// Whether `hay` starts with units the lead allows: a chunk of 8
    /// positions encoded in words ([`Lead::seal`]) with one compare when
    /// the subject has its 8 units, the rest a unit at a time.
    #[inline(always)]
    fn fits(&self, hay: &[u8]) -> (r: bool)
        requires
            self.words_ok(),
        ensures
            r == self.spec_fits(hay@),
    {
        let n = if self.len < LEAD_MAX {
            self.len
        } else {
            LEAD_MAX
        };
        let mut k: usize = 0;
        while k < LEAD_CHUNKS && 8 * k < n
            invariant
                k <= LEAD_CHUNKS,
                n <= LEAD_MAX,
                n == self.len || n == LEAD_MAX,
                n <= self.len,
                self.words_ok(),
                forall|p: int| 0 <= p < 8 * k && p < n ==> #[trigger] self.spec_fits_at(hay@, p),
            decreases LEAD_CHUNKS - k,
        {
            let i = 8 * k;
            if self.wide[k] && hay.len() >= i + 8 {
                let w = word_le(hay, i);
                let m = self.mask[k];
                let v = self.want[k];
                proof {
                    lemma_word_bytes(w, m, v);
                    assert forall|j: int| 0 <= j < 8 implies ((#[trigger] byte_of(w, j) | byte_of(m, j)) == byte_of(v, j)) == (8 * k + j < self.len ==> self.spec_fits_at(hay@, i + j)) by {
                        assert(encodes(self.units@[8 * k + j], 8 * k + j < self.len, byte_of(self.mask@[k as int], j), byte_of(self.want@[k as int], j)));
                        lemma_byte_test(self.units@[8 * k + j], 8 * k + j < self.len, byte_of(m, j), byte_of(v, j), hay@[i + j]);
                    }
                }
                if (w | m) != v {
                    proof {
                        let j = choose|j: int| 0 <= j < 8 && !((byte_of(w, j) | byte_of(m, j)) == byte_of(v, j));
                        assert(!self.spec_fits_at(hay@, i + j));
                    }
                    return false;
                }
                proof {
                    assert forall|p: int| 0 <= p < 8 * (k + 1) && p < n implies #[trigger] self.spec_fits_at(hay@, p) by {
                        if p >= i {
                            let j = p - i;
                            assert((byte_of(w, j) | byte_of(m, j)) == byte_of(v, j));
                        }
                    }
                }
            } else {
                let mut p = i;
                while p < i + 8 && p < n
                    invariant
                        k < LEAD_CHUNKS,
                        i == 8 * k,
                        i <= p,
                        n <= LEAD_MAX,
                        n <= self.len,
                        forall|q: int| 0 <= q < p && q < n ==> #[trigger] self.spec_fits_at(hay@, q),
                    decreases i + 8 - p,
                {
                    let (a, b) = self.units[p];
                    match hay.get(p) {
                        Some(&c) => if c != a && c != b {
                            proof {
                                assert(!self.spec_fits_at(hay@, p as int));
                            }
                            return false;
                        },
                        None => {
                            proof {
                                assert(!self.spec_fits_at(hay@, p as int));
                            }
                            return false;
                        },
                    }
                    p += 1;
                }
            }
            k += 1;
        }
        proof {
            assert forall|j: int| 0 <= j < self.len && j < LEAD_MAX implies #[trigger] self.spec_fits_at(hay@, j) by {
                assert(j < n);
                assert(j < 8 * k);
            }
        }
        true
    }

    /// Whether some position of `hay` starts units the lead allows: a
    /// `memchr` for the units of its rare position ([`Lead::rare`]), then a
    /// fit at the start each one found places.
    pub(crate) fn occurs(&self, hay: &[u8]) -> (r: bool)
        requires
            0 < self.len,
            self.words_ok(),
        ensures
            !r ==> forall|q: int| 0 <= q <= hay@.len() ==> !#[trigger] self.spec_fits(hay@.subrange(q, hay@.len() as int)),
    {
        let n = if self.len < LEAD_MAX {
            self.len
        } else {
            LEAD_MAX
        };
        let r = if self.rare < n {
            self.rare
        } else {
            0
        };
        let (a, b) = self.units[r];
        let mut pos: usize = 0;
        while pos < hay.len() && r < hay.len() - pos
            invariant
                0 < self.len,
                self.words_ok(),
                r < self.len,
                r < LEAD_MAX,
                pos <= hay@.len(),
                (a, b) == self.units@[r as int],
                forall|q: int| 0 <= q < pos ==> !#[trigger] self.spec_fits(hay@.subrange(q, hay@.len() as int)),
            decreases hay@.len() - pos,
        {
            // The unit a start at `q` places at the rare position is
            // `hay[q + r]`: the search runs from `pos + r`.
            let rest = vstd::slice::slice_subrange(hay, pos + r, hay.len());
            let found = if a == b {
                memchr1(a, rest)
            } else {
                memchr2(a, b, rest)
            };
            let j = match found {
                Some(j) => j,
                None => {
                    proof {
                        assert forall|q: int| 0 <= q <= hay@.len() implies !#[trigger] self.spec_fits(
                            hay@.subrange(q, hay@.len() as int),
                        ) by {
                            if q >= pos {
                                let sub = hay@.subrange(q, hay@.len() as int);
                                if q + r < hay@.len() {
                                    assert(rest@[q - pos] == sub[r as int]);
                                }
                                assert(!self.spec_fits_at(sub, r as int));
                            }
                        }
                    }
                    return false;
                },
            };
            let at = pos + j;
            proof {
                assert forall|q: int| 0 <= q < at implies !#[trigger] self.spec_fits(hay@.subrange(q, hay@.len() as int)) by {
                    if q >= pos {
                        let sub = hay@.subrange(q, hay@.len() as int);
                        assert(rest@[q - pos] == sub[r as int]);
                        assert(!self.spec_fits_at(sub, r as int));
                    }
                }
            }
            let tail = vstd::slice::slice_subrange(hay, at, hay.len());
            if self.fits_at_candidate(tail) {
                return true;
            }
            pos = at + 1;
        }
        proof {
            assert forall|q: int| 0 <= q <= hay@.len() implies !#[trigger] self.spec_fits(hay@.subrange(q, hay@.len() as int)) by {
                if q >= pos {
                    assert(!self.spec_fits_at(hay@.subrange(q, hay@.len() as int), r as int));
                }
            }
        }
        false
    }
}

/// Whether `\b`'s skip is off: never in a shipped build. A test build's
/// switch, `without_boundary_skip`, turns it off on its thread.
// `black_box`: folded to a constant, LLVM 22 allocates `run_inner`'s
// per-match path worse (+39 instructions a match on find, box keep-spillp1).
#[cfg(not(any(test, feature = "test-util")))]
#[inline(always)]
fn boundary_off() -> bool {
    core::hint::black_box(false)
}

impl<'p> Boundary<'p> {
    /// The boundary skip of a program that starts with `\b` or `\B`, where
    /// the loop may decide its failures: a quiet pattern, no partial
    /// matching, neither anchored nor `FIRSTLINE`, and no memoization.
    fn new<U: CodeUnit>(
        prog: &'p VerifiedProgram<U>,
        quiet: bool,
        partial: PartialMode,
        anchored_or_firstline: bool,
    ) -> Option<Boundary<'p>> {
        let p = prog.as_program();
        if p.insts.is_empty() {
            return None;
        }
        let negated = match p.insts[0] {
            vm::Inst::WordBoundary { negated } => negated,
            _ => return None,
        };
        if quiet && !boundary_off() && partial == PartialMode::Off && !anchored_or_firstline
            && prog.memo_plan().points() == 0 {
            Some(Boundary { negated, utf: p.utf, tables: &p.tables })
        } else {
            None
        }
    }
}

/// What [`run_traced`] calls with the start of each attempt.
pub(crate) trait Trace {
    /// An attempt starts at `at`.
    fn at(&mut self, at: usize);
}

/// The lower of a limit and the pattern's own, if it sets one.
#[inline(always)]
pub(crate) fn lowest(a: u32, b: Option<u32>) -> (r: u32)
    ensures
        r <= a,
        b matches Some(l) ==> r <= l,
        r == a || b == Some(r),
{
    match b {
        Some(b) => if b < a {
            b
        } else {
            a
        },
        None => a,
    }
}

/// The larger of two positions.
#[inline(always)]
fn max_pos(a: usize, b: usize) -> (r: usize)
    ensures
        r == if a > b {
            a
        } else {
            b
        },
{
    if a > b {
        a
    } else {
        b
    }
}

/// `h` borrowed again, for one attempt.
#[inline(always)]
fn reborrow<'a, U>(h: &'a mut Option<&mut dyn CalloutHandler<U>>) -> (r: Option<&'a mut dyn CalloutHandler<U>>)
    ensures
        r is Some == (*old(h)) is Some,
        (*final(h)) is Some == (*old(h)) is Some,
{
    match h {
        Some(c) => Some(&mut **c),
        None => None,
    }
}

/// Runs `pcre2_match`: the argument and UTF checks, then attempts at each
/// permitted start position until one matches.
///
/// On a match, pairs `0..=capture_count` that fit in `ovector` are written
/// (`PCRE2_UNSET` for unset groups; a `\K` in a lookaround can make a
/// pair's start greater than its end, which is reported as it is) and the
/// rest of `ovector` is untouched. On a partial match only pair 0 is
/// written, if it fits. Nothing is written otherwise. Every pair written
/// is unset or inside the subject (OV1, DR1).
///
/// Errors carry the code and, for UTF errors, the offset of the bad
/// character (what `pcre2_get_startchar` reports afterwards).
pub fn run<U: CodeUnit>(
    pattern: &Pattern<'_, U>,
    subject: &[U],
    start_offset: usize,
    options: &MatchOptions,
    state: &mut MatchState,
    ovector: &mut [usize],
    callout: Option<&mut dyn CalloutHandler<U>>,
) -> (r: Result<MatchReport, MatchError>)
    ensures
        ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    run_with_trace(pattern, subject, start_offset, options, state, ovector, callout, None)
}

/// [`run_traced`] with the trace as a [`Trace`], if any.
#[allow(clippy::too_many_arguments)]
fn run_with_trace<U: CodeUnit>(
    pattern: &Pattern<'_, U>,
    subject: &[U],
    start_offset: usize,
    options: &MatchOptions,
    state: &mut MatchState,
    ovector: &mut [usize],
    callout: Option<&mut dyn CalloutHandler<U>>,
    trace: Option<&mut dyn Trace>,
) -> (r: Result<MatchReport, MatchError>)
    ensures
        ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    let start_opt = StartOpt::new(&pattern.facts, pattern.program);
    match run_inner(
        pattern,
        None,
        &start_opt,
        FirstEnd::Checked,
        false,
        false,
        subject,
        start_offset,
        options,
        state,
        ovector,
        callout,
        trace,
    ) {
        Ran::Done(r) => r,
        // Unreachable: only a lazy search finds the end.
        Ran::Again(_) => Err(MatchError { code: INTERNAL, offset: 0 }),
    }
}

/// [`run`] with the code object's literal prefilter, which the search uses
/// where it is unobservable (the module comment), and its start-of-match
/// facts (`start_opt`, [`StartOpt::new`] of `pattern`, made once per code
/// object, #251). A `MATCH_INVALID_UTF` subject's first fragment ends where
/// the search finds it ([`Horizon`], #271): nothing here calls back into
/// the caller, so a search run again once its end is known is
/// unobservable.
/// `quiet`: the pattern has no callout points and no verbs, so the loop
/// may decide the failures of a leading `\b` itself ([`Boundary`]).
/// `window`: the call is a TIER window call (`engine::wait_on_vm`), whose
/// match limit counts the call's match calls rather than each attempt's,
/// so that it bounds the call (TI1).
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_with_prefilter<U: CodeUnit>(
    pattern: &Pattern<'_, U>,
    prefilter: Option<&Prefilter>,
    start_opt: &StartOpt<U>,
    quiet: bool,
    window: bool,
    subject: &[U],
    start_offset: usize,
    options: &MatchOptions,
    state: &mut MatchState,
    ovector: &mut [usize],
    callout: Option<&mut dyn CalloutHandler<U>>,
) -> (r: Result<MatchReport, MatchError>)
    ensures
        ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Err(e) && limit_error(e.code) ==> final(ovector)@ == old(ovector)@,
        r matches Ok(m) ==> (m.status == MatchStatus::Matched && wt_prog(&pattern.program.program())
            && options.options & PARTIAL_HARD == 0 ==> exists|e: int|
            #[trigger] matched(&pattern.program.program(), subject@, m.startchar as int, e)),
{
    let lazy = run_inner(
        pattern,
        prefilter,
        start_opt,
        FirstEnd::Lazy,
        quiet,
        window,
        subject,
        start_offset,
        options,
        state,
        ovector,
        callout,
        None,
    );
    match lazy {
        Ran::Done(r) => r,
        // The search found the first fragment's end: the call again, with
        // it (only a call without callouts gets here).
        Ran::Again(end) => {
            match run_inner(
                pattern,
                prefilter,
                start_opt,
                FirstEnd::Known(end),
                quiet,
                window,
                subject,
                start_offset,
                options,
                state,
                ovector,
                None,
                None,
            ) {
                Ran::Done(r) => r,
                // Unreachable: a search with a known end does not look for it.
                Ran::Again(_) => Err(MatchError { code: INTERNAL, offset: 0 }),
            }
        },
    }
}

/// What [`run_inner`] did: the call's result, or, for a
/// [`FirstEnd::Lazy`] search only, the first fragment's end it found
/// within what it read, with which the call runs again (#271). A separate
/// case, not an error code: a callout's error is any negative `int`, and
/// the call returns it as it is.
enum Ran {
    Done(Result<MatchReport, MatchError>),
    Again(usize),
}

/// One VM attempt of a match call ([`run_inner`]): the program, the
/// search's state between attempts (the budget and the match state) and,
/// while the first fragment's end is unknown (#271), what that search
/// needs between attempts.
#[verifier::reject_recursive_types(U)]
struct VmAttempt<'a, 's, 'c, 't, U> {
    prog: &'a VerifiedProgram<U>,
    search: &'a Search<'s, U>,
    state: &'a mut MatchState,
    budget: Budget,
    /// A TIER window call (`engine::wait_on_vm`): the match limit counts the
    /// call's match calls, not each attempt's, so it bounds the call.
    per_call: bool,
    callout: Option<&'c mut dyn CalloutHandler<U>>,
    trace: Option<&'t mut dyn Trace>,
    /// The first fragment's end is unknown (`horizon` is `Some`).
    lazy: bool,
    horizon: Option<Horizon>,
    /// Where an attempt found the first fragment's end.
    restart: Option<usize>,
    /// Where the start-of-match scan last found the required code unit.
    req_seen: Option<usize>,
    /// How far the attempts so far read, which the next one, or the end of
    /// the search, validates first.
    read: usize,
    /// Where the first fragment starts, which the horizon validates from.
    // Ghost: only the proofs read it.
    #[allow(dead_code)]
    origin: Ghost<int>,
    /// The furthest position an attempt started at (LZ1).
    #[allow(dead_code)]
    seen: Ghost<int>,
    /// The start positions attempted so far ([`Attempt::tried`]).
    tried: Ghost<Set<int>>,
    /// The budget the last search in one go was handed ([`Attempt::ranged`]).
    #[allow(dead_code)]
    range_budget: Ghost<Budget>,
    /// The work of the attempts so far ([`Attempt::tally`], WB3).
    #[allow(dead_code)]
    spent: Ghost<WorkTally>,
    /// No attempt so far ended in an error or ran with partial matching,
    /// so the Regional_Indicator cache is sound ([`Attempt::cv_ready`],
    /// #1720); and the program has no callout point or the call no
    /// callout function (`vm::exec::co_ready`, VS-callout).
    #[allow(dead_code)]
    ri_ok: Ghost<bool>,
}

impl<U: CodeUnit> Attempt<U> for VmAttempt<'_, '_, '_, '_, U> {
    /// Besides the bounds: while the first fragment's end is unknown, what
    /// the horizon knows is exact, the end an attempt found is the
    /// fragment's, and every attempt so far started inside what the
    /// horizon validated, or the subject is valid to its end (LZ1).
    closed spec fn inv(&self, subject: Seq<U>) -> bool {
        let len = subject.len() as int;
        &&& self.search.subject@.len() == len
        &&& self.state.runs.starts_call() || self.state.runs.holds(
            vm::exec::run_prop(&self.prog.program(), self.prog.runs(), subject),
        )
        &&& self.horizon matches Some(h) ==> h.within(len)
        &&& self.restart matches Some(b) ==> b <= len
        &&& self.lazy <==> self.horizon is Some
        // A lazy search is one under `PCRE2_MATCH_INVALID_UTF` (`first_fragment`'s
        // premise): the native search's cut answers (`ranged`) are asked of it.
        &&& self.lazy ==> self.prog.program().utf && crate::linear::native::btutf::lazy_cut(self.prog.program())
        &&& self.restart is Some ==> self.horizon is Some
        &&& self.horizon matches Some(h) ==> h.exact(self.search.subject@, self.origin@)
        &&& self.restart matches Some(b) ==> b == frag_end(
            self.search.subject@,
            self.origin@,
        )
        &&& self.restart is None ==> (self.horizon matches Some(h) ==> (self.seen@ < h.valid_to
            || h.valid_to == len))
        // #1720: the match call's Regional_Indicator cache is sound.
        &&& vm::spec::specified_cv(self.prog.program()) && self.prog.spec_plan().spec_points() == 0 && self.ri_ok@
            ==> vm::exec::ri_ready(&*self.state, self.prog.program(), subject)
        // VS-mark-b, part 2h: and for a program the run with marks admits.
        &&& vm::spec::specified_cm(self.prog.program()) && self.prog.spec_plan().spec_points() == 0 && self.ri_ok@
            ==> vm::exec::ri_ready(&*self.state, self.prog.program(), subject)
        // VS-callout: the state model's answer for a program with a
        // callout point is carried only with no callout function.
        &&& self.ri_ok@ ==> vm::exec::co_ready(self.prog.program(), self.callout is Some)
    }

    closed spec fn cv_ready(&self) -> bool {
        self.ri_ok@
    }

    /// For a program `specified_cv` admits with no memo points, partial
    /// matching off, `exec_attempt`'s guarantee from a sound cache
    /// (`attempt_ran_cv`). `ri_ok` holds only with no callout function
    /// where the program has a callout point (`vm::exec::co_ready`,
    /// VS-callout).
    closed spec fn ran_cv(&self, input: Input<'_, U>, bounds: Bounds, o: Outcome, slots: Seq<Option<usize>>) -> bool {
        vm::spec::specified_cv(self.prog.program()) && self.prog.spec_plan().spec_points() == 0 && bounds.partial
            == PartialMode::Off && self.ri_ok@ ==> (!(o is Error) ==> vm::exec::attempt_ran_cv(
            self.prog.program(),
            input,
            bounds,
            o,
            slots,
        ))
    }

    closed spec fn marks(&self) -> (Option<u32>, Option<u32>) {
        (self.state.mark, self.state.nomatch_mark)
    }

    /// For a program `specified_cm` admits with a mark-setting verb and no
    /// memo points, partial matching off, `exec_attempt`'s guarantee from
    /// a sound cache (`attempt_ran_cm`), from the last mark the state
    /// carries into the attempt: the search's, which each attempt leaves
    /// for the next (VS-mark-b, part 2h).
    closed spec fn ran_cm(
        &self,
        input: Input<'_, U>,
        bounds: Bounds,
        o: Outcome,
        slots: Seq<Option<usize>>,
        marks: (Option<u32>, Option<u32>),
    ) -> bool {
        vm::spec::specified_cm(self.prog.program()) && !vm::spec::no_mark(self.prog.program())
            && self.prog.spec_plan().spec_points() == 0 && bounds.partial == PartialMode::Off && self.ri_ok@ ==> (!(o is Error)
            ==> vm::exec::attempt_ran_cm(
            self.prog.program(),
            input,
            bounds,
            vm::spec::enc(self.state.nomatch_mark),
            o,
            slots,
            marks.0,
            marks.1,
        ))
    }

    closed spec fn slots_ok(&self, len: int) -> bool {
        slots_within(self.state.slots@, len)
    }

    closed spec fn fixed(&self) -> (Seq<U>, int, bool) {
        (self.search.subject@, self.origin@, self.lazy)
    }

    /// For a specified program with no memo points, `exec_attempt`'s
    /// guarantee (`attempt_ran`).
    closed spec fn ran(&self, v: vm::spec::AttemptView<U>, at: int, r: Tried) -> bool {
        vm::spec::specified(self.prog.program()) && self.prog.spec_plan().spec_points() == 0 ==> vm::exec::attempt_ran(
            self.prog.program(),
            v,
            at,
            r.outcome,
            r.inspected.right as int,
        )
    }

    closed spec fn tried(&self) -> Set<int> {
        self.tried@
    }

    closed spec fn covered(&self) -> bool {
        vm::spec::specified_c(self.prog.program()) && self.prog.spec_plan().spec_points() == 0
    }

    closed spec fn slots(&self) -> Seq<Option<usize>> {
        self.state.slots@
    }

    closed spec fn spec_may_range(&self) -> bool {
        self.trace is None && self.state.bt.on
    }

    closed spec fn tally(&self) -> WorkTally {
        self.spent@
    }

    /// WB1's bound over the search's subject.
    closed spec fn wb(&self) -> int {
        vm::exec::attempt_wb(self.prog.program(), self.search.subject@.len() as int)
    }

    /// The native search's answers over the first fragment's cut views, for
    /// a UTF program under `PCRE2_MATCH_INVALID_UTF` (`vm::bt::cut_answers`), the
    /// only one whose search runs lazily (the invariant's `lazy` conjunct).
    closed spec fn ranged(&self, input: Input<'_, U>, bounds: Bounds, hi: int, r: Option<(usize, Tried)>) -> bool {
        r matches Some((q, t)) ==> (self.prog.program().utf && crate::linear::native::btutf::lazy_cut(self.prog.program()) ==> vm::bt::cut_answers(
            self.prog.program(),
            input,
            bounds,
            self.range_budget@,
            hi,
            q as int,
            t.outcome,
            self.state.slots@,
        ))
    }

    closed spec fn program(&self) -> Program<U> {
        self.prog.program()
    }

    closed spec fn witnessed(&self, subject: Seq<U>, partial: PartialMode, at: int, end: int) -> bool {
        (wt_prog(&self.prog.program()) && partial != PartialMode::Hard) ==> matched(&self.prog.program(), subject, at, end)
    }

    // Nested `if`s, not a let chain, which Verus does not support; and
    // Verus does not specify `Option::map` with a closure.
    #[allow(clippy::collapsible_if, clippy::manual_map)]
    #[inline(always)]
    fn attempt(&mut self, input: &Input<'_, U>, bounds: &Bounds) -> (r: Tried) {
        // #1720: the state the search hands this attempt, and whether its
        // cache is sound.
        let ghost s0 = *self.state;
        let ghost ri0 = (vm::spec::specified_cv(self.prog.program()) || vm::spec::specified_cm(self.prog.program()))
            && self.prog.spec_plan().spec_points() == 0 && self.ri_ok@;
        self.tried = Ghost(self.tried@.insert(input.at as int));
        // WB3: the tally before this attempt, and its bound.
        let ghost t = self.spent@;
        let ghost b = vm::exec::attempt_wb(self.prog.program(), input.subject@.len() as int);
        if self.lazy {
            if let Some(h) = &mut self.horizon {
                if let Err(bad) = self.search.lazy_ahead(
                    h,
                    input.at,
                    self.read,
                    &mut self.req_seen,
                    Ghost(self.origin@),
                ) {
                    self.restart = Some(bad);
                    proof {
                        reveal(vm::exec::ran_c);
                        // An attempt the machine did not run: no work.
                        if t.bounded(b) {
                            lemma_tally_add(b, t, 0, 0, 0);
                        }
                        self.spent = Ghost(WorkTally { attempts: t.attempts + 1, ..t });
                    }
                    return Tried::restart();
                }
            }
            proof {
                self.seen = Ghost(
                    if input.at > self.seen@ {
                        input.at as int
                    } else {
                        self.seen@
                    },
                );
            }
        }
        if let Some(t) = &mut self.trace {
            t.at(input.at);
        }
        if !self.per_call {
            self.budget.reset();
        }
        // #1775: libpcre2 10.49's attempt holds two frames before the
        // pattern's first item (its first and the pattern's outer
        // group's), so a depth limit of 0 or 1 trips there: nothing runs,
        // no callout is called and no mark is seen. Each frame charges a
        // match call before it checks the depth.
        if self.budget.depth_limit() <= 1 {
            let code = match self.budget.charge_match() {
                Err(e) => e,
                Ok(()) => if self.budget.depth_limit() == 0 {
                    codes::ERROR_DEPTHLIMIT
                } else {
                    match self.budget.charge_match() {
                        Ok(()) => codes::ERROR_DEPTHLIMIT,
                        Err(e) => e,
                    }
                },
            };
            proof {
                reveal(vm::exec::ran_c);
                // An attempt the machine did not run: no work.
                if t.bounded(b) {
                    lemma_tally_add(b, t, 0, 0, 0);
                }
                self.spent = Ghost(WorkTally { attempts: t.attempts + 1, ..t });
            }
            return Tried {
                outcome: Outcome::Error(code),
                mark: None,
                inspected: Inspected { left: input.at, right: input.at, hit_end: false },
            };
        }
        self.state.no_rerun = self.search.no_rerun(input.at, bounds);
        proof {
            // #1720: the cache the attempt starts with is the one the
            // search carries (`vm::exec::ri_ready` reads only it).
            if ri0 {
                vm::exec::lemma_ri_ready_same(&s0, &*self.state, self.prog.program(), input.subject@);
            }
        }
        // The attempt stops once it reads up to the first fragment's end
        // (`vm::exec::LAZY_END`, #634).
        let lazy_from = match &self.horizon {
            Some(h) => Some(h.valid_to),
            None => None,
        };
        let tracked mut w = Ghost(vm::exec::AttemptWork::none());
        let (outcome, inspected) = vm::exec::exec_attempt(
            self.prog,
            input,
            bounds,
            self.state,
            &mut self.budget,
            reborrow(&mut self.callout),
            lazy_from,
            self.per_call,
            Tracked(&mut w),
        );
        // #1720: an attempt with no error and no partial matching leaves
        // the cache sound (`exec_attempt`), and nothing below changes the
        // state then.
        proof {
            self.ri_ok = Ghost(self.ri_ok@ && bounds.partial == PartialMode::Off && !(outcome is Error));
            if t.bounded(b) {
                lemma_tally_add(b, t, w@.work, w@.calls, w@.ends);
            }
            self.spent = Ghost(
                WorkTally {
                    work: t.work + w@.work,
                    calls: t.calls + w@.calls,
                    ends: t.ends + w@.ends,
                    attempts: t.attempts + 1,
                    ..t
                },
            );
        }
        if self.lazy {
            // Everything it read or stood at, and what the recursion loop
            // check counted as used.
            self.read = max_pos(self.read, max_pos(inspected.right, self.state.last_used));
        }
        // After an error nothing states what the class run table holds, so
        // any attempt after it starts a match call of the table's own
        // (verus/theorems/MR1.md); the search ends at an error.
        if matches!(outcome, Outcome::Error(_)) {
            self.state.runs.start_call();
        } else {
            proof {
                vm::exec::lemma_attempt_holds(self.state.runs, self.prog, input.subject@);
            }
        }
        let mark = match outcome {
            Outcome::Match { .. } => self.state.mark(),
            _ => self.state.nomatch_mark(),
        };
        proof {
            self.state.lemma_marks();
            reveal(vm::exec::ran_c);
        }
        Tried { outcome, mark, inspected }
    }

    /// With no trace, for a call that takes native attempts: while the
    /// first fragment's end is unknown too (#835).
    #[inline(always)]
    fn may_range(&self) -> bool {
        self.trace.is_none() && self.state.bt.on
    }

    /// The backtracking JIT's search (BT-F, `vm::exec::exec_range`): only
    /// with no trace, and for a call that takes native attempts. The program
    /// has no verbs, so the search leaves no mark. A UTF program's code
    /// bails at every unit at or above 0x80 it reads (#835), whatever the
    /// subject and its floor; under `PCRE2_MATCH_INVALID_UTF` the search
    /// runs on a fragment that runs to the end: the lazy first fragment,
    /// while its end is unknown, or the last. A search that stopped short
    /// (`Skip`) decided only the starts before `q`, and is the VM's from
    /// there; under a TIER window's per-call budget, which the native
    /// attempts do not charge, the VM takes the whole search instead.
    #[inline(always)]
    fn range(&mut self, input: &Input<'_, U>, bounds: &Bounds, hi: usize) -> (r: Option<(usize, Tried)>) {
        if self.trace.is_some() || !self.state.bt.on {
            return None;
        }
        if !self.per_call {
            self.budget.reset();
        }
        self.range_budget = Ghost(self.budget);
        let ghost s0 = *self.state;
        let r = vm::exec::exec_range(self.prog, input, bounds, self.state, &mut self.budget, hi);
        proof {
            // #1720: the native search keeps the Regional_Indicator cache.
            if (vm::spec::specified_cv(self.prog.program()) || vm::spec::specified_cm(self.prog.program()))
                && self.prog.spec_plan().spec_points() == 0 && self.ri_ok@ {
                vm::exec::lemma_ri_ready_same(&s0, &*self.state, self.prog.program(), input.subject@);
            }
        }
        match r {
            Some((q, outcome)) => {
                let skip = matches!(outcome, Outcome::Skip { .. });
                // Under a TIER window's per-call budget native attempts are
                // not charged, so a resume would add uncounted work after
                // the bail; the VM finishing the search keeps the rest of
                // the call counted against the window's limit (TI1.md 4).
                // No answer depends on it: a native answer is the VM's, and
                // a window call's limit error goes to the linear engine
                // (TI1.md 1).
                if skip && self.per_call {
                    return None;
                }
                // A search that stopped short decided the starts before `q`.
                let ghost last: int = if skip { q as int } else { q as int + 1 };
                self.tried = Ghost(self.tried@.union(vstd::set_lib::set_int_range(input.at as int, last)));
                let right = match outcome {
                    Outcome::Match { end, .. } => end,
                    _ => hi,
                };
                // While the first fragment's end is unknown, a match is the
                // fragment's when its start is inside it (`vm::bt::cut_answers`):
                // the lazy search validates up to it before it answers, as it
                // does what its attempts read. The starts before `q` fail
                // over any end the fragment may have. A search that stopped
                // short leaves `q` undecided: the VM's attempt there decides it.
                if self.lazy {
                    if let Outcome::Match { .. } = outcome {
                        self.read = max_pos(self.read, q);
                    }
                    #[cfg(any(test, feature = "test-util"))]
                    vm::bt::note_lazy_search();
                }
                Some((q, Tried { outcome, mark: None, inspected: Inspected { left: q, right, hit_end: false } }))
            },
            None => None,
        }
    }
}

/// The first fragment to search, and its [`Horizon`] while its end is
/// unknown ([`run_inner`]): the argument checks in upstream's order, then
/// the UTF check of the subject, or, `lazy` and not
/// [`FirstEnd::Checked`], of the lookbehind region only.
///
/// LZ1: with `lazy` (so under `MATCH_INVALID_UTF`) it refuses what the
/// eager check refuses, with the same error. Otherwise it gives the eager
/// first fragment ([`invalid_utf_first`]), except that a
/// [`FirstEnd::Lazy`] search's runs to the end of the subject
/// ([`lazy_first`]), with a horizon that has validated nothing yet.
#[inline(always)]
fn first_fragment<U: CodeUnit>(
    pattern: &Pattern<'_, U>,
    subject: &[U],
    start_offset: usize,
    options: &MatchOptions,
    first_end: FirstEnd,
    lazy: bool,
) -> (r: Result<(Fragment, Option<Horizon>), MatchError>)
    requires
        lazy ==> invalid_utf(pattern),
        first_end matches FirstEnd::Known(e) ==> e == invalid_utf_first(
            subject@,
            start_offset as int,
            pattern.facts.max_lookbehind,
        ).end,
    ensures
        r matches Ok((f, _)) ==> fragment_ok(f, subject@.len() as int) && start_offset <= f.start,
        r matches Ok((f, _)) ==> (!invalid_utf(pattern) ==> f.start == start_offset),
        r matches Err(e) ==> e.offset <= subject@.len(),
        r matches Ok((f, Some(h))) ==> lazy && first_end is Lazy && f.end == subject@.len() && h.within(
            subject@.len() as int,
        ) && h.exact(subject@, f.start as int),
        lazy ==> (call_error(pattern, subject@.len() as int, start_offset as int, options) matches Some(
            e,
        ) ==> r == Err::<(Fragment, Option<Horizon>), MatchError>(e)),
        lazy && call_error(pattern, subject@.len() as int, start_offset as int, options) is None
            ==> r is Ok,
        lazy && first_end is Lazy ==> (r matches Ok((f, _)) ==> f == lazy_first(
            subject@,
            start_offset as int,
            pattern.facts.max_lookbehind,
        )),
        lazy && !(first_end is Lazy) ==> (r matches Ok((f, _)) ==> f == invalid_utf_first(
            subject@,
            start_offset as int,
            pattern.facts.max_lookbehind,
        )),
{
    let lazy_first = lazy && matches!(first_end, FirstEnd::Lazy | FirstEnd::Known(_));
    let checked = check_args(pattern, subject, start_offset, options, lazy_first)?;
    if lazy_first {
        let (mut first, horizon) = check_subject_lazy(subject, start_offset, pattern.facts.max_lookbehind)?;
        units_len(subject);
        proof {
            lemma_bad_from_range(subject@.subrange(first.start as int, first.start as int), 0);
            lemma_invalid_utf_first(subject@, start_offset as int, pattern.facts.max_lookbehind);
        }
        match first_end {
            FirstEnd::Known(end) => {
                first.end = end;
                first.noteol = end < subject.len();
                proof {
                    let f = invalid_utf_first(subject@, start_offset as int, pattern.facts.max_lookbehind);
                    assert(first.start == f.start && first.floor == f.floor && first.notbol == f.notbol);
                    assert(first.end == f.end);
                    assert(f.noteol == (f.end < subject@.len()));
                    assert(first.noteol == f.noteol);
                    assert(first == f);
                }
                Ok((first, None))
            },
            _ => Ok((first, Some(horizon))),
        }
    } else {
        Ok((checked, None))
    }
}


/// [`run_plain`]'s answer for an error from the machine's set-up or an
/// attempt: the error, as the full route's attempt makes it. Out of line
/// and cold: carried out of the attempt loop inline, the error made the
/// loop's own code slower (kbar +5%, poss +6% under callgrind).
#[cold]
#[inline(never)]
fn plain_error(code: i32) -> (r: Option<Result<MatchReport, MatchError>>)
    ensures
        r matches Some(Err(e)) && e.code == code,
{
    Some(Err(MatchError { code, offset: 0 }))
}

/// A ghost tally over a call's attempts: the VM's work, the match calls
/// they charged, the non-atomic assertion ends and the attempts
/// themselves. [`run_plain`]'s counts the attempts it finished (WB2), an
/// attempt that ends in an error not among them; the full route's
/// ([`VmAttempt`]) counts every attempt, with no work for one the VM's
/// machine does not run or that ends in an error (WB3). `scans` counts
/// the units the full route's start scans cover ([`run_inner`], WB4);
/// the attempts add none.
// Read only in specifications.
#[allow(dead_code)]
pub(crate) ghost struct WorkTally {
    pub(crate) work: int,
    pub(crate) calls: int,
    pub(crate) ends: int,
    pub(crate) attempts: int,
    pub(crate) scans: int,
}

impl WorkTally {
    /// No attempt finished.
    pub(crate) open spec fn none() -> WorkTally {
        WorkTally { work: 0, calls: 0, ends: 0, attempts: 0, scans: 0 }
    }

    /// WB2's bound: the work is at most `wb` per match call charged four
    /// times over, per assertion end and per attempt.
    pub(crate) open spec fn bounded(self, wb: int) -> bool {
        self.work <= wb * (4 * self.calls + self.ends + self.attempts)
    }
}

/// One more attempt keeps [`WorkTally::bounded`]: its own bound (from
/// `vm::exec::plain_run`) adds to the tally's.
proof fn lemma_tally_add(b: int, t: WorkTally, w: int, c: int, e: int)
    requires
        0 <= b,
        t.bounded(b),
        w <= b * (4 * c + e + 1),
    ensures
        (WorkTally { work: t.work + w, calls: t.calls + c, ends: t.ends + e, attempts: t.attempts + 1, ..t }).bounded(b),
{
    assert(t.work + w <= b * (4 * (t.calls + c) + (t.ends + e) + (t.attempts + 1))) by (nonlinear_arith)
        requires
            t.work <= b * (4 * t.calls + t.ends + t.attempts),
            w <= b * (4 * c + e + 1),
    ;
}

/// The no-JIT `pcre2_match` route for a pattern whose calls the VM answers
/// the plain way (`engine::Program::plain`): the call's checks
/// ([`check_args`]), the state a call starts from, one first-start scan,
/// then the VM's attempts on one machine (`vm::exec::plain_prep`,
/// `plain_machine`, `plain_run`, `Machine::plain_next`) with the scans
/// between them, and
/// [`report`], without the search's per-call derivations ([`run_inner`]).
/// An error from the machine's set-up or an attempt (a limit, no memory)
/// is the call's, as the full route's attempt makes it
/// ([`vm::exec::exec_attempt`]): the search is never run again. `None`,
/// with the ovector untouched, for a call the full route then runs: one
/// whose program has a native search, asked first (`vm::bt::bt_ask`), so
/// a call that goes native pays for no check it would make again; or a
/// start past the subject, which [`check_args`] does not let through. A
/// program whose native code is per attempt only (`vm::bt::Bt::looks`)
/// stays here, with each attempt native first
/// ([`vm::exec::plain_native`]) and the VM's when the code bails (#1902).
/// The machine is built only at the first attempt whose code bails: while
/// the code answers, each start is only reset and charged
/// (`vm::exec::plain_prep`, #2302).
/// `engine::plain_route` turns away every call it leaves to the full route
/// before this asks, so such a call asked nothing and the full route's ask
/// is its only one (the first call after `pcre2_jit_compile` makes no
/// code). The caller has checked that there is no callout, no ANCHORED,
/// ENDANCHORED or partial option, no offset limit, no prefilter in play
/// and no window (TIER's budget is per call, TI1).
///
/// The ghost tally it leaves in `tally` bounds the VM's work over the
/// whole call (WB2). It is an out-parameter because a ghost member of the
/// return value makes `plain_route` build the answer on the stack and
/// copy it out. At most [`vm::exec::attempt_wb`] per match call charged
/// four times over, per non-atomic assertion end and per attempt, in at
/// most one attempt per start position. Its scans are not counted.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verifier::spinoff_prover]
pub(crate) fn run_plain<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    facts: PatternFacts,
    start_opt: &StartOpt<U>,
    subject: &[U],
    start_offset: usize,
    options: &MatchOptions,
    state: &mut MatchState,
    ovector: &mut [usize],
    Tracked(tally): Tracked<&mut Ghost<WorkTally>>,
) -> (r: Option<Result<MatchReport, MatchError>>)
    ensures
        ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r is None ==> final(ovector)@ == old(ovector)@,
        r matches Some(Err(e)) && limit_error(e.code) ==> final(ovector)@ == old(ovector)@,
        r matches Some(Ok(m)) ==> (m.status == MatchStatus::Matched && wt_prog(&prog.program()) ==> exists|e: int|
            #[trigger] matched(&prog.program(), subject@, m.startchar as int, e)),
        final(tally)@.bounded(vm::exec::attempt_wb(prog.program(), subject@.len() as int)),
        final(tally)@.attempts <= subject@.len() + 1,
        // #1902: the native attempts this sets up end with the call.
        !old(state).bt.on ==> !final(state).bt.on,
{
    proof {
        *tally = Ghost(WorkTally::none());
    }
    // Asked first, so a call that goes native pays for no checks it would
    // make again on the full route; `plain_route` has turned away every
    // call it could leave to the full route without asking, so the first
    // call after `pcre2_jit_compile` still makes no code.
    // #1902: a program whose native code is per attempt only (`looks`)
    // stays here, its attempts native first (`vm::exec::plain_native`);
    // a searchable one keeps the full route's native search.
    let native = vm::bt::bt_ask(prog, options.options, subject, start_offset);
    if native {
        let per_attempt = match vm::bt::bt_of(prog) {
            Some(b) => b.looks(),
            None => false,
        };
        if !per_attempt {
            return None;
        }
    }
    let pattern = Pattern { program: prog, facts };
    let first = match check_args(&pattern, subject, start_offset, options, false) {
        Ok(f) => f,
        Err(e) => return Some(Err(e)),
    };
    prog.verified();
    units_len(subject);
    let p = prog.as_program();
    let opts = options.options;
    let len = subject.len();
    let limits = &options.limits;
    let mut budget = Budget::new(limits.match_limit, limits.depth_limit, limits.heap_limit);
    let fixed = match vm::exec::fixed_heap(p, &budget) {
        Ok(f) => f,
        Err(code) => return Some(Err(MatchError { code, offset: 0 })),
    };
    state.nomatch_mark = None;
    // Past the checks: an error from here on is the call's, which
    // `engine::exec_vm` tells from its `NOT_BEGUN` (#1766).
    state.callout_flags = 0;
    state.runs.start_call();
    state.ri_run = None;
    proof {
        // #1720: the call starts with no Regional_Indicator cache, a sound
        // one (`vm::exec::ri_ready`).
        vm::unicode::lemma_ri_fits_none(subject@, prog.program().utf);
        vm::exec::lemma_ri_ready_fits(&*state, prog.program(), subject@);
    }
    state.skip_ignore = 0;
    let sc = StartScan {
        start_offset,
        utf: p.utf,
        anchored: false,
        firstline: false,
        newline: p.newline,
        partial: false,
        opt: *start_opt,
    };
    let mut ff = (None, None);
    let mut rf = None;
    let nomatch = MatchReport { status: MatchStatus::NoMatch, captures: 0, mark: None, startchar: 0, leftchar: 0, rightchar: 0 };
    if first.start > len {
        return None;
    }
    let at0 = match sc.optimize(subject, subject, first.start, &mut ff, &mut rf) {
        Start::At(a) => a,
        Start::Stop => return Some(Ok(nomatch)),
    };
    // #1775: the first attempt trips a depth limit of 0 or 1 before its
    // first item, or the match limit first: its frames 0 to the depth
    // limit each charge a call (`VmAttempt::attempt`).
    if budget.depth_limit() <= 1 {
        return plain_error(
            if budget.match_limit() <= budget.depth_limit() {
                codes::ERROR_MATCHLIMIT
            } else {
                codes::ERROR_DEPTHLIMIT
            },
        );
    }
    let flags = ExecFlags {
        notbol: opts & NOTBOL != 0,
        noteol: opts & NOTEOL != 0,
        notempty: opts & NOTEMPTY != 0 || facts.notempty,
        notempty_atstart: opts & NOTEMPTY_ATSTART != 0 || facts.notempty_atstart,
        endanchored: false,
        disable_recurseloop_check: opts & DISABLE_RECURSELOOP_CHECK != 0,
    };
    let input = Input { subject, start_offset, at: at0, flags };
    let bounds = Bounds {
        end: Some(len),
        floor: first.floor,
        partial: PartialMode::Off,
        empty_partial: facts.max_lookbehind > 0 || facts.match_empty,
    };
    // Cleared on every exit from here on.
    state.bt.on = native;
    let mut slack = match vm::exec::plain_prep(prog, &input, &bounds, state, &mut budget) {
        Ok(s) => s,
        Err(code) => {
            state.bt.on = false;
            return plain_error(code);
        },
    };
    let ghost wb = vm::exec::attempt_wb(prog.program(), len as int);
    let mut at = at0;
    // #2302: while each attempt runs natively, no machine: the VM's is
    // built at the first attempt whose code bails, which it then runs.
    if native {
        loop
            invariant
                tally@.bounded(wb),
                0 <= wb,
                at0 <= at,
                tally@.attempts <= at - at0,
                at <= len,
                len == subject@.len(),
                prog.tables_ok(),
                ovector@ == old(ovector)@,
                vm::exec::plain_ready(&*state, &budget, slack, prog, &Input { subject, start_offset, at, flags }, &bounds),
                vm::exec::fixed_bytes(prog.program()) <= fixed,
                bounds.partial == PartialMode::Off,
            decreases subject@.len() - at,
        {
            let here = Input { subject, start_offset, at, flags };
            let o = match vm::exec::plain_native_ov(prog, &here, &bounds, state, &budget, fixed) {
                Some(o) => o,
                None => break,
            };
            proof {
                // WB2: a native attempt is an attempt with no VM work.
                lemma_tally_add(wb, tally@, 0, 0, 0);
                let t = tally@;
                *tally = Ghost(WorkTally { attempts: t.attempts + 1, ..t });
            }
            match o {
                Outcome::NoMatch | Outcome::Prune => {},
                Outcome::Match { start: s, end } => {
                    state.bt.on = false;
                    // #2302: the groups straight from the native block, as
                    // `run_lean` writes them; [`report`]'s with the
                    // attempt's start and end.
                    let nslots = p.slot_count();
                    let ghost sl = vm::bt::block_slots(state.bt.block.spec_block(), nslots as int, s, end);
                    let captures = match fill_ovector_block(state.bt.block.block(), nslots, s, end, ovector, len, Ghost(sl)) {
                        Ok(c) => c,
                        Err(_) => return Some(Err(fail(INTERNAL))),
                    };
                    return Some(
                        Ok(
                            MatchReport {
                                status: MatchStatus::Matched,
                                captures,
                                mark: state.mark(),
                                startchar: at,
                                leftchar: at,
                                rightchar: end,
                            },
                        ),
                    );
                },
                _ => {
                    state.bt.on = false;
                    return None;
                },
            }
            let n = sc.next_char(subject, at);
            if n > len {
                state.bt.on = false;
                return Some(Ok(MatchReport { mark: state.nomatch_mark(), ..nomatch }));
            }
            let a = match sc.optimize(subject, subject, n, &mut ff, &mut rf) {
                Start::At(a) => a,
                Start::Stop => {
                    state.bt.on = false;
                    return Some(Ok(MatchReport { mark: state.nomatch_mark(), ..nomatch }));
                },
            };
            proof {
                vm::exec::lemma_runs_ready(state.runs, prog, subject@);
            }
            let next = Input { subject, start_offset, at: a, flags };
            slack = match vm::exec::plain_prep(prog, &next, &bounds, state, &mut budget) {
                Ok(s) => s,
                Err(code) => {
                    state.bt.on = false;
                    return plain_error(code);
                },
            };
            at = a;
        }
    }
    let here = Input { subject, start_offset, at, flags };
    let mut m = match vm::exec::plain_machine(prog, &here, &bounds, state, &mut budget, slack) {
        Ok(m) => m,
        Err(code) => {
            state.bt.on = false;
            return plain_error(code);
        },
    };
    let ghost fin = *final(m.state);
    // The first attempt on the machine is the VM's: the native code has
    // bailed on it, or there is none.
    let mut try_native = false;
    loop
        invariant
            m.fresh(),
            tally@.bounded(wb),
            at0 <= at,
            tally@.attempts <= at - at0,
            *m.prog == prog.program(),
            m.class_low@ == prog.tables(),
            m.class_runs@ == prog.runs(),
            m.whole@ == subject@,
            m.partial == PartialMode::Off,
            m.input.at == at,
            m.window() && m.ext_ok() && m.calls_ok() && m.depth_ok() && m.heap_ok() && m.cur_wt(),
            crate::vm::verify::wf_ranges(&prog.program()),
            crate::vm::verify::pos_regs_ok(&prog.program(), prog.spec_pos_regs()),
            prog.tables_ok(),
            at <= len,
            len == subject@.len(),
            *final(m.state) == fin,
            ovector@ == old(ovector)@,
            // #1902: `vm::exec::plain_native`'s premises.
            vm::exec::start_sized(m.state, prog.program(), at as int),
            vm::exec::attempt_unset(m.state, &Input { subject, start_offset, at, flags }),
            vm::exec::bounds_fit(&Input { subject, start_offset, at, flags }, &bounds),
            vm::exec::charged_once(m.budget),
            vm::exec::attempt_runs(m.state.runs, prog, subject@),
            vm::exec::fixed_bytes(prog.program()) <= fixed,
            bounds.partial == PartialMode::Off,
        decreases subject@.len() - at,
    {
        let ghost c0 = m.calls_used();
        let here = Input { subject, start_offset, at, flags };
        let natv = if try_native {
            vm::exec::plain_native(prog, &here, &bounds, &mut *m.state, &*m.budget, fixed)
        } else {
            None
        };
        let (o, inspected) = match natv {
            Some(o) => {
                proof {
                    // WB2: a native attempt is an attempt with no VM work.
                    lemma_tally_add(wb, tally@, 0, 0, 0);
                    let t = tally@;
                    *tally = Ghost(WorkTally { attempts: t.attempts + 1, ..t });
                }
                let right = match o {
                    Outcome::Match { end, .. } => end,
                    _ => at,
                };
                (o, vm::exec::Inspected { left: at, right, hit_end: false })
            },
            None => {
                let (o, inspected) = match vm::exec::plain_run(&mut m) {
                    Ok(x) => x,
                    Err(code) => {
                        state.bt.on = false;
                        return plain_error(code);
                    },
                };
                proof {
                    let t = tally@;
                    let (w, c, e) = (m.work@ as int, m.calls_used() - c0, m.ends@ as int);
                    lemma_tally_add(wb, t, w, c, e);
                    *tally = Ghost(
                        WorkTally { work: t.work + w, calls: t.calls + c, ends: t.ends + e, attempts: t.attempts + 1, ..t },
                    );
                }
                (o, inspected)
            },
        };
        match o {
            Outcome::NoMatch | Outcome::Prune => {},
            Outcome::Match { end, .. } => {
                state.bt.on = false;
                return Some(
                    report(
                        SearchResult {
                            result: Some(Found::Match(Hit { at, end, inspected })),
                            nomatch_mark: None,
                            exhausted: false,
                        },
                        state,
                        ovector,
                        len,
                    ),
                );
            },
            _ => {
                state.bt.on = false;
                return None;
            },
        }
        let n = sc.next_char(subject, at);
        if n > len {
            break;
        }
        let a = match sc.optimize(subject, subject, n, &mut ff, &mut rf) {
            Start::At(a) => a,
            Start::Stop => break,
        };
        proof {
            vm::exec::lemma_runs_ready(m.state.runs, prog, subject@);
        }
        let next = Input { subject, start_offset, at: a, flags };
        if let Err(code) = m.plain_next(prog, next, &bounds) {
            state.bt.on = false;
            return plain_error(code);
        }
        at = a;
        try_native = native;
    }
    state.bt.on = false;
    Some(Ok(MatchReport { mark: state.nomatch_mark(), ..nomatch }))
}

/// The match: the checks, the search and the report ([`check_args`],
/// [`Search::run_with`], [`report`]). It builds the search in line (built
/// by a function, the release code grows) and runs each attempt on the VM
/// ([`VmAttempt`]). Every capture slot a matching attempt leaves is unset
/// or inside the subject ([`vm::exec::exec_attempt`]), so [`report`]
/// writes only pairs inside it (OV1, DR1).
///
/// A [`FirstEnd::Lazy`] search under `MATCH_INVALID_UTF` gives back
/// [`Ran::Again`] only with the first fragment's end as the eager check
/// finds it, which the call then passes as [`FirstEnd::Known`] (LZ1).
// Out of line, as the non-generic 8-bit driver ended up before it became
// generic: inlined into its callers, the VM's loop runs measurably slower
// (#177's benchmarks).
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::too_many_arguments, clippy::collapsible_if)]
#[inline(never)]
fn run_inner<U: CodeUnit>(
    pattern: &Pattern<'_, U>,
    prefilter: Option<&Prefilter>,
    start_opt: &StartOpt<U>,
    first_end: FirstEnd,
    quiet: bool,
    window: bool,
    subject: &[U],
    start_offset: usize,
    options: &MatchOptions,
    state: &mut MatchState,
    ovector: &mut [usize],
    callout: Option<&mut dyn CalloutHandler<U>>,
    trace: Option<&mut dyn Trace>,
) -> (r: Ran)
    requires
        first_end matches FirstEnd::Known(e) ==> e == invalid_utf_first(
            subject@,
            start_offset as int,
            pattern.facts.max_lookbehind,
        ).end,
    ensures
        ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r is Again ==> final(ovector)@ == old(ovector)@,
        r matches Ran::Done(Err(e)) && limit_error(e.code) ==> final(ovector)@ == old(ovector)@,
        r matches Ran::Again(e) ==> first_end is Lazy && e == invalid_utf_first(
            subject@,
            start_offset as int,
            pattern.facts.max_lookbehind,
        ).end,
        r matches Ran::Again(b) ==> b <= subject@.len(),
        r matches Ran::Done(Ok(m)) ==> (m.status == MatchStatus::Matched && wt_prog(&pattern.program.program())
            && options.options & PARTIAL_HARD == 0 ==> exists|e: int|
            #[trigger] matched(&pattern.program.program(), subject@, m.startchar as int, e)),
{
    let prog = pattern.program;
    let p = prog.as_program();
    let facts = &pattern.facts;
    let opts = options.options;
    let popts = p.compile_options;
    let partial = partial_mode(opts);
    let allow_invalid = p.utf && popts & MATCH_INVALID_UTF != 0;
    let anchored = facts.anchored || (popts | opts) & ANCHORED != 0;
    let firstline = !anchored && popts & FIRSTLINE != 0;
    // The first fragment's end is found as the search reads (`Horizon`)
    // where running the search again is unobservable and the end only
    // matters where the search reads: no callouts, no partial matching
    // (which reports the end), no end-anchoring (a match may end at a
    // fragment's end) and no FIRSTLINE.
    let lazy = allow_invalid && callout.is_none() && partial == PartialMode::Off && (popts | opts)
        & ENDANCHORED == 0 && !firstline;
    // The argument checks in upstream's order, then (unless the search
    // finds the first fragment's end itself) the UTF subject check.
    let (first, horizon) = match first_fragment(pattern, subject, start_offset, options, first_end, lazy) {
        Ok(f) => f,
        Err(e) => return Ran::Done(Err(e)),
    };
    let ghost origin = first.start as int;
    units_len(subject);
    proof {
        if first_end is Lazy && horizon is Some {
            lemma_invalid_utf_first(subject@, start_offset as int, pattern.facts.max_lookbehind);
        }
    }

    let limits = &options.limits;
    let match_limit = lowest(limits.match_limit, facts.match_limit);
    let depth_limit = lowest(limits.depth_limit, facts.depth_limit);
    let heap_limit = lowest(limits.heap_limit, facts.heap_limit);
    // An attempt the prefilter skips could have reached a limit, which is
    // observable where the caller or the pattern lowered one (upstream's
    // testinput15), so it runs only under the build's defaults or above.
    let default_limits = match_limit >= crate::defaults::MATCH_LIMIT && depth_limit
        >= crate::defaults::DEPTH_LIMIT && heap_limit >= crate::defaults::HEAP_LIMIT;
    let search = Search {
        subject,
        start_offset,
        utf: p.utf,
        allow_invalid,
        unchecked_utf: p.utf && !allow_invalid && opts & NO_UTF_CHECK != 0,
        anchored,
        firstline,
        crlf_advance: !facts.has_cr_or_lf && matches!(
            p.newline,
            Newline::CrLf | Newline::Any | Newline::AnyCrLf
        ),
        newline: p.newline,
        start_opt: *start_opt,
        boundary: Boundary::new(prog, quiet, partial, anchored || firstline),
        bumpalong_limit: options.limits.offset_limit,
        // The prefilter reads UTF-8 facts, so only the 8-bit library has
        // one (design 4.9 rule 4).
        prefilter: if U::WIDTH == Width::W8 && partial == PartialMode::Off && !anchored && !firstline
            && default_limits {
            prefilter
        } else {
            None
        },
        partial,
        empty_partial: facts.max_lookbehind > 0 || facts.match_empty,
        flags: ExecFlags {
            notbol: opts & NOTBOL != 0,
            noteol: opts & NOTEOL != 0,
            notempty: opts & NOTEMPTY != 0 || facts.notempty,
            notempty_atstart: opts & NOTEMPTY_ATSTART != 0 || facts.notempty_atstart,
            endanchored: (popts | opts) & ENDANCHORED != 0,
            disable_recurseloop_check: opts & DISABLE_RECURSELOOP_CHECK != 0,
        },
    };

    // Upstream sizes its frame vector against the heap limit after the
    // argument and UTF checks and before the start-of-match optimizations,
    // which can end the search with no attempt: so an attempt's slots and
    // registers are checked here first (pcre2_match.c, "heapframes_size").
    let budget = Budget::new(match_limit, depth_limit, heap_limit);
    if let Err(code) = vm::exec::fixed_heap(p, &budget) {
        return Ran::Done(Err(MatchError { code, offset: 0 }));
    }

    // The VM keeps the last mark seen across attempts (#18); it is per call.
    state.nomatch_mark = None;
    // Past the checks: an error from here on is the call's, which
    // `engine::exec_vm` tells from its `NOT_BEGUN` (#1766).
    state.callout_flags = 0;
    // The class runs recorded in a call (#316); the attempts below continue
    // it (`exec_attempt`).
    state.runs.start_call();
    // So is the Regional_Indicator count `\X` keeps (#445).
    state.ri_run = None;
    proof {
        // #1720: no cache is a sound one (`vm::exec::ri_ready`), which the
        // search's attempts carry ([`VmAttempt`]'s `ri_ok`).
        vm::unicode::lemma_ri_fits_none(subject@, prog.program().utf);
        vm::exec::lemma_ri_ready_fits(&*state, prog.program(), subject@);
    }
    let ghost cleared = *state;
    // Upstream's `ignore_skip_arg` also starts at 0 per call (#88).
    state.skip_ignore = 0;
    proof {
        vm::exec::lemma_ri_ready_same(&cleared, &*state, prog.program(), subject@);
    }
    // While the first fragment's end is unknown (#271), the search runs over
    // the whole subject, where the VM finds no character in an invalid
    // sequence (design 4.3), and each attempt validates first what the
    // start-of-match optimizations before it compared with the end, and
    // then what it read (`Search::lazy_ahead`, `Horizon::reach`). The
    // attempts and the scans before them then decide as they do on the
    // fragment. When one finds the fragment's end within that, the search
    // stops and the call runs again with the end known (`Ran::Again`,
    // `FirstEnd::Known`). A scan that finds nothing in the rest of the
    // subject finds nothing in the fragment either, so a search that ends
    // without a match was the fragment's; the later fragments then need
    // the call again with the end known, as there is one search loop.
    let ghost budget0 = budget;
    let ghost co_ok = vm::exec::co_ready(prog.program(), callout is Some);
    let mut attempt = VmAttempt {
        prog,
        search: &search,
        state,
        budget,
        per_call: window,
        callout,
        trace,
        lazy: horizon.is_some(),
        horizon,
        restart: None,
        req_seen: None,
        read: 0,
        origin: Ghost(origin),
        seen: Ghost(-1),
        tried: Ghost(Set::empty()),
        range_budget: Ghost(budget0),
        spent: Ghost(WorkTally::none()),
        // VS-callout: with no callout function where a callout point runs.
        ri_ok: Ghost(co_ok),
    };
    proof {
        assert(attempt.tried() == Set::<int>::empty());
    }
    let tracked mut scans = Ghost(0int);
    let mut cut = None;
    let found = search.run_with(first, &mut attempt, &mut cut, Tracked(&mut scans));
    proof {
        // The search's tally: the attempts', with the start scans' units.
        let tally = WorkTally { scans: scans@, ..attempt.tally() };
        // WB3: the VM's work over the search is within WB1's bound per
        // match call charged four times over, per non-atomic assertion
        // end and per attempt, in at most one attempt per start.
        assert(tally.bounded(vm::exec::attempt_wb(prog.program(), subject@.len() as int)));
        assert(tally.attempts <= subject@.len() + 1);
        // WB4: the start scans cover at most seven units per position of
        // the subject, and five.
        assert(tally.scans <= 7 * subject@.len() + 5);
        // SO1: an anchored search outside `MATCH_INVALID_UTF` attempts only
        // at its first fragment's start, which there is the start offset.
        if anchored && !allow_invalid {
            assert(forall|q: int| #[trigger] attempt.tried().contains(q) ==> q == first.start);
            assert(forall|q: int| #[trigger] attempt.tried().contains(q) ==> q == start_offset);
        }
    }
    // Run again by `run_with_prefilter`, with nothing here live across the
    // search for it.
    if let Some(end) = attempt.restart {
        return Ran::Again(end);
    }
    if let Some(h) = attempt.horizon {
        #[cfg(test)]
        if matches!(found, Err(vm::exec::LAZY_END)) {
            note_lazy_end();
        }
        let mut h = h;
        // What the last attempt read.
        if let Err(end) = h.reach(subject, attempt.read.saturating_add(1), Ghost(origin)) {
            return Ran::Again(end);
        }
        // An attempt the VM stopped at an invalid sequence it read (#634),
        // which the check above finds; were it not to, the call with the
        // end known still gives the fragment's answer.
        if let Err(code) = &found {
            if *code == vm::exec::LAZY_END {
                return Ran::Again(h.end(subject, Ghost(origin)));
            }
        }
        proof {
            // LZ1: a lazy search that stands decided inside the first
            // fragment. Every attempt started, and read, before its end, or
            // the subject is valid from the fragment's start to its end
            // (so the fragment is the eager one).
            lemma_exact_end(h, subject@, origin);
            let e = frag_end(subject@, origin);
            assert(e == subject@.len() || (attempt.seen@ < e && attempt.read < e));
        }
        // No match in the first fragment, whose search stopped where the
        // subject ends: the later fragments need the call again with its
        // end known, unless a start-of-match test ruled out the rest of the
        // subject, where they make no attempt (`SearchResult::exhausted`).
        // (An error ends the call whatever comes after.)
        if let Ok(f) = &found {
            if !matches!(f.result, Some(Found::Match(_))) {
                if !f.exhausted {
                    let end = h.end(subject, Ghost(origin));
                    if end < subject.len() {
                        return Ran::Again(end);
                    }
                } else if search.bumpalong_limit < subject.len() {
                    // The offset limit is the one test that rules out the
                    // rest by where it stands, not by what follows: the
                    // step past a failed attempt skips continuation units
                    // over the unknown end (a lone UTF-16 low surrogate,
                    // a stray UTF-8 continuation byte), where the search on
                    // the fragment would try its end (#674). A fragment
                    // that ends within the limit needs the call again.
                    if let Err(end) = h.reach(subject, search.bumpalong_limit + 1, Ghost(origin)) {
                        return Ran::Again(end);
                    }
                }
            }
        }
    }
    // #1751: a callout's PCRE2_ERROR_PARTIAL ended the search, which
    // answers what it had found (`cut`) as upstream's interpreter does: the
    // partial match recorded before it, or no match. (A lazy search, the
    // one above, has no callout.)
    let found = match found {
        Ok(f) => f,
        Err(code) => match cut {
            Some(f) => f,
            None => return Ran::Done(Err(MatchError { code, offset: 0 })),
        },
    };
    let rep = report(found, attempt.state, ovector, subject.len());
    proof {
        // SO1: a match the search reports is a path of the program from
        // its start ([`Attempt::witnessed`]).
        if let Some(Found::Match(hit)) = found.result {
            if wt_prog(&pattern.program.program()) && options.options & PARTIAL_HARD == 0 {
                assert(matched(&pattern.program.program(), subject@, hit.at as int, hit.end as int));
            }
        }
    }
    Ran::Done(rep)
}

/// What an exact horizon has validated is inside the fragment, which
/// ends at the subject's end once the horizon has validated that far.
proof fn lemma_exact_end<U: CodeUnit>(h: Horizon, s: Seq<U>, origin: int)
    requires
        h.exact(s, origin),
    ensures
        h.valid_to <= frag_end(s, origin) <= s.len(),
        h.valid_to == s.len() ==> frag_end(s, origin) == s.len(),
{
    let a = s.subrange(origin, h.valid_to as int);
    let b = s.subrange(h.valid_to as int, s.len() as int);
    assert(a + b =~= s.subrange(origin, s.len() as int));
    lemma_bad_concat(a, b);
    lemma_bad_from_range(b, 0);
}

/// Where [`run_inner`] gets the first fragment's end from under
/// `MATCH_INVALID_UTF`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FirstEnd {
    /// The UTF check of the rest of the subject ([`check_subject`]).
    Checked,
    /// The search, as it reads ([`Horizon`], #271), where it may.
    Lazy,
    /// Found by a [`FirstEnd::Lazy`] search.
    Known(usize),
}

/// The first fragment's lazy end under `MATCH_INVALID_UTF` (#271): the
/// subject is validated only as far as the search has read, so a match
/// call costs what it reads rather than the rest of the subject, as
/// upstream's JIT does. `[from, valid_to)` is known valid; `bad` is where
/// the first invalid sequence after it starts, once found. The chunks
/// grow, so a long search validates in few calls.
///
/// Each chunk is [`vm::exec::valid_chunk`]'s, which the VM's lazy end
/// shares (#1353): it ends at a unit that is not a continuation unit (or
/// at most four units on), so a character never straddles its end unless
/// that character is invalid anyway: a chunk's first error is the one
/// validating the rest of the subject at once finds, at the same offset
/// (the start of the bad character).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Horizon {
    valid_to: usize,
    bad: Option<usize>,
    step: usize,
}

/// The length of a [`Horizon`]'s first chunk.
#[cfg(not(test))]
#[inline(always)]
fn first_step() -> usize {
    64
}

impl Horizon {
    /// What it has validated, and where it found an invalid sequence, are
    /// inside a subject of `len` units.
    spec fn within(&self, len: int) -> bool {
        &&& self.valid_to <= len
        &&& self.bad matches Some(b) ==> b <= len
    }

    /// What it knows of the fragment that starts at `origin` is exact
    /// (LZ1): `[origin, valid_to)` is valid, and `bad`, once found, is
    /// where the fragment ends ([`frag_end`]).
    spec fn exact<U: CodeUnit>(&self, s: Seq<U>, origin: int) -> bool {
        &&& 0 <= origin <= self.valid_to <= s.len()
        &&& first_bad(s.subrange(origin, self.valid_to as int)) == self.valid_to - origin
        &&& self.bad matches Some(b) ==> b == self.valid_to && b < s.len() && frag_end(s, origin) == b
    }

    /// Validation starts at `from` (the start of a character).
    fn new(from: usize) -> (r: Horizon)
        ensures
            r.valid_to == from && r.bad is None,
    {
        Horizon { valid_to: from, bad: None, step: first_step() }
    }

    /// Validates the subject up to `to` (at most its end): `Err` with
    /// where the first invalid sequence starts if that is before `to`.
    /// Exact (LZ1): what it validated is valid, and the invalid sequence it
    /// reports is where the fragment from `origin` ends.
    fn reach<U: CodeUnit>(&mut self, subject: &[U], to: usize, Ghost(origin): Ghost<int>) -> (r: Result<
        (),
        usize,
    >)
        requires
            old(self).within(subject@.len() as int),
        ensures
            final(self).within(subject@.len() as int),
            r matches Err(b) ==> b <= subject@.len(),
            old(self).exact(subject@, origin) ==> final(self).exact(subject@, origin),
            final(self).valid_to >= old(self).valid_to,
            r is Ok ==> final(self).valid_to >= to || final(self).valid_to == subject@.len(),
            r matches Err(b) ==> final(self).bad == Some(b),
    {
        let len = subject.len();
        let ghost s = subject@;
        let ghost exact = old(self).exact(s, origin);
        let to = if to < len {
            to
        } else {
            len
        };
        while self.valid_to < to
            invariant
                self.within(len as int),
                len == subject@.len(),
                s == subject@,
                to <= len,
                exact ==> self.exact(s, origin),
                self.valid_to >= old(self).valid_to,
                exact == old(self).exact(s, origin),
            decreases len - self.valid_to, if self.bad is None {
                1int
            } else {
                0int
            },
        {
            if let Some(bad) = self.bad {
                return Err(bad);
            }
            let from = self.valid_to;
            let reach = if to > from.saturating_add(self.step) {
                to
            } else {
                from.saturating_add(self.step)
            };
            self.step = vm::exec::chunk_step(self.step);
            // One chunk, shared with the VM's `LazyEnd::reached` (#1353).
            match vm::exec::valid_chunk(subject, from, reach) {
                Ok(end) => {
                    proof {
                        if exact {
                            vm::exec::lemma_valid_after(s, origin, from as int, end as int);
                        }
                    }
                    self.valid_to = end;
                },
                Err(bad) => {
                    proof {
                        if exact {
                            vm::exec::lemma_valid_after(s, origin, from as int, len as int);
                            vm::exec::lemma_valid_after(s, origin, from as int, bad as int);
                        }
                    }
                    self.valid_to = bad;
                    self.bad = Some(bad);
                },
            }
        }
        Ok(())
    }

    /// The fragment's end: the first invalid sequence, or the subject's
    /// end. Exact (LZ1): the end of the fragment from `origin`.
    fn end<U: CodeUnit>(&mut self, subject: &[U], Ghost(origin): Ghost<int>) -> (r: usize)
        requires
            old(self).within(subject@.len() as int),
        ensures
            r <= subject@.len(),
            old(self).exact(subject@, origin) ==> r == frag_end(subject@, origin),
    {
        match self.reach(subject, subject.len(), Ghost(origin)) {
            Ok(()) => subject.len(),
            Err(bad) => bad,
        }
    }
}

/// [`check_subject`] with `MATCH_INVALID_UTF`, leaving the first
/// fragment's end to a [`Horizon`]: the continuation units at the start are
/// skipped and the lookbehind region before the start is checked as there,
/// and the fragment runs to the subject's end until the search finds an
/// invalid sequence it reads. The region ends at the start, which is not a
/// continuation unit, so its first error is the one the whole check finds
/// (as for a [`Horizon`] chunk).
fn check_subject_lazy<U: CodeUnit>(
    subject: &[U],
    start_offset: usize,
    max_lookbehind: u32,
) -> (r: Result<(Fragment, Horizon), MatchError>)
    requires
        start_offset <= subject@.len(),
    ensures
        r matches Ok((f, h)) ==> fragment_ok(f, subject@.len() as int) && start_offset <= f.start
            && h.within(subject@.len() as int),
        r matches Err(e) ==> e.offset == 0,
        r matches Ok((f, h)) && f == lazy_first(subject@, start_offset as int, max_lookbehind)
            && h.valid_to == f.start && h.bad is None,
{
    let len = subject.len();
    let ghost s = subject@;
    let mut start = start_offset;
    while is_cont(subject, start)
        invariant
            start_offset <= start <= len,
            len == subject@.len(),
            skip_conts(s, start as int, len as int) == skip_conts(s, start_offset as int, len as int),
            s == subject@,
        decreases len - start,
    {
        start += 1;
    }
    let mut check = if start > start_offset {
        start
    } else {
        U::back_chars(subject, start, lookbehind(max_lookbehind))
    };
    proof {
        lemma_skip_conts(s, start as int, len as int);
        lemma_skip_conts(s, start_offset as int, len as int);
        assert(check == invalid_check(s, start_offset as int, max_lookbehind));
    }
    loop
        invariant
            start_offset <= start <= len,
            len == subject@.len(),
            s == subject@,
            check <= start,
            floor_from(s, check as int, start as int) == floor_from(
                s,
                invalid_check(s, start_offset as int, max_lookbehind),
                start as int,
            ),
        ensures
            check == floor_from(s, invalid_check(s, start_offset as int, max_lookbehind), start as int),
            check <= start,
        decreases start - check,
    {
        let region = match vm::exec::units_at(subject, check, start) {
            Some(r) => r,
            None => return Err(MatchError { code: INTERNAL, offset: 0 }),
        };
        let e = match U::validate(region) {
            Ok(()) => break,
            Err(e) => e,
        };
        let ghost prev = check;
        assert(region@.len() == start - check);
        proof {
            lemma_skip_conts(s, check + e.offset + 1, start as int);
        }
        check = match check.checked_add(e.offset) {
            Some(c) => c + 1,
            None => return Err(MatchError { code: INTERNAL, offset: 0 }),
        };
        let ghost bad1 = check;
        while check < start && is_cont(subject, check)
            invariant
                prev < check <= start,
                len == subject@.len(),
                s == subject@,
                skip_conts(s, check as int, start as int) == skip_conts(s, bad1 as int, start as int),
            decreases start - check,
        {
            check += 1;
        }
        proof {
            lemma_skip_conts_stop(s, check as int, start as int);
        }
    }
    let first = Fragment { start, end: len, floor: check, notbol: false, noteol: false };
    Ok((first, Horizon::new(start)))
}

/// The code of an attempt that found the first fragment's end within what
/// it, or the scans before it, compared with it (#271): it stops the
/// search, and `run_inner` gives back [`Ran::Again`] (it never leaves the
/// driver).
const RESTART: i32 = i32::MIN;

impl Tried {
    /// An attempt that stops the search with [`RESTART`].
    fn restart() -> (r: Tried)
        ensures
            r.outcome == Outcome::Error(RESTART),
    {
        Tried {
            outcome: Outcome::Error(RESTART),
            mark: None,
            inspected: Inspected { left: 0, right: 0, hit_end: false },
        }
    }
}

impl<U: CodeUnit> Search<'_, U> {
    /// Before an attempt at `at` while the first fragment's end is unknown
    /// (`run_inner`, #271): validates what the attempts before read (up to
    /// `read`) and what the start-of-match optimizations that picked `at`
    /// compared with the end, so that they decided as on the fragment: `at`
    /// itself, the minimum length from it, and the required code unit,
    /// which the scan found at `req_seen` (as [`StartScan::optimize`]
    /// keeps it), or, when the rest is too long to search, the scan limit.
    /// `Err` with the fragment's end if it is within that. Out of line, so
    /// that the VM's loop, inlined beside the call, keeps its registers.
    // Verus does not specify `Option::map` with a closure.
    #[allow(clippy::manual_map)]
    #[inline(never)]
    fn lazy_ahead(
        &self,
        horizon: &mut Horizon,
        at: usize,
        read: usize,
        req_seen: &mut Option<usize>,
        Ghost(origin): Ghost<int>,
    ) -> (r: Result<(), usize>)
        requires
            old(horizon).within(self.subject@.len() as int),
        ensures
            final(horizon).within(self.subject@.len() as int),
            r matches Err(b) ==> b <= self.subject@.len(),
            old(horizon).exact(self.subject@, origin) ==> final(horizon).exact(self.subject@, origin),
            final(horizon).valid_to >= old(horizon).valid_to,
            r is Ok ==> final(horizon).valid_to > at || final(horizon).valid_to == self.subject@.len(),
            r is Ok ==> final(horizon).valid_to > read || final(horizon).valid_to == self.subject@.len(),
            r matches Err(b) ==> final(horizon).bad == Some(b),
    {
        units_len(self.subject);
        let opt = &self.start_opt;
        let min = if opt.min_length > 1 {
            opt.min_length
        } else {
            1
        };
        let mut to = max_pos(at.saturating_add(min), read.saturating_add(1));
        if let Some((a, b)) = opt.req {
            let limit = self.scan().req_limit();
            if self.subject.len().saturating_sub(at) >= limit {
                to = max_pos(to, at.saturating_add(limit));
            } else {
                let p = at.saturating_add(if opt.first.is_some() {
                    1
                } else {
                    0
                });
                let stale = match *req_seen {
                    Some(r) => p > r,
                    None => true,
                };
                if stale {
                    *req_seen = match vm::exec::suffix(self.subject, p) {
                        Some(hay) => match find_either(hay, a, b) {
                            Some(i) => Some(p + i),
                            None => None,
                        },
                        // Nothing past the end (`find_either` of an empty slice).
                        None => None,
                    };
                }
                if let Some(r) = *req_seen {
                    to = max_pos(to, r.saturating_add(1));
                }
            }
        }
        horizon.reach(self.subject, to, Ghost(origin))
    }
}


/// The match options [`run_lean`] takes: `PCRE2_NOTBOL`, `PCRE2_NOTEOL`,
/// `PCRE2_NO_UTF_CHECK` and `PCRE2_DISABLE_RECURSELOOP_CHECK` (which only
/// turns off the VM's check of a recursion that loops, and a program with
/// native code has no recursion, `vm::bt::bt_covered`), and no offset
/// limit (the loop then stops short of the end, which the search does
/// not). `Regex::match_in` reports none of its errors before the gate on
/// such a call but `PCRE2_ERROR_BADOFFSET`, so `engine::exec_bt_lean`
/// asks this before its gate.
#[inline(always)]
pub(crate) fn lean_options(options: &MatchOptions) -> bool {
    options.options & !(NOTBOL | NOTEOL | NO_UTF_CHECK | DISABLE_RECURSELOOP_CHECK) == 0
        && options.limits.offset_limit == UNSET
}

/// A pattern's own limit as [`run_lean`] takes it: `u32::MAX` for none.
pub(crate) open spec fn cap(b: Option<u32>) -> u32 {
    match b {
        Some(v) => v,
        None => u32::MAX,
    }
}

/// [`cap`].
// A `match`, not `unwrap_or`, which the proof would need a contract for.
#[allow(clippy::manual_unwrap_or)]
fn cap_of(b: Option<u32>) -> (r: u32)
    ensures
        r == cap(b),
{
    match b {
        Some(v) => v,
        None => u32::MAX,
    }
}

/// None of [`run_lean`]'s refusals of a pattern applies: it is not
/// anchored, has none of `PCRE2_FIRSTLINE`, `PCRE2_ENDANCHORED` and
/// `PCRE2_MATCH_INVALID_UTF`, and has a CR or LF where its newline
/// convention has the CRLF advance.
pub(crate) open spec fn lean_takes<U>(facts: PatternFacts, p: Program<U>) -> bool {
    &&& !facts.anchored
    &&& p.compile_options & (FIRSTLINE | ENDANCHORED | MATCH_INVALID_UTF) == 0
    &&& (facts.has_cr_or_lf || !(p.newline is CrLf || p.newline is Any || p.newline is AnyCrLf))
}

/// The words of [`run_lean`] that depend on the pattern alone, made once
/// at compile ([`LeanWords::new`]) and kept with the facts and the program
/// they come from (`engine::Program`, whose invariant is
/// [`LeanWords::spec_for`]), so a call reads them instead of working them
/// out.
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct LeanWords {
    /// None of the pattern's refusals applies ([`lean_takes`]), and its
    /// slots and registers fit ([`LeanWords::fixed`]).
    pub(crate) takes: bool,
    /// The pattern's own match, depth and heap limits ([`cap`]).
    pub(crate) match_cap: u32,
    pub(crate) depth_cap: u32,
    pub(crate) heap_cap: u32,
    /// The bytes an attempt's slots and registers take
    /// (`vm::exec::fixed_sum`).
    pub(crate) fixed: usize,
}

impl LeanWords {
    /// The words are those of the facts `facts` and the program `p`.
    pub(crate) open spec fn spec_for<U>(self, facts: PatternFacts, p: Program<U>) -> bool {
        &&& self.takes ==> lean_takes(facts, p) && crate::vm::exec::fixed_bytes(p) <= self.fixed
        &&& self.match_cap == cap(facts.match_limit)
        &&& self.depth_cap == cap(facts.depth_limit)
        &&& self.heap_cap == cap(facts.heap_limit)
    }

    /// The words of `facts` and `prog`.
    pub(crate) fn new<U: CodeUnit>(facts: &PatternFacts, prog: &VerifiedProgram<U>) -> (r: LeanWords)
        ensures
            r.spec_for(*facts, prog.program()),
    {
        let p = prog.as_program();
        let refused = facts.anchored || p.compile_options & (FIRSTLINE | ENDANCHORED | MATCH_INVALID_UTF) != 0
            || (!facts.has_cr_or_lf && matches!(p.newline, Newline::CrLf | Newline::Any | Newline::AnyCrLf))
            // The lean search refuses a lookaround (`vm::bt::Bt::looks`):
            // refused here, the call skips the start scan it would waste.
            || vm::bt::has_look(p);
        let (takes, fixed) = match vm::exec::fixed_sum(p) {
            Some(f) => (!refused, f),
            None => (false, 0),
        };
        LeanWords {
            takes,
            match_cap: cap_of(facts.match_limit),
            depth_cap: cap_of(facts.depth_limit),
            heap_cap: cap_of(facts.heap_limit),
            fixed,
        }
    }
}

impl Default for LeanWords {
    fn default() -> LeanWords {
        LeanWords { takes: false, match_cap: u32::MAX, depth_cap: u32::MAX, heap_cap: u32::MAX, fixed: 0 }
    }
}

/// The lower of a call's limit `a` and a pattern's own `b` ([`cap`]), as
/// [`lowest`] gives it.
#[inline(always)]
fn least(a: u32, b: u32) -> u32 {
    if b < a {
        b
    } else {
        a
    }
}

/// The shortest rest of the subject on which [`run_lean`] looks for a
/// first code unit before a native search with a skip.
const LEAN_FIRST_SCAN: usize = 64;

/// The backtracking JIT's lean entry (BT-E) for a `pcre2_jit_match` call:
/// the call [`run_with_prefilter`] would answer with one native search
/// over every start (BT-F, `vm::exec::exec_range`), answered from the
/// start scans and that search alone, without the search loop. `gate` is
/// the pattern's: the caller asks it first, as `exec_in` does.
///
/// It takes a call with [`lean_options`], on an unanchored pattern without `PCRE2_FIRSTLINE`, `PCRE2_ENDANCHORED` or
/// `PCRE2_MATCH_INVALID_UTF` and without the CRLF advance, and a UTF call
/// only under `PCRE2_NO_UTF_CHECK`: what the search loop's `search_whole`
/// requires, with the first fragment the whole subject (`check_args`
/// with no UTF check). `pcre2_jit_match` always sets that option (#1253),
/// so the UTF refusal is for the other callers of `Regex::match_bt_lean`. The search itself takes only a subject whose rest
/// is ASCII and at most `vm::bt::ASCII_MOST` units under UTF
/// (`vm::bt::search_may`), and bails where a limit could stop an attempt.
///
/// `None` when the call is not one it takes, its heap limit is below an
/// attempt's slots and registers (`run_inner` reports that before the
/// start scans), or the native search did not answer: the caller runs the
/// matcher, which decides the call from the start. Otherwise the match,
/// its groups in `ovector` as [`report`] writes them, or no match.
#[verifier::spinoff_prover]
// (`match` for `?`: the verified code is written in the forms Verus specifies.)
#[allow(clippy::too_many_arguments, clippy::question_mark)]
pub(crate) fn run_lean<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    facts: &PatternFacts,
    words: &LeanWords,
    start_opt: &StartOpt<U>,
    subject: &[U],
    start: usize,
    options: &MatchOptions,
    state: &mut MatchState,
    ovector: &mut [usize],
) -> (r: Option<Result<MatchReport, MatchError>>)
    requires
        words.spec_for(*facts, prog.program()),
    ensures
        ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Some(Ok(m)) ==> m.status == MatchStatus::Matched || m.status == MatchStatus::NoMatch,
        r matches Some(Ok(m)) ==> (m.status == MatchStatus::Matched ==> start <= m.startchar <= subject@.len()),
        r matches Some(Ok(m)) ==> (m.status == MatchStatus::Matched && wt_prog(&prog.program()) ==> exists|e: int|
            #[trigger] matched(&prog.program(), subject@, m.startchar as int, e)),
        r matches Some(Err(e)) ==> e.offset == 0,
{
    let p = prog.as_program();
    let opts = options.options;
    let len = subject.len();
    if !lean_options(options) || start > len {
        return None;
    }
    if p.utf && opts & NO_UTF_CHECK == 0 {
        return None;
    }
    // The pattern's refusals ([`lean_takes`]; a compile-time
    // `PCRE2_ANCHORED` sets `facts.anchored`, `Program`'s type invariant, and
    // `PCRE2_MATCH_INVALID_UTF` is refused although the search takes only an
    // ASCII rest: its fragments are the driver's), its own limits and its
    // slots' and registers' bytes are `words`, made at compile.
    if !words.takes {
        return None;
    }
    let b = match vm::bt::bt_of(prog) {
        Some(b) => b,
        None => return None,
    };
    let limits = &options.limits;
    let mut budget = Budget::new(
        least(limits.match_limit, words.match_cap),
        least(limits.depth_limit, words.depth_cap),
        least(limits.heap_limit, words.heap_cap),
    );
    // As `vm::exec::fixed_heap`: slots and registers over the heap limit
    // leave the call to the matcher, which reports it.
    if budget.check_heap(words.fixed).is_err() {
        return None;
    }
    let fixed = words.fixed;
    let nomatch = MatchReport { status: MatchStatus::NoMatch, captures: 0, mark: None, startchar: 0, leftchar: 0, rightchar: 0 };
    let scan = StartScan {
        start_offset: start,
        utf: p.utf,
        anchored: false,
        firstline: false,
        newline: p.newline,
        partial: false,
        opt: *start_opt,
    };
    // With a skip the native search finds the first start from `start`
    // itself (`vm::bt::Bt::skips`); else the start scans find it. On a
    // rest of at least `LEAN_FIRST_SCAN` units a first code unit is looked
    // for first even so: one `memchr` turns away a subject without it before
    // the native search is set up, and starts the search at it otherwise,
    // as the start scans would. On a shorter rest its set-up costs more than
    // the native skip's scan it replaces.
    let at = if !p.utf && b.skips() {
        if len - start < LEAN_FIRST_SCAN {
            start
        } else {
            match start_opt.first {
                Some((c0, c1)) => {
                    let hay = match vm::exec::suffix(subject, start) {
                        Some(h) => h,
                        None => return None,
                    };
                    match find_either(hay, c0, c1) {
                        Some(i) => start + i,
                        None => return Some(Ok(nomatch)),
                    }
                },
                None => start,
            }
        }
    } else {
        let mut first_found = (None, None);
        let mut req_found = None;
        match scan.optimize(subject, subject, start, &mut first_found, &mut req_found) {
            Start::At(at) => at,
            Start::Stop => return Some(Ok(nomatch)),
        }
    };
    let input = Input {
        subject,
        start_offset: start,
        at,
        flags: ExecFlags {
            notbol: opts & NOTBOL != 0,
            noteol: opts & NOTEOL != 0,
            notempty: facts.notempty,
            notempty_atstart: facts.notempty_atstart,
            endanchored: false,
            disable_recurseloop_check: false,
        },
    };
    let bounds = Bounds {
        end: Some(len),
        floor: 0,
        partial: PartialMode::Off,
        empty_partial: facts.max_lookbehind > 0 || facts.match_empty,
    };
    let ranged = vm::exec::exec_lean_range(prog, b, &input, &bounds, state, &mut budget, fixed, len);
    if p.utf {
        vm::bt::note_lean_utf(prog, ranged.is_some());
    }
    match ranged {
        Some((q, Outcome::Match { start: s, end }, slots)) => {
            let captures = match fill_ovector_block(state.bt.lean.block(), p.slot_count(), s, end, ovector, len, slots) {
                Ok(c) => c,
                Err(code) => return Some(Err(fail(code))),
            };
            #[cfg(any(test, feature = "test-util"))]
            vm::bt::note_lean(p.utf);
            proof {
                // `exec_lean_range`'s `wt_outcome` at `q`, with no partial
                // matching: the attempt's path ends at `end`.
                if wt_prog(&prog.program()) {
                    assert(matched(&prog.program(), subject@, q as int, end as int));
                }
            }
            let rep = MatchReport { status: MatchStatus::Matched, captures, mark: None, startchar: q, leftchar: q, rightchar: end };
            proof {
                assert(rep.startchar == q);
                assert(wt_prog(&prog.program()) ==> exists|e: int| #[trigger] matched(&prog.program(), subject@, rep.startchar as int, e));
            }
            Some(Ok(rep))
        },
        Some(_) => {
            #[cfg(any(test, feature = "test-util"))]
            vm::bt::note_lean(p.utf);
            Some(Ok(nomatch))
        },
        None => None,
    }
}

/// A compact copy of an anchored gate's reject test: the minimum length
/// and the lead's first two chunks ([`Lead::want`], [`Lead::mask`]), for a
/// cache entry that sits next to the pattern's key (the C API's match data
/// cache), so a call the copy rules out reads none of the pattern's own
/// lines (#1337). A chunk it does not copy is all ones in both words,
/// which every subject word fits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuickGate {
    pub want: [u64; 2],
    pub mask: [u64; 2],
    pub min_length: u32,
}

impl QuickGate {
    /// The copy holds for `g`: `g`'s checks apply directly, `g` is
    /// anchored, its lead skips no lookbehind, the minimum length is at
    /// most `g`'s, and each chunk is `g`'s first two chunks' or one every
    /// word fits.
    pub(crate) open spec fn copies<U>(&self, g: Gate<U>) -> bool {
        &&& g.on
        &&& g.anchored
        &&& !g.lead.behind
        &&& g.lead.words_ok()
        &&& self.min_length as int <= g.min_length
        &&& forall|k: int| 0 <= k < 2 ==> {
            ||| (#[trigger] self.want@[k] == u64::MAX && self.mask@[k] == u64::MAX)
            ||| (g.lead.wide@[k] && self.want@[k] == g.lead.want@[k] && self.mask@[k] == g.lead.mask@[k])
        }
    }

    /// The copy of `gate`'s reject test, when the gate is anchored and has
    /// a lead compared a word at a time from its first unit.
    pub(crate) fn of<U: CodeUnit>(gate: &Gate<U>) -> (r: Option<QuickGate>)
        requires
            gate.lead.words_ok(),
        ensures
            r matches Some(q) ==> q.copies(*gate),
    {
        let lead = &gate.lead;
        if !gate.on || !gate.anchored || lead.len == 0 || lead.behind || !lead.wide[0] {
            return None;
        }
        let (w1, m1) = if lead.len > 8 && lead.wide[1] {
            (lead.want[1], lead.mask[1])
        } else {
            (u64::MAX, u64::MAX)
        };
        // A smaller minimum length rules out fewer calls.
        #[allow(clippy::cast_possible_truncation)] // at most u32::MAX here
        let min_length = if gate.min_length > u32::MAX as usize {
            u32::MAX
        } else {
            gate.min_length as u32
        };
        let q = QuickGate { want: [lead.want[0], w1], mask: [lead.mask[0], m1], min_length };
        proof {
            assert forall|k: int| 0 <= k < 2 implies {
                ||| (#[trigger] q.want@[k] == u64::MAX && q.mask@[k] == u64::MAX)
                ||| (gate.lead.wide@[k] && q.want@[k] == gate.lead.want@[k] && q.mask@[k] == gate.lead.mask@[k])
            } by {
                if k == 0 {
                    assert(q.want@[0] == lead.want@[0] && q.mask@[0] == lead.mask@[0]);
                } else {
                    assert(k == 1 && q.want@[1] == w1 && q.mask@[1] == m1);
                }
            }
        }
        Some(q)
    }

    /// Whether the copy rules out every match of a call at `start` for
    /// every gate it copies ([`Gate::rules_out`]), under the conditions
    /// [`Gate::rejects`] takes the lead under: no partial matching, no
    /// offset limit, the build's heap limit or above, and match and depth
    /// limits of at least [`LEAD_LIMIT`]. A subject shorter than the
    /// minimum length, or whose first eight or sixteen units do not fit
    /// the copied chunks, is ruled out; any other call is left to the
    /// gate.
    #[inline(always)]
    pub fn rejects<U: CodeUnit>(&self, subject: &[U], start: usize, options: &MatchOptions) -> (r: bool)
        ensures
            r ==> quick_rules_out(*self, subject@, start as int),
    {
        let limits = &options.limits;
        if options.options & (PARTIAL_HARD | PARTIAL_SOFT) != 0 || limits.heap_limit < crate::defaults::HEAP_LIMIT
            || limits.match_limit < LEAD_LIMIT || limits.depth_limit < LEAD_LIMIT || limits.offset_limit
            != crate::options::UNSET {
            return false;
        }
        // (`subject.get(start..)`.)
        let hay: &[U] = match vm::exec::suffix(subject, start) {
            Some(h) => h,
            None => return false,
        };
        if hay.len() < self.min_length as usize {
            proof {
                assert forall|g: Gate<U>| #[trigger] self.copies(g) implies g.rules_out(subject@, start as int) by {
                    assert forall|p: Program<U>, at: int, e: int|
                        #[trigger] g.sound_for(p) && start <= at <= subject@.len() && (g.anchored ==> at
                            == start) implies !#[trigger] matched(&p, subject@, at, e) by {
                        if matched(&p, subject@, at, e) {
                            assert(at + g.min_length <= e <= subject@.len());
                        }
                    }
                }
            }
            return true;
        }
        let bytes = match as_bytes(hay) {
            Some(b) => b,
            None => return false,
        };
        let mut k: usize = 0;
        while k < 2
            invariant
                k <= 2,
                bytes@.len() == hay@.len(),
                hay@ == subject@.subrange(start as int, subject@.len() as int),
                start <= subject@.len(),
                forall|i: int| 0 <= i < hay@.len() ==> bytes@[i] as u32 == #[trigger] hay@[i].spec_value(),
            decreases 2 - k,
        {
            if bytes.len() < 8 * k + 8 {
                return false;
            }
            let w = word_le(bytes, 8 * k);
            let m = self.mask[k];
            let v = self.want[k];
            if (w | m) != v {
                proof {
                    self.lemma_chunk_rules_out(subject@, start as int, hay@, bytes@, k as int, w);
                }
                return true;
            }
            k += 1;
        }
        false
    }

    /// A subject whose rest from `start` (`hay`, as `bytes`) does not fit
    /// chunk `k` of the copy, at word `w`, is ruled out by every gate the
    /// copy holds for.
    proof fn lemma_chunk_rules_out<U: CodeUnit>(&self, s: Seq<U>, start: int, hay: Seq<U>, bytes: Seq<u8>, k: int, w: u64)
        requires
            0 <= k < 2,
            0 <= start <= s.len(),
            hay == s.subrange(start, s.len() as int),
            bytes.len() == hay.len(),
            8 * k + 8 <= bytes.len(),
            forall|i: int| 0 <= i < hay.len() ==> bytes[i] as u32 == #[trigger] hay[i].spec_value(),
            forall|j: int| 0 <= j < 8 ==> #[trigger] byte_of(w, j) == bytes[8 * k + j] as u64,
            (w | self.mask@[k]) != self.want@[k],
        ensures
            forall|g: Gate<U>| #[trigger] self.copies(g) ==> g.rules_out(s, start),
    {
        let m = self.mask@[k];
        let v = self.want@[k];
        lemma_word_bytes(w, m, v);
        let j = choose|j: int| 0 <= j < 8 && !((byte_of(w, j) | byte_of(m, j)) == byte_of(v, j));
        assert forall|g: Gate<U>| #[trigger] self.copies(g) implies g.rules_out(s, start) by {
            if m == u64::MAX && v == u64::MAX {
                assert((w | 0xffff_ffff_ffff_ffffu64) == 0xffff_ffff_ffff_ffffu64) by (bit_vector);
            }
            assert(g.lead.wide@[k] && v == g.lead.want@[k] && m == g.lead.mask@[k]);
            let pos = 8 * k + j;
            assert(encodes(g.lead.units@[pos], pos < g.lead.len, byte_of(m, j), byte_of(v, j)));
            let x = bytes[pos];
            lemma_byte_test(g.lead.units@[pos], pos < g.lead.len, byte_of(m, j), byte_of(v, j), x);
            assert((x as u64 | byte_of(m, j)) == (byte_of(w, j) | byte_of(m, j)));
            assert(pos < g.lead.len && !pair_has(g.lead.units@[pos], x as u32));
            assert(!g.lead.spec_fits_at(bytes, pos));
            assert(!g.lead.spec_fits(bytes));
            g.lemma_lead_rules_out(s, start, hay, bytes);
        }
    }
}

/// Every gate copy `q` holds for ([`QuickGate::copies`]) rules out every
/// match of a call on `s` at `start` ([`Gate::rules_out`]): what
/// [`QuickGate::rejects`] establishes.
pub closed spec fn quick_rules_out<U: CodeUnit>(q: QuickGate, s: Seq<U>, start: int) -> bool {
    forall|g: Gate<U>| #[trigger] q.copies(g) ==> g.rules_out(s, start)
}
} // verus!

#[cfg(test)]
impl<U> Gate<U> {
    /// How many leading units the lead compares (0: no lead).
    pub(crate) fn lead_len(&self) -> usize {
        self.lead.len
    }
}

#[cfg(test)]
thread_local! {
    /// How many of this thread's lazy searches the VM stopped at the first
    /// fragment's end (`vm::exec::LAZY_END`, #634).
    static LAZY_ENDS: Cell<u32> = const { Cell::new(0) };
}

/// Counts a lazy search the VM stopped at the first fragment's end.
#[cfg(test)]
fn note_lazy_end() {
    LAZY_ENDS.with(|c| c.set(c.get() + 1));
}

#[cfg(any(test, feature = "test-util"))]
thread_local! {
    /// Inside [`without_boundary_skip`].
    static BOUNDARY_OFF: Cell<bool> = const { Cell::new(false) };
}

/// [`boundary_off`] in a test build: this thread's switch.
#[cfg(any(test, feature = "test-util"))]
#[inline(always)]
fn boundary_off() -> bool {
    BOUNDARY_OFF.with(Cell::get)
}

/// Runs `f` with the start-position loop running every attempt a leading
/// `\b` fails ([`Boundary`]) on this thread, for the tests that compare
/// matches with and without that skip. Built only with the `test-util`
/// feature.
#[doc(hidden)]
#[cfg(any(test, feature = "test-util"))]
pub fn without_boundary_skip<R>(f: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            BOUNDARY_OFF.with(|off| off.set(self.0));
        }
    }
    let _restore = Restore(BOUNDARY_OFF.with(|off| off.replace(true)));
    f()
}

#[cfg(test)]
impl<U: CodeUnit> Search<'_, U> {
    /// [`Search::run_with`] for an attempt closure.
    fn run(
        &self,
        first: Fragment,
        mut attempt: impl FnMut(&Input<'_, U>, &Bounds) -> Tried,
    ) -> Result<SearchResult, i32> {
        self.run_uncounted(first, &mut attempt)
    }
}

/// Scripted attempts, for the tests.
#[cfg(test)]
impl<U: CodeUnit, F: FnMut(&Input<'_, U>, &Bounds) -> Tried> Attempt<U> for F {
    #[inline(always)]
    fn attempt(&mut self, input: &Input<'_, U>, bounds: &Bounds) -> Tried {
        self(input, bounds)
    }

    fn may_range(&self) -> bool {
        false
    }

    fn range(&mut self, _: &Input<'_, U>, _: &Bounds, _: usize) -> Option<(usize, Tried)> {
        None
    }
}

/// [`run_traced`]'s closure as a [`Trace`].
#[cfg(any(test, feature = "test-util"))]
struct TraceFn<'t>(&'t mut dyn FnMut(usize));

#[cfg(any(test, feature = "test-util"))]
impl Trace for TraceFn<'_> {
    #[inline(always)]
    fn at(&mut self, at: usize) {
        (self.0)(at)
    }
}

/// [`run`], calling `trace` with the start of each attempt before it runs
/// (where upstream's callouts report `start_match`), so tests can compare
/// the start positions with upstream's callout traces. Built only with the
/// `test-util` feature.
// Outside `verus!`: Verus rejects a `dyn FnMut` (verus/theorems/DR1.md).
#[allow(clippy::too_many_arguments)]
#[cfg(any(test, feature = "test-util"))]
pub fn run_traced<U: CodeUnit>(
    pattern: &Pattern<'_, U>,
    subject: &[U],
    start_offset: usize,
    options: &MatchOptions,
    state: &mut MatchState,
    ovector: &mut [usize],
    callout: Option<&mut dyn CalloutHandler<U>>,
    trace: &mut dyn FnMut(usize),
) -> Result<MatchReport, MatchError> {
    run_with_trace(
        pattern,
        subject,
        start_offset,
        options,
        state,
        ovector,
        callout,
        Some(&mut TraceFn(trace)),
    )
}

#[cfg(test)]
thread_local! {
    /// [`first_step`] for tests, which make it short to run the steps that
    /// find the end within what they read.
    static FIRST_STEP: std::cell::Cell<usize> = const { std::cell::Cell::new(64) };
}

/// The length of a [`Horizon`]'s first chunk, for the tests.
#[cfg(test)]
fn first_step() -> usize {
    FIRST_STEP.with(std::cell::Cell::get)
}

verus! {


/// `hay` as bytes in the 8-bit library, `None` in the others, so the
/// generic scans can call `memchr` and the prefilter for `u8` (design 4.9
/// rule 4) without `unsafe` ([`CodeUnit::as_bytes`]).
#[inline]
pub(crate) fn as_bytes<U: CodeUnit>(hay: &[U]) -> (r: Option<&[u8]>)
    ensures
        r matches Some(b) ==> {
            &&& U::WIDTH == Width::W8
            &&& b@.len() == hay@.len()
            &&& forall|i: int| 0 <= i < hay@.len() ==> b@[i] as u32 == #[trigger] hay@[i].spec_value()
        },
{
    U::as_bytes(hay)
}

} // verus!

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/driver.rs"]
mod kani_proofs;

#[cfg(test)]
mod tests {
    // The one-load word (S-so1-1) is the verified one.
    #[test]
    fn word_le_is_word_at() {
        let hay: Vec<u8> = (0..40u8).map(|i| i.wrapping_mul(97) ^ 0x5a).collect();
        for i in 0..=hay.len() - 8 {
            assert_eq!(super::word_le(&hay, i), super::word_at(&hay, i), "{i}");
        }
    }

    use super::*;
    use cg_pcre2_syntax::utf;

    /// C-locale tables with a Latin-1-like case block: each of 0xc0..=0xde
    /// but 0xd7 pairs with the unit 0x20 above it, by `fcc` both ways and
    /// with one `lcc` for the pair, as `pcre2_maketables` gives under a
    /// Latin-1 locale.
    fn latin1_pairs() -> [u8; crate::tables::TABLES_LENGTH] {
        let mut t = crate::maketables::build(&crate::maketables::CLocale);
        for up in 0xc0u8..=0xde {
            if up == 0xd7 {
                continue;
            }
            let low = up + 0x20;
            t[up as usize] = low;
            t[low as usize] = low;
            t[256 + up as usize] = low;
            t[256 + low as usize] = up;
        }
        t
    }

    // #1314: tables whose every `lcc` class is its `fcc` pair, flipping
    // back, mark no unit, so each start-of-match fact the study finds
    // survives `StartOpt::from_facts` (ABI-041).
    #[test]
    fn regular_tables_keep_every_start_fact() {
        for bytes in [
            crate::maketables::build(&crate::maketables::CLocale),
            latin1_pairs(),
        ] {
            let tables = crate::tables::Tables::from_bytes(&bytes);
            assert!(!tables.is_default());
            assert_eq!(unsure_units(&tables), [false; 256]);
            let mut co = crate::options::CompileOptions::with_options(0);
            co.tables = Some(std::sync::Arc::new(bytes));
            let (mut firsts, mut reqs, mut bitmaps) = (0, 0, 0);
            for pattern in [
                &br"(?i)\xc9"[..],
                br"x\xc9",
                br"(?i)x\xc9",
                br"[\xc9z]",
                br"(?i)[\xc9z]",
                br"[\xc9\xe9z]",
            ] {
                let name = String::from_utf8_lossy(pattern);
                let re = crate::regex::Regex::<u8>::new_tiered_up(pattern, &co)
                    .unwrap_or_else(|e| panic!("{name}: {e:?}"));
                let facts = re.program().facts();
                let opt = StartOpt::<u8>::from_facts(facts, &tables, false, false);
                assert_eq!(
                    opt.first.is_some(),
                    facts.first_unit.is_some(),
                    "{name} first"
                );
                assert_eq!(opt.req.is_some(), facts.req_unit.is_some(), "{name} req");
                let bitmap_wanted =
                    facts.first_unit.is_none() && !facts.startline && facts.start_bitmap.is_some();
                assert_eq!(opt.bitmap.is_some(), bitmap_wanted, "{name} bitmap");
                firsts += usize::from(opt.first.is_some());
                reqs += usize::from(opt.req.is_some());
                bitmaps += usize::from(opt.bitmap.is_some());
            }
            // Each kind of fact is there to keep.
            assert!(
                firsts > 0 && reqs > 0 && bitmaps > 0,
                "{firsts} {reqs} {bitmaps}"
            );
        }
    }

    // #1345: the lean entry refuses a program with a lookaround
    // (`vm::bt::has_look`), so a call skips the start scan the lean search
    // would waste; each pattern here is otherwise one it takes: unanchored,
    // no refused option or newline, and `vm::exec::fixed_sum` some.
    #[test]
    fn lean_words_refuse_a_lookaround() {
        let co = crate::options::CompileOptions::with_options(0);
        let takes = |pattern: &[u8]| -> bool {
            let name = String::from_utf8_lossy(pattern);
            let re = crate::regex::Regex::<u8>::new_tiered_up(pattern, &co)
                .unwrap_or_else(|e| panic!("{name}: {e:?}"));
            let compiled = re.program();
            let prog = compiled
                .vm()
                .unwrap_or_else(|| panic!("{name}: no VM program"));
            let facts = compiled.facts();
            let p = prog.as_program();
            assert!(!facts.anchored, "{name}");
            assert!(crate::vm::exec::fixed_sum(p).is_some(), "{name}");
            LeanWords::new(facts, prog).takes
        };
        // The control: no lookaround, taken.
        assert!(takes(b"ab"));
        // A one-step lookaround (`spec::look1_at`) and a lookaround of a
        // group, each refused.
        for pattern in [
            &b"a(?=b)"[..],
            b"a(?!b)c",
            b"a(?<=a)b",
            b"a(?=bc)",
            b"a(?!b+c)d",
        ] {
            assert!(!takes(pattern), "{}", String::from_utf8_lossy(pattern));
        }
        // An atomic group's `AtomicStart` (BT-group), refused too.
        for pattern in [&b"a(?>bc|b)d"[..], b"a(?>b|c)"] {
            assert!(!takes(pattern), "{}", String::from_utf8_lossy(pattern));
        }
    }

    std::thread_local! {
        /// The steps of FIRSTLINE's walk to the first newline
        /// (`StartScan::first_line_end`) this thread has run.
        static WALK_STEPS: Cell<usize> = const { Cell::new(0) };
    }

    /// Counts one step of `first_line_end`'s walk.
    pub(super) fn note_walk_step() {
        WALK_STEPS.with(|c| c.set(c.get() + 1));
    }

    /// The walk steps this thread has run so far.
    fn walk_steps() -> usize {
        WALK_STEPS.with(Cell::get)
    }

    // The 8-bit values these tests were written with.
    const CR: u8 = 0x0d;
    const LF: u8 = 0x0a;
    const REQ_CU_MAX: usize = 5000;

    #[test]
    fn lead_fits_its_units() {
        let mut lead = Lead::default();
        // No lead: every subject fits.
        assert!(lead.fits(b""));
        // A caseless `/ab`: a pair at each letter.
        for (a, b) in [(b'/', b'/'), (b'A', b'a'), (b'B', b'b')] {
            assert!(lead.push(a, b));
        }
        assert_eq!(lead.len, 3);
        assert!(lead.fits(b"/aBc") && lead.fits(b"/AB"));
        assert!(!lead.fits(b"/ac") && !lead.fits(b"/a"));
        // It holds at most `LEAD_MAX` positions.
        let mut lead = Lead::default();
        for _ in 0..LEAD_MAX {
            assert!(lead.push(b'x', b'x'));
        }
        assert!(!lead.push(b'x', b'x'));
        assert_eq!(lead.len, LEAD_MAX);
    }

    /// A lead of `pairs`, sealed.
    fn sealed(pairs: &[(u8, u8)]) -> Lead {
        let mut lead = Lead::default();
        for &(a, b) in pairs {
            assert!(lead.push(a, b));
        }
        lead.seal()
    }

    /// `hay` starts with units the lead allows, compared a unit at a time
    /// (`spec_fits`).
    fn fits_unitwise(lead: &Lead, hay: &[u8]) -> bool {
        (0..lead.len).all(|i| {
            let (a, b) = lead.units[i];
            hay.get(i).is_some_and(|&c| c == a || c == b)
        })
    }

    /// Subjects around `lead`: each case pattern of its pairs, then each
    /// of those cut short at every length, with a unit it does not allow
    /// at each position, and with units after it.
    fn subjects_around(lead: &Lead) -> Vec<Vec<u8>> {
        let n = lead.len;
        let mut out = Vec::new();
        for pick in [0u32, !0, 0x5555_5555, 0xaaaa_aaaa, 0x0f0f_0f0f, 0x0000_ffff] {
            let base: Vec<u8> = (0..n)
                .map(|i| {
                    let (a, b) = lead.units[i];
                    if pick >> i & 1 == 0 { a } else { b }
                })
                .collect();
            for cut in 0..n {
                out.push(base[..cut].to_vec());
            }
            for i in 0..n {
                let (a, b) = lead.units[i];
                let mut c = a.wrapping_add(1);
                while c == a || c == b {
                    c = c.wrapping_add(1);
                }
                let mut bad = base.clone();
                bad[i] = c;
                out.push(bad.clone());
                bad.extend_from_slice(b"tail");
                out.push(bad);
            }
            let mut long = base.clone();
            long.extend_from_slice(b"/rest/of/the/subject");
            out.push(long);
            out.push(base);
        }
        out
    }

    // `occurs` finds a start that fits exactly where some start does, from
    // whichever position it searches: the rare one `seal` picks (the `X` of
    // `EXPORT_SYMBOL`, past its first unit), every other one, and one out
    // of range, which searches the first.
    #[test]
    fn lead_occurs_from_any_position() {
        let exact = sealed(&b"EXPORT_SYMBOL".iter().map(|&c| (c, c)).collect::<Vec<_>>());
        assert_ne!(exact.rare, 0);
        assert_eq!(exact.units[exact.rare], (b'X', b'X'));
        let caseless = sealed(
            &b"linux/"
                .iter()
                .map(|&c| (c, c.to_ascii_uppercase()))
                .collect::<Vec<_>>(),
        );
        let mut hays: Vec<Vec<u8>> = Vec::new();
        for lead in [&exact, &caseless] {
            for mut s in subjects_around(lead) {
                hays.push(s.clone());
                s.insert(0, b'E');
                s.insert(0, b'l');
                hays.push(s.clone());
                s.extend_from_slice(b"EXPORT_SYMBOLlinux/");
                hays.push(s);
            }
        }
        hays.push(b"EXPORT_SYMBO".to_vec());
        hays.push(b"xxEXPORT_SYMBOL_GPL(foo)".to_vec());
        hays.push(b"#include <LINUX/x.h>".to_vec());
        hays.push(Vec::new());
        for lead in [exact, caseless] {
            for rare in 0..=lead.len {
                let l = Lead { rare, ..lead };
                for h in &hays {
                    let want = (0..=h.len()).any(|q| fits_unitwise(&l, &h[q..]));
                    assert_eq!(
                        l.occurs(h),
                        want,
                        "rare {rare}: {:?}",
                        String::from_utf8_lossy(h)
                    );
                }
            }
        }
    }

    // A sealed caseless lead compares each 8-position chunk a word at a
    // time and lets either case through at every letter.
    #[test]
    fn sealed_lead_fits_either_case() {
        let pairs: Vec<(u8, u8)> = b"/static/assets/v"
            .iter()
            .map(|&c| (c, c.to_ascii_uppercase()))
            .collect();
        let lead = sealed(&pairs);
        for s in [
            &b"/STATIC/ASSETS/V"[..],
            b"/static/assets/v",
            b"/StAtIc/aSsEtS/Vx.css",
        ] {
            assert!(lead.fits(s), "{s:?}");
        }
        for s in [
            &b"/STATIC/ASSETS_V"[..],
            b"/static/assets/w",
            b"/STATIC/ASSETS/",
            b"/sta@ic/assets/v",
        ] {
            assert!(!lead.fits(s), "{s:?}");
        }
        let (mut fit, mut miss) = (0, 0);
        for s in subjects_around(&lead) {
            let want = fits_unitwise(&lead, &s);
            assert_eq!(lead.fits(&s), want, "{s:?}");
            if want { fit += 1 } else { miss += 1 }
        }
        assert!(fit > 0 && miss > 0, "fit {fit}, miss {miss}");
        // Which chunks are compared a word at a time (a chunk past the
        // lead allows every unit).
        assert_eq!((lead.len, lead.wide), (16, [true; LEAD_CHUNKS]));
    }

    // A pair that differs in more than bit 5, as locale tables from
    // `pcre2_maketables` can give (ISO 8859-2's A with ogonek, 0xa1 and
    // 0xb1), leaves its chunk compared a unit at a time, and the other
    // chunks a word at a time.
    #[test]
    fn seal_compares_other_pairs_a_unit_at_a_time() {
        let mut pairs = vec![(0xa1, 0xb1)];
        pairs.extend(b"bcdefgh".iter().map(|&c| (c, c)));
        pairs.extend(b"ijklmnop".iter().map(|&c| (c, c.to_ascii_uppercase())));
        pairs.push((b'q', b'Q'));
        let lead = sealed(&pairs);
        for s in [&b"\xa1bcdefghIJKLMNOPq"[..], b"\xb1bcdefghijklmnopQ/x"] {
            assert!(lead.fits(s), "{s:?}");
        }
        for s in [
            &b"\xa0bcdefghijklmnopq"[..],
            b"\xe1bcdefghijklmnopq",
            b"\xb1bcdefgXijklmnopq",
        ] {
            assert!(!lead.fits(s), "{s:?}");
        }
        let (mut fit, mut miss) = (0, 0);
        for s in subjects_around(&lead) {
            let want = fits_unitwise(&lead, &s);
            assert_eq!(lead.fits(&s), want, "{s:?}");
            if want { fit += 1 } else { miss += 1 }
        }
        assert!(fit > 0 && miss > 0, "fit {fit}, miss {miss}");
        // Which chunks are compared a word at a time (a chunk past the
        // lead allows every unit).
        assert_eq!((lead.len, lead.wide), (17, [false, true, true, true]));
    }

    fn search(subject: &[u8]) -> Search<'_> {
        Search {
            subject,
            start_offset: 0,
            utf: false,
            allow_invalid: false,
            unchecked_utf: false,
            anchored: false,
            firstline: false,
            crlf_advance: false,
            newline: Newline::Lf,
            start_opt: StartOpt::default(),
            boundary: None,
            bumpalong_limit: UNSET,
            prefilter: None,
            partial: PartialMode::Off,
            empty_partial: false,
            flags: ExecFlags::default(),
        }
    }

    fn whole(subject: &[u8]) -> Fragment {
        Fragment {
            start: 0,
            end: subject.len(),
            floor: 0,
            notbol: false,
            noteol: false,
        }
    }

    /// Runs `s` over `first` with scripted outcomes (by attempt number,
    /// then `NoMatch`), returning the start positions and the ends tried
    /// and the result. A `Partial` outcome reached the end.
    fn script(
        s: &Search<'_>,
        first: Fragment,
        outcomes: &[(Outcome, Option<u32>)],
    ) -> (Vec<(usize, usize)>, Result<SearchResult, i32>) {
        let soft: Vec<_> = outcomes.iter().map(|&(o, m)| (o, m, false)).collect();
        script_soft(s, first, &soft)
    }

    /// [`script`] where each outcome also says whether the attempt reached
    /// the end (always for `Partial`).
    fn script_soft(
        s: &Search<'_>,
        first: Fragment,
        outcomes: &[(Outcome, Option<u32>, bool)],
    ) -> (Vec<(usize, usize)>, Result<SearchResult, i32>) {
        let mut tried = Vec::new();
        let r = s.run(first, |input, bounds| {
            assert_eq!(input.subject, s.subject);
            tried.push((input.at, bounds.end.unwrap_or(input.subject.len())));
            let (outcome, mark, hit_end) =
                outcomes
                    .get(tried.len() - 1)
                    .copied()
                    .unwrap_or((Outcome::NoMatch, None, false));
            Tried {
                outcome,
                mark,
                inspected: Inspected {
                    left: input.at,
                    right: input.at,
                    hit_end: hit_end || matches!(outcome, Outcome::Partial { .. }),
                },
            }
        });
        (tried, r)
    }

    fn hit(at: usize, end: usize) -> Hit {
        Hit {
            at,
            end,
            inspected: Inspected {
                left: at,
                right: at,
                hit_end: false,
            },
        }
    }

    fn ats(tried: &[(usize, usize)]) -> Vec<usize> {
        tried.iter().map(|t| t.0).collect()
    }

    #[test]
    fn skip_moves_the_next_start_forward_only() {
        let s = search(b"abcdef");
        let (tried, r) = script(&s, whole(b"abcdef"), &[(Outcome::Skip { to: 4 }, None)]);
        assert_eq!(ats(&tried), [0, 4, 5, 6]);
        assert_eq!(r.map(|f| f.result), Ok(None));
        // A SKIP to the attempt's own start (or before) advances by one.
        let (tried, _) = script(
            &s,
            whole(b"abcdef"),
            &[(Outcome::NoMatch, None), (Outcome::Skip { to: 1 }, None)],
        );
        assert_eq!(ats(&tried), [0, 1, 2, 3, 4, 5, 6]);
    }

    #[test]
    fn commit_ends_the_search_prune_advances() {
        let s = search(b"abc");
        let (tried, r) = script(
            &s,
            whole(b"abc"),
            &[(Outcome::Prune, None), (Outcome::Commit, None)],
        );
        assert_eq!(ats(&tried), [0, 1]);
        assert_eq!(r.map(|f| f.result), Ok(None));
    }

    #[test]
    fn commit_in_an_invalid_utf_fragment_goes_on_to_the_next() {
        let subject = b"ab\xffcd";
        let s = Search {
            utf: true,
            allow_invalid: true,
            ..search(subject)
        };
        let first = Fragment {
            start: 0,
            end: 2,
            floor: 0,
            notbol: false,
            noteol: true,
        };
        let (tried, _) = script(&s, first, &[(Outcome::Commit, None)]);
        // Attempt at 0 in "ab" commits; the next fragment "cd" starts at 3.
        assert_eq!(tried, [(0, 2), (3, 5), (4, 5), (5, 5)]);
    }

    #[test]
    fn errors_stop_the_search() {
        let s = search(b"abc");
        let (tried, r) = script(
            &s,
            whole(b"abc"),
            &[
                (Outcome::NoMatch, None),
                (Outcome::Error(codes::ERROR_MATCHLIMIT), None),
            ],
        );
        assert_eq!(ats(&tried), [0, 1]);
        assert_eq!(r, Err(codes::ERROR_MATCHLIMIT));
        // Negative: a partial outcome without `hit_end` is a broken
        // invariant.
        let r = s.run(whole(b"abc"), |input, _| Tried {
            outcome: Outcome::Partial { start: 0, end: 3 },
            mark: None,
            inspected: Inspected {
                left: input.at,
                right: input.at,
                hit_end: false,
            },
        });
        assert_eq!(r, Err(INTERNAL));
        // An error wins over a partial match found earlier.
        let soft = Search {
            partial: PartialMode::Soft,
            ..s
        };
        let (_, r) = script_soft(
            &soft,
            whole(b"abc"),
            &[
                (Outcome::NoMatch, None, true),
                (Outcome::Error(codes::ERROR_MATCHLIMIT), None, false),
            ],
        );
        assert_eq!(r, Err(codes::ERROR_MATCHLIMIT));
    }

    fn partial_at(at: usize, end: usize) -> Option<Found> {
        Some(Found::Partial(Hit {
            at,
            end,
            inspected: Inspected {
                left: at,
                right: at,
                hit_end: true,
            },
        }))
    }

    #[test]
    fn soft_partial_is_the_first_one_unless_something_matches() {
        let s = Search {
            partial: PartialMode::Soft,
            ..search(b"abcd")
        };
        let (tried, r) = script_soft(
            &s,
            whole(b"abcd"),
            &[
                (Outcome::NoMatch, None, false),
                (Outcome::NoMatch, None, true),
                (Outcome::NoMatch, None, true),
            ],
        );
        assert_eq!(ats(&tried), [0, 1, 2, 3, 4]);
        assert_eq!(r.map(|f| f.result), Ok(partial_at(1, 4)));
        // A complete match later on wins.
        let (_, r) = script_soft(
            &s,
            whole(b"abcd"),
            &[
                (Outcome::NoMatch, None, true),
                (Outcome::Match { start: 1, end: 2 }, None, false),
            ],
        );
        assert_eq!(r.map(|f| f.result), Ok(Some(Found::Match(hit(1, 2)))));
        // COMMIT ends the search, but the partial match stands, with the
        // last mark seen.
        let (tried, r) = script_soft(
            &s,
            whole(b"abcd"),
            &[
                (Outcome::NoMatch, Some(1), true),
                (Outcome::Commit, Some(2), false),
            ],
        );
        assert_eq!(ats(&tried), [0, 1]);
        let r = r.unwrap_or_else(|e| panic!("{e}"));
        assert_eq!((r.result, r.nomatch_mark), (partial_at(0, 4), Some(2)));
    }

    #[test]
    fn hard_partial_stops_the_search() {
        let s = Search {
            partial: PartialMode::Hard,
            ..search(b"abcd")
        };
        let (tried, r) = script(
            &s,
            whole(b"abcd"),
            &[
                (Outcome::NoMatch, None),
                (Outcome::Partial { start: 1, end: 4 }, Some(3)),
            ],
        );
        assert_eq!(ats(&tried), [0, 1]);
        let r = r.unwrap_or_else(|e| panic!("{e}"));
        assert_eq!((r.result, r.nomatch_mark), (partial_at(1, 4), Some(3)));
    }

    #[test]
    fn partial_in_an_invalid_utf_fragment_is_dropped() {
        let subject = b"ab\xffcd\xfeef";
        let s = Search {
            utf: true,
            allow_invalid: true,
            partial: PartialMode::Hard,
            ..search(subject)
        };
        let first = Fragment {
            start: 0,
            end: 2,
            floor: 0,
            notbol: false,
            noteol: true,
        };
        let partial = (Outcome::Partial { start: 0, end: 2 }, None);
        let (tried, r) = script(&s, first, &[partial, partial, partial]);
        // Each fragment stops at its partial match; only the last one's is
        // reported. The VM sees each fragment's end and floor.
        assert_eq!(tried, [(0, 2), (3, 5), (6, 8)]);
        assert_eq!(r.map(|f| f.result), Ok(partial_at(6, 8)));
        let (_, r) = script(&s, first, &[partial, partial]);
        assert_eq!(r.map(|f| f.result), Ok(None));
        let mut floors = Vec::new();
        let _ = s.run(first, |input, bounds| {
            floors.push((input.at, bounds.floor));
            Tried {
                outcome: Outcome::NoMatch,
                mark: None,
                inspected: Inspected::default(),
            }
        });
        assert_eq!(floors[..3], [(0, 0), (1, 0), (2, 0)]);
        assert_eq!(
            floors[3..],
            [(3, 3), (4, 3), (5, 3), (6, 6), (7, 6), (8, 6)]
        );
    }

    #[test]
    fn nomatch_mark_is_the_last_one_seen() {
        let s = search(b"abc");
        let (_, r) = script(
            &s,
            whole(b"abc"),
            &[
                (Outcome::NoMatch, Some(1)),
                (Outcome::NoMatch, Some(2)),
                (Outcome::NoMatch, None),
            ],
        );
        assert_eq!(r.map(|f| f.nomatch_mark), Ok(Some(2)));
        let (_, r) = script(&s, whole(b"abc"), &[(Outcome::Commit, Some(3))]);
        assert_eq!(r.map(|f| f.nomatch_mark), Ok(Some(3)));
    }

    #[test]
    fn match_reports_the_attempt_start() {
        let s = search(b"abc");
        let (_, r) = script(
            &s,
            whole(b"abc"),
            &[
                (Outcome::NoMatch, None),
                (Outcome::Match { start: 2, end: 3 }, None),
            ],
        );
        assert_eq!(r.map(|f| f.result), Ok(Some(Found::Match(hit(1, 3)))));
    }

    #[test]
    fn crlf_advance_needs_a_position_after_the_start_offset() {
        let s = Search {
            crlf_advance: true,
            newline: Newline::CrLf,
            start_offset: 1,
            ..search(b"\r\n\r\nx")
        };
        let first = Fragment {
            start: 1,
            ..whole(b"\r\n\r\nx")
        };
        let (tried, _) = script(&s, first, &[]);
        // The start offset itself is tried even though it is an LF after a
        // CR; the LF at 3 is skipped.
        assert_eq!(ats(&tried), [1, 2, 4, 5]);
    }

    #[test]
    fn start_opt_facts_out_of_range_are_ignored() {
        // Negative: a unit that does not fit a code unit turns the
        // optimization off rather than truncating; a huge minimum length
        // ends the search without overflowing.
        let prog = match vm::verify(vm::Program::new(vec![vm::Inst::Match], 0)) {
            Ok(p) => p,
            Err(e) => panic!("{e:?}"),
        };
        let unit = UnitFact {
            unit: 0x161,
            caseless: false,
        };
        let facts = PatternFacts {
            first_unit: Some(unit),
            req_unit: Some(unit),
            min_length: u32::MAX,
            ..PatternFacts::default()
        };
        let opt = StartOpt::new(&facts, &prog);
        assert_eq!((opt.first, opt.req), (None, None));
        let s = Search {
            start_opt: opt,
            ..search(b"abc")
        };
        let (tried, r) = script(&s, whole(b"abc"), &[]);
        assert_eq!((tried, r.map(|f| f.result)), (vec![], Ok(None)));
        // Partial matching ignores the minimum length.
        let s = Search {
            partial: PartialMode::Soft,
            ..s
        };
        let (tried, _) = script(&s, whole(b"abc"), &[]);
        assert_eq!(ats(&tried), [0, 1, 2, 3]);
    }

    #[test]
    fn firstline_walks_the_first_line_once() {
        // WB4: the start scans before the attempts at every start of a
        // long first line walk it once, and each attempt's scan stops
        // where a walk from its own start would.
        let l = 1 << 14;
        let mut subject = vec![b'a'; l];
        subject.extend_from_slice(b"\nz");
        let pos = |s: Start| match s {
            Start::At(a) => Some(a),
            Start::Stop => None,
        };
        for first in [None, Some((b'z', b'z'))] {
            let sc = StartScan {
                start_offset: 0,
                utf: false,
                anchored: false,
                firstline: true,
                newline: Newline::Lf,
                partial: false,
                opt: StartOpt {
                    first,
                    ..StartOpt::default()
                },
            };
            let (mut ff, mut rf, mut line) = ((None, None), None, None);
            // The walk's steps the cached scans run, over all the starts:
            // one per unit of the first line, where walking again from each
            // start would run l(l+1)/2.
            let mut steps = 0;
            for at in 0..=l {
                let before = walk_steps();
                let cached = sc.optimize_cached(&subject, at, &mut ff, &mut rf, &mut line);
                steps += walk_steps() - before;
                let fresh = sc.optimize(&subject, &subject, at, &mut (None, None), &mut None);
                assert_eq!(pos(cached), pos(fresh), "start {at}");
            }
            assert_eq!((steps, line), (l, Some(l)), "first unit {first:?}");
        }
    }

    #[test]
    fn startline_skips_the_lf_of_a_crlf() {
        // After a CR under NEWLINE_ANY/ANYCRLF the start-of-line skip goes
        // past the LF too; under CRLF the newline is the pair, and under
        // CR an LF after it starts a line.
        let subject = b"15\r\nfoo";
        let scan = |newline| StartScan {
            start_offset: 0,
            utf: false,
            anchored: false,
            firstline: false,
            newline,
            partial: false,
            opt: StartOpt {
                startline: true,
                ..StartOpt::default()
            },
        };
        for (newline, want) in [
            (Newline::Any, 4),
            (Newline::AnyCrLf, 4),
            (Newline::CrLf, 4),
            (Newline::Cr, 3),
        ] {
            let got =
                match scan(newline).optimize(subject, subject, 1, &mut (None, None), &mut None) {
                    Start::At(at) => at,
                    Start::Stop => usize::MAX,
                };
            assert_eq!(got, want, "{newline:?}");
        }
        // The start offset itself is tried, even between CR and LF.
        let s = StartScan {
            start_offset: 3,
            ..scan(Newline::Any)
        };
        assert!(matches!(
            s.optimize(subject, subject, 3, &mut (None, None), &mut None),
            Start::At(3)
        ));
    }

    #[test]
    fn multiline_start_never_between_cr_and_lf() {
        // #134: "(*ANYCRLF)(?m)^(.*[^0-9\r\n].*|)$"g on "15\r\nfoo\r\n20"
        // matches only "foo" (libpcre2 10.49), on the VM and on the linear
        // engine. From offset 2 the empty line start between CR and LF is
        // skipped; with NO_START_OPTIMIZE it is not (as upstream).
        use crate::options::{CG_PCRE2_EXTRA_NO_LINEAR, CompileOptions, NO_START_OPTIMIZE};
        use crate::regex::{MatchState, Regex};
        let pattern = b"(*ANYCRLF)(?m)^(.*[^0-9\\r\\n].*|)$";
        let subject = b"15\r\nfoo\r\n20";
        for (options, extra, want) in [
            (0, 0, [4, 7]),
            (0, CG_PCRE2_EXTRA_NO_LINEAR, [4, 7]),
            (NO_START_OPTIMIZE, 0, [3, 3]),
        ] {
            let mut o = CompileOptions::with_options(options);
            o.extra_options = extra;
            let re = Regex::new(pattern, &o).unwrap();
            let mut ov = [0usize; 4];
            let r = re
                .match_at(
                    subject,
                    2,
                    &MatchOptions::default(),
                    &mut MatchState::new(),
                    &mut ov,
                )
                .unwrap();
            assert_eq!(r.status, MatchStatus::Matched);
            assert_eq!(ov[..2], want, "options {options:#x} extra {extra:#x}");
        }
    }

    #[test]
    fn ovector_fill() {
        let mut ov = [7usize; 8];
        let slots = [Some(1), Some(3), None, None, Some(2), Some(3)];
        assert_eq!(fill_ovector(&slots, &mut ov, 3), Ok(3));
        assert_eq!(ov, [1, 3, UNSET, UNSET, 2, 3, 7, 7]);
        // \K in a lookaround: the start can be after the end; it is
        // reported as it is.
        let mut ov = [7usize; 2];
        assert_eq!(
            fill_ovector(&[Some(5), Some(2), Some(1), Some(2)], &mut ov, 5),
            Ok(2)
        );
        assert_eq!(ov, [5, 2]);
        // A half-set pair is unset.
        let mut ov = [7usize; 4];
        assert_eq!(
            fill_ovector(&[Some(0), Some(0), Some(0), None], &mut ov, 0),
            Ok(1)
        );
        assert_eq!(ov, [0, 0, UNSET, UNSET]);
        // Negative: no group 0 is a broken invariant, not a panic.
        assert_eq!(fill_ovector(&[None, None], &mut ov, 0), Err(INTERNAL));
        assert_eq!(fill_ovector(&[], &mut [], 0), Err(INTERNAL));
        // An offset equal to the length is inside the subject. (One past it
        // is ruled out by `fill_ovector`'s precondition, which the VM's
        // attempts establish: OV1, DR1.)
        let mut ov = [7usize; 2];
        assert_eq!(fill_ovector(&[Some(5), Some(5)], &mut ov, 5), Ok(1));
        assert_eq!(ov, [5, 5]);
    }

    #[test]
    fn return_codes() {
        let report = |status, captures| MatchReport {
            status,
            captures,
            mark: None,
            startchar: 0,
            leftchar: 0,
            rightchar: 0,
        };
        assert_eq!(report(MatchStatus::Matched, 3).rc(3), 3);
        assert_eq!(report(MatchStatus::Matched, 3).rc(2), 0);
        assert_eq!(report(MatchStatus::Matched, 1).rc(0), 0);
        assert_eq!(report(MatchStatus::NoMatch, 0).rc(5), codes::ERROR_NOMATCH);
    }

    /// The start scans before #184, byte loops, kept as the reference the
    /// `memchr` scans must agree with.
    fn optimize_bytewise(
        sc: &StartScan,
        subject: &[u8],
        mut at: usize,
        first_found: &mut (Option<usize>, Option<usize>),
        req_found: &mut Option<usize>,
    ) -> Start {
        fn find(hay: &[u8], unit: u8) -> Option<usize> {
            hay.iter().position(|&c| c == unit)
        }
        let opt = &sc.opt;
        let end = subject.len();
        let partial = sc.partial;
        let mut scan_end = end;
        if sc.firstline {
            let mut t = at;
            while t < end && !sc.newline_at(subject, t) {
                t = sc.next_char(subject, t);
            }
            scan_end = t;
        }
        let scan = subject.get(..scan_end).unwrap_or(subject);
        if sc.anchored {
            if opt.first.is_some() || opt.bitmap.is_some() {
                let ok = scan.get(at).is_some_and(|&c| {
                    opt.first.is_some_and(|(a, b)| c == a || c == b)
                        || opt.bitmap.is_some_and(|bits| in_bitmap(&bits, c))
                });
                if !ok {
                    return Start::Stop;
                }
            }
        } else if let Some((a, b)) = opt.first {
            let hay = scan.get(at..).unwrap_or(&[]);
            at = if a == b {
                find(hay, a).map_or(scan_end, |i| at + i)
            } else {
                let cached = |slot: &mut Option<usize>, unit: u8| -> usize {
                    match *slot {
                        Some(p) if at <= p => p,
                        _ => {
                            let p = find(hay, unit).map_or(scan_end, |i| at + i);
                            *slot = Some(p);
                            p
                        }
                    }
                };
                let p1 = cached(&mut first_found.0, a);
                let p2 = cached(&mut first_found.1, b);
                p1.min(p2).min(scan_end)
            };
            if !partial && at >= end {
                return Start::Stop;
            }
        } else if opt.startline {
            if at > sc.start_offset {
                while at < scan_end && !sc.newline_before(subject, at) {
                    at = sc.next_char(scan, at);
                }
                if matches!(sc.newline, Newline::Any | Newline::AnyCrLf)
                    && at < scan_end
                    && at.checked_sub(1).and_then(|i| subject.get(i)) == Some(&CR)
                    && subject.get(at) == Some(&LF)
                {
                    at += 1;
                }
            }
        } else if let Some(bits) = &opt.bitmap {
            let hay = scan.get(at..).unwrap_or(&[]);
            at = hay
                .iter()
                .position(|&c| in_bitmap(bits, c))
                .map_or(scan_end, |i| at + i);
            if !partial && at >= end {
                return Start::Stop;
            }
        }
        if partial {
            return Start::At(at);
        }
        let check_length = end.saturating_sub(at);
        if check_length < opt.min_length {
            return Start::Stop;
        }
        let p = at.saturating_add(usize::from(opt.first.is_some()));
        let req_limit = if sc.anchored {
            REQ_CU_MAX
        } else {
            REQ_CU_MAX * 1000
        };
        if let Some((a, b)) = opt.req
            && req_found.is_none_or(|found| p > found)
            && check_length < req_limit
        {
            let hay = subject.get(p..).unwrap_or(&[]);
            match find(hay, a).or_else(|| find(hay, b)) {
                Some(i) => *req_found = Some(p + i),
                None => return Start::Stop,
            }
        }
        Start::At(at)
    }

    type Optimize = fn(
        &StartScan,
        &[u8],
        usize,
        &mut (Option<usize>, Option<usize>),
        &mut Option<usize>,
    ) -> Start;

    /// The attempts' start positions when every attempt fails, with the
    /// bumpalong loop's FIRSTLINE and anchoring stops.
    fn attempts(sc: &StartScan, subject: &[u8], optimize: Optimize) -> Vec<usize> {
        let (mut first_found, mut req_found) = ((None, None), None);
        let mut at = sc.start_offset;
        let mut starts = Vec::new();
        loop {
            at = match optimize(sc, subject, at, &mut first_found, &mut req_found) {
                Start::At(at) => at,
                Start::Stop => return starts,
            };
            starts.push(at);
            if (sc.firstline && sc.newline_at(subject, at)) || sc.anchored {
                return starts;
            }
            at = sc.next_char(subject, at);
            if at > subject.len() {
                return starts;
            }
        }
    }

    /// xorshift64*: reproducible random tests without a dependency.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
        }
        fn below(&mut self, n: usize) -> usize {
            usize::try_from(self.next() % u64::try_from(n.max(1)).unwrap_or(1)).unwrap_or(0)
        }
        fn pick<T: Copy>(&mut self, items: &[T]) -> T {
            let i = self.below(items.len());
            items[i]
        }
    }

    fn start_opt(
        first: Option<(u8, u8)>,
        startline: bool,
        bitmap: Option<[u8; 32]>,
        req: Option<(u8, u8)>,
        min_length: usize,
    ) -> StartOpt {
        StartOpt {
            first,
            startline,
            bitmap,
            bitmap_units: bitmap.map_or(BitmapUnits::Many, |bits| BitmapUnits::of(&bits)),
            req,
            min_length,
        }
    }

    fn bits(units: &[u8]) -> [u8; 32] {
        let mut bits = [0u8; 32];
        for &c in units {
            bits[usize::from(c / 8)] |= 1 << (c & 7);
        }
        bits
    }

    /// Both scans' attempts for `sc` over `subject`; the new scan also
    /// through the real bumpalong loop.
    fn same_attempts(sc: &StartScan, subject: &[u8]) -> Vec<usize> {
        let old = attempts(sc, subject, optimize_bytewise);
        let new = attempts(sc, subject, |sc, s, at, f, r| sc.optimize(s, s, at, f, r));
        assert_eq!(new, old, "{sc:?} {:?}", String::from_utf8_lossy(subject));
        let s = Search {
            start_offset: sc.start_offset,
            utf: sc.utf,
            anchored: sc.anchored,
            firstline: sc.firstline,
            newline: sc.newline,
            start_opt: sc.opt,
            partial: if sc.partial {
                PartialMode::Soft
            } else {
                PartialMode::Off
            },
            ..search(subject)
        };
        let frag = Fragment {
            start: sc.start_offset,
            ..whole(subject)
        };
        let (tried, _) = script(&s, frag, &[]);
        assert_eq!(
            ats(&tried),
            new,
            "{sc:?} {:?}",
            String::from_utf8_lossy(subject)
        );
        new
    }

    #[test]
    fn bitmap_units() {
        assert_eq!(BitmapUnits::of(&bits(&[])), BitmapUnits::None);
        assert_eq!(BitmapUnits::of(&bits(&[0xff])), BitmapUnits::One(0xff));
        assert_eq!(
            BitmapUnits::of(&bits(&[b'b', 0])),
            BitmapUnits::Two(0, b'b')
        );
        assert_eq!(
            BitmapUnits::of(&bits(&[9, 8, 7])),
            BitmapUnits::Three(7, 8, 9)
        );
        assert!(matches!(
            BitmapUnits::of(&bits(&[1, 2, 3, 4])),
            BitmapUnits::Ranges(_)
        ));
        assert!(matches!(
            BitmapUnits::of(&bits(b"0123456789abcdef")),
            BitmapUnits::Ranges(_)
        ));
        assert!(matches!(
            BitmapUnits::of(&bits(&[0, 1, 2, 127])),
            BitmapUnits::Ranges(_)
        ));
        assert_eq!(BitmapUnits::of(&bits(&[1, 2, 3, 5, 7])), BitmapUnits::Many);
        assert_eq!(BitmapUnits::of(&bits(&[1, 2, 3, 128])), BitmapUnits::Many);
        assert_eq!(BitmapUnits::of(&[0xff; 32]), BitmapUnits::Many);
        // Every unit and every pair, against the bit test.
        for a in 0..=u8::MAX {
            assert_eq!(BitmapUnits::of(&bits(&[a])), BitmapUnits::One(a));
            for b in (a..=u8::MAX).skip(1) {
                let both = BitmapUnits::of(&bits(&[a, b]));
                assert_eq!(both, BitmapUnits::Two(a, b));
            }
        }
        assert_eq!(
            BitmapUnits::of(&bits(&[255, 0, 128])),
            BitmapUnits::Three(0, 128, 255)
        );
    }

    // The word-at-a-time range scan finds the first unit the bitmap has,
    // at every alignment, over random ranges and subjects (every byte
    // value, and runs of the range's edges and their neighbours).
    #[test]
    fn ranges_scan_matches_the_bitmap() {
        let mut rng = Rng(0x2545_f491_4f6c_dd1d);
        for _ in 0..2000 {
            let mut set = Vec::new();
            for _ in 0..1 + rng.below(2) {
                let lo = u8::try_from(rng.below(128)).unwrap_or(0);
                let hi = lo
                    .saturating_add(u8::try_from(rng.below(12)).unwrap_or(0))
                    .min(127);
                set.extend(lo..=hi);
            }
            let map = bits(&set);
            let BitmapUnits::Ranges(ranges) = BitmapUnits::of(&map) else {
                continue;
            };
            let edges: Vec<u8> = set
                .iter()
                .flat_map(|&c| [c.wrapping_sub(1), c, c.wrapping_add(1), c | 0x80])
                .collect();
            let len = rng.below(40);
            let hay: Vec<u8> = (0..len)
                .map(|_| {
                    if rng.below(2) == 0 {
                        u8::try_from(rng.below(256)).unwrap_or(0)
                    } else {
                        rng.pick(&edges)
                    }
                })
                .collect();
            for start in 0..=hay.len() {
                let want = hay[start..].iter().position(|&c| in_bitmap(&map, c));
                assert_eq!(
                    find_in_ranges(&hay[start..], &ranges, &map),
                    want,
                    "{set:?} {:?}",
                    &hay[start..]
                );
            }
        }
    }

    // The memchr scans (#184) make the same attempts as the byte loops
    // before them, over random facts, options and subjects.
    #[test]
    fn memchr_scans_match_the_byte_loops() {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        // Few distinct units, so each one is often absent, present once,
        // at the last byte or repeated; newlines and UTF-8 lead and
        // continuation units for FIRSTLINE, start of line and UTF mode.
        let alphabet = [b'a', b'A', b'b', b'B', b'x', LF, CR, 0xc3, 0xa9, 0x85];
        let pair = |rng: &mut Rng| -> (u8, u8) {
            let a = rng.pick(&alphabet);
            if rng.below(2) == 0 {
                (a, a)
            } else {
                (a, rng.pick(&alphabet))
            }
        };
        let newlines = [
            Newline::Lf,
            Newline::Cr,
            Newline::CrLf,
            Newline::Any,
            Newline::AnyCrLf,
            Newline::Nul,
        ];
        let mut tried = 0usize;
        for _ in 0..20_000 {
            let len = rng.below(40);
            let subject: Vec<u8> = (0..len).map(|_| rng.pick(&alphabet)).collect();
            let first = (rng.below(3) == 0).then(|| pair(&mut rng));
            let startline = first.is_none() && rng.below(4) == 0;
            let bitmap = (first.is_none() && !startline && rng.below(2) == 0).then(|| {
                let n = rng.below(6);
                let units: Vec<u8> = (0..n).map(|_| rng.pick(&alphabet)).collect();
                bits(&units)
            });
            let req = (rng.below(2) == 0).then(|| pair(&mut rng));
            let anchored = rng.below(5) == 0;
            let sc = StartScan {
                start_offset: rng.below(len + 1),
                utf: rng.below(2) == 0,
                anchored,
                firstline: !anchored && rng.below(4) == 0,
                newline: rng.pick(&newlines),
                partial: rng.below(6) == 0,
                opt: start_opt(first, startline, bitmap, req, rng.below(4)),
            };
            tried += same_attempts(&sc, &subject).len();
        }
        assert!(tried > 20_000, "{tried}");
    }

    // At the ends: the unit absent, at the last byte, and the required
    // unit's search within and beyond REQ_CU_MAX.
    #[test]
    fn memchr_scans_at_the_edges() {
        let sc = |first, bitmap: Option<&[u8]>, req, anchored| StartScan {
            start_offset: 0,
            utf: false,
            anchored,
            firstline: false,
            newline: Newline::Lf,
            partial: false,
            opt: start_opt(first, false, bitmap.map(bits), req, 0),
        };
        let caseless = Some((b'h', b'H'));
        let firsts = [Some((b'H', b'H')), caseless];
        for first in firsts {
            assert_eq!(same_attempts(&sc(first, None, None, false), b"xxxx"), []);
            assert_eq!(same_attempts(&sc(first, None, None, false), b"xxxH"), [3]);
            assert_eq!(same_attempts(&sc(first, None, None, false), b""), []);
        }
        assert_eq!(
            same_attempts(&sc(caseless, None, None, false), b"hxHhx"),
            [0, 2, 3]
        );
        for units in [&b"H"[..], b"HW", b"HWZ", b"HWZQ"] {
            let s = sc(None, Some(units), None, false);
            assert_eq!(same_attempts(&s, b"xxxx"), []);
            assert_eq!(same_attempts(&s, b"xxxH"), [3]);
            assert_eq!(same_attempts(&s, b"HxH"), [0, 2]);
        }
        // An empty bitmap matches nothing.
        assert_eq!(same_attempts(&sc(None, Some(b""), None, false), b"ab"), []);
        // The required unit after the first unit, caseless or not, at the
        // last byte or missing.
        let req = Some((b's', b'S'));
        for first in firsts {
            assert_eq!(same_attempts(&sc(first, None, req, false), b"HxxS"), [0]);
            assert_eq!(same_attempts(&sc(first, None, req, false), b"HsHxx"), [0]);
            assert_eq!(same_attempts(&sc(first, None, req, false), b"xxHs"), [2]);
            assert_eq!(same_attempts(&sc(first, None, req, false), b"Hxx"), []);
        }
        // Anchored: searched for only below 5,000 code units.
        let mut long = vec![b'1'; REQ_CU_MAX];
        assert_eq!(same_attempts(&sc(None, None, req, true), &long), [0]);
        long.pop();
        assert_eq!(same_attempts(&sc(None, None, req, true), &long), []);
        long.push(b's');
        assert_eq!(same_attempts(&sc(None, None, req, true), &long), [0]);
        // Unanchored: below 5,000,000.
        let mut long = vec![b'1'; REQ_CU_MAX * 1000];
        long[0] = b'H';
        let h = sc(Some((b'H', b'H')), None, req, false);
        assert_eq!(same_attempts(&h, &long), [0]);
        long.pop();
        assert_eq!(same_attempts(&h, &long), []);
        long.push(b'S');
        assert_eq!(same_attempts(&h, &long), [0]);
    }

    /// Random literal facts over `alphabet`: one to four prefixes, a
    /// required literal, or both. In UTF mode a prefix starts with a
    /// character's first unit, as the analysis's do.
    fn random_literals(
        rng: &mut Rng,
        alphabet: &[u8],
        utf: bool,
    ) -> crate::analysis::literals::Literals {
        use crate::analysis::literals::{Literal, Literals, Required};
        let word = |rng: &mut Rng| -> Literal {
            let n = 1 + rng.below(3);
            let w: Vec<u8> = (0..n).map(|_| rng.pick(alphabet)).collect();
            Literal::new(&w).unwrap_or_else(|| unreachable!())
        };
        let prefix = |rng: &mut Rng| loop {
            let w = word(rng);
            if !(utf
                && w.as_bytes()
                    .first()
                    .is_some_and(|&c| utf::is_continuation(c)))
            {
                return w;
            }
        };
        let kind = rng.below(3);
        let prefixes = (kind != 1).then(|| {
            let mut set: Vec<Literal> = (0..1 + rng.below(4)).map(|_| prefix(rng)).collect();
            set.sort();
            set.dedup();
            set
        });
        let required = (kind != 0).then(|| {
            let min = rng.below(4);
            let max = (rng.below(3) != 0).then(|| min + rng.below(4));
            Required {
                bytes: word(rng),
                min,
                max,
                max_unchecked: max.filter(|&m| m == min),
            }
        });
        Literals {
            prefixes,
            required,
            behind: None,
        }
    }

    // The prefilter (#187) skips exactly the attempts at positions where
    // it proves no match starts: with it, the loop attempts the positions
    // it attempts without it that are their own candidate, in order. Over
    // random facts, start-of-match optimizations, newline conventions
    // (the CRLF advance), UTF mode and subjects.
    #[test]
    fn prefilter_skips_only_attempts_it_proves_fail() {
        let mut rng = Rng(0x2545_f491_4f6c_dd1d);
        let alphabet = [b'a', b'b', b'x', LF, CR, 0xc3, 0xa9, 0x85];
        let newlines = [
            Newline::Lf,
            Newline::Cr,
            Newline::CrLf,
            Newline::Any,
            Newline::AnyCrLf,
        ];
        let mut skipped = 0usize;
        let mut kept = 0usize;
        for _ in 0..20_000 {
            let len = rng.below(30);
            let subject: Vec<u8> = (0..len).map(|_| rng.pick(&alphabet)).collect();
            let utf = rng.below(2) == 0;
            let literals = random_literals(&mut rng, &alphabet, utf);
            let Some(pf) = Prefilter::new(&literals, &PatternFacts::default()) else {
                continue;
            };
            // In UTF mode the study's units are never continuation units.
            let unit = |rng: &mut Rng| loop {
                let c = rng.pick(&alphabet);
                if !(utf && utf::is_continuation(c)) {
                    return c;
                }
            };
            let first = (rng.below(4) == 0).then(|| (unit(&mut rng), unit(&mut rng)));
            let startline = first.is_none() && rng.below(4) == 0;
            let bitmap = (first.is_none() && !startline && rng.below(3) == 0).then(|| {
                let units: Vec<u8> = (0..1 + rng.below(4)).map(|_| unit(&mut rng)).collect();
                bits(&units)
            });
            let newline = rng.pick(&newlines);
            let without = Search {
                start_offset: rng.below(len + 1),
                utf,
                crlf_advance: rng.below(2) == 0
                    && matches!(newline, Newline::CrLf | Newline::Any | Newline::AnyCrLf),
                newline,
                start_opt: start_opt(first, startline, bitmap, None, rng.below(3)),
                ..search(&subject)
            };
            let with = Search {
                prefilter: Some(&pf),
                ..without
            };
            let frag = Fragment {
                start: without.start_offset,
                ..whole(&subject)
            };
            let (all, _) = script(&without, frag, &[]);
            let (got, _) = script(&with, frag, &[]);
            // With a selective scan, the first attempt is made anyway.
            let selective = first.is_some() || bitmap.is_some() || startline;
            let want: Vec<usize> = ats(&all)
                .into_iter()
                .enumerate()
                .filter(|&(i, at)| {
                    (selective && i == 0)
                        || pf.candidate(&subject, at, false, &mut prefilter::Memory::default())
                            == Some(at)
                })
                .map(|(_, at)| at)
                .collect();
            assert_eq!(
                ats(&got),
                want,
                "{literals:?} {:?} start {} utf {} crlf {}",
                subject.escape_ascii().to_string(),
                without.start_offset,
                without.utf,
                without.crlf_advance,
            );
            kept += want.len();
            skipped += all.len() - want.len();
        }
        assert!(kept > 2_000 && skipped > 20_000, "{kept} {skipped}");
    }

    // The first attempt is at the first candidate, and a match there ends
    // the search; without one, the attempts are the candidates.
    #[test]
    fn prefilter_match_reports_the_candidate() {
        use crate::analysis::literals::{Literal, Literals};
        let literals = Literals {
            prefixes: Some(vec![Literal::new(b"ab").unwrap_or_else(|| unreachable!())]),
            required: None,
            behind: None,
        };
        let pf = Prefilter::new(&literals, &PatternFacts::default());
        let s = Search {
            prefilter: pf.as_ref(),
            ..search(b"xxabxab")
        };
        let (tried, r) = script(
            &s,
            whole(b"xxabxab"),
            &[(Outcome::Match { end: 4, start: 2 }, None)],
        );
        assert_eq!(ats(&tried), [2]);
        assert_eq!(r.map(|f| f.result), Ok(Some(Found::Match(hit(2, 4)))));
        let (tried, r) = script(&s, whole(b"xxabxab"), &[]);
        assert_eq!(ats(&tried), [2, 5]);
        assert_eq!(r.map(|f| f.result), Ok(None));
    }

    /// #316: one match call is one call of the class run table, however
    /// many attempts it makes (each runs through `exec_attempt`, not the
    /// public `exec_with`, which starts a call of its own), so a run
    /// recorded by one attempt serves the next.
    #[test]
    fn one_run_table_call_per_match_call() {
        use crate::vm::{Class, Inst, Program, RepeatMode};
        // `[a-z]*+!`
        let mut p = Program::new(
            vec![
                Inst::RepeatOne {
                    min: 0,
                    max: u32::MAX,
                    mode: RepeatMode::Possessive,
                },
                Inst::Class(0),
                Inst::Char(u32::from(b'!')),
                Inst::Match,
            ],
            0,
        );
        let mut lower = Class::new();
        lower.add_range(u32::from(b'a'), u32::from(b'z'));
        p.classes.push(lower);
        let prog = vm::verify(p).unwrap_or_else(|e| panic!("{e:?}"));
        let pattern = Pattern {
            program: &prog,
            facts: PatternFacts::default(),
        };
        let mut state = MatchState::new();
        let mut ov = [0usize; 2];
        let subject = b"abcdefghijklmnopqrstuvwxyz";
        let before = state.runs.call();
        let r = run(
            &pattern,
            subject,
            0,
            &MatchOptions::default(),
            &mut state,
            &mut ov,
            None,
        );
        assert_eq!(r.map(|m| m.status), Ok(MatchStatus::NoMatch));
        assert_eq!(state.runs.call(), before + 1);
        assert_eq!(state.runs.entry_call(0), Some(before + 1));
    }

    /// #407: a run of a one-unit repeat in UTF mode is recorded as a count
    /// of characters past the minimum, from where the minimum ended: in
    /// `.+!` over `x€éé` each attempt's run ends at the end, so the last
    /// attempt that records one, at the first `é`, replaces the others,
    /// with its one past the minimum, the 2 units from 6 to 8. A run of a
    /// character outside UTF mode (`a*+!`) is recorded the same way.
    #[test]
    fn counted_runs_record_items_past_the_minimum() {
        use crate::vm::{Inst, Program, RepeatMode};
        for (utf, min, item, subject, want) in [
            (
                true,
                1,
                Inst::Any,
                "x\u{20ac}\u{e9}\u{e9}".as_bytes(),
                (6, 8, 1),
            ),
            (
                false,
                0,
                Inst::Char(u32::from(b'a')),
                &b"aaab"[..],
                (2, 3, 1),
            ),
        ] {
            let mut p = Program::new(
                vec![
                    Inst::RepeatOne {
                        min,
                        max: u32::MAX,
                        mode: RepeatMode::Possessive,
                    },
                    item,
                    Inst::Char(u32::from(b'!')),
                    Inst::Match,
                ],
                0,
            );
            p.utf = utf;
            let prog = vm::verify(p).unwrap_or_else(|e| panic!("{e:?}"));
            assert_eq!(prog.class_runs(), [0]);
            let pattern = Pattern {
                program: &prog,
                facts: PatternFacts::default(),
            };
            let mut state = MatchState::new();
            let mut ov = [0usize; 2];
            let r = run(
                &pattern,
                subject,
                0,
                &MatchOptions::default(),
                &mut state,
                &mut ov,
                None,
            );
            assert_eq!(r.map(|m| m.status), Ok(MatchStatus::NoMatch));
            let got = state.runs.entry_run(0).map(|r| (r.from, r.end, r.count));
            assert_eq!(got, Some(want), "{subject:?}");
        }
    }
    /// #271: with `MATCH_INVALID_UTF`, finding the first fragment's end as
    /// the search reads gives what checking the subject first gives: the
    /// same result, ovector, mark and inspected range (or error), over
    /// patterns that look at the end in every way, subjects with invalid
    /// sequences of every kind, every start offset, the match options that
    /// change what the end means and low match limits. The horizon's first chunk is as short
    /// as one unit, so that the steps that find the end within what they
    /// read run again (and as long as the subject, so that none does).
    #[test]
    fn lazy_fragment_end_gives_the_eager_result() {
        let patterns: &[&str] = &[
            ".",
            "(?s:.)",
            "\\w+",
            "\\b\\w+\\b",
            "\\B.",
            "^\\s*(?:ab|x)\\s*$",
            "(?m)^ab$",
            "(?m)^",
            "(*ANY)(?m)^",
            "(?m)$",
            "a$",
            "a\\Z",
            "a\\z",
            "$",
            "(?<=ab)x",
            "(?<!x)b",
            "(?<=\\w{2})\\b",
            "é+",
            "\\X",
            "\\R",
            "\\C",
            "\\C{3}",
            "(a|b)\\1",
            "(?i)(a|é)\\1",
            "(*MARK:A)x|(*MARK:B)ab",
            "a(*COMMIT)b",
            "a(*SKIP)b|ax",
            "(*MARK:N)a(*SKIP:N)b|a",
            // #1949: a confined `(*SKIP:A)`, then one that finds no mark,
            // so the attempt runs again; in the second, the re-run reads
            // farther than the first run.
            "(?!(*:A)a(*SKIP:A)b|ab)a(?:b(*SKIP:A)x|b)|.",
            "(?!(*:A)a(*SKIP:A)b|ab)a(?:b(*SKIP:A)x|b)|ab\\w*+",
            "(?!(*:A)a(*SKIP:A)b|a)a\\w*+(*SKIP:A)x|a",
            "a(*PRUNE)b|.",
            "x{3}",
            "[^a]+",
            "\\p{L}+",
            "(?=.{4})",
            ".*",
            ".*?x",
            "(?i)É",
            "a.*x",
            "a[^x]*b",
            "\\Ka",
            "(?:a|ab)(?:x|bx)",
            "x*",
            "",
            "(?=x)",
            "b|x",
            "[abx]",
            "Sherlock Holmes|Watson",
            "(?<=Sherlock )Holmes",
            "\\N+",
            "(?>a+)b",
            "a++",
            "(a)(?(1)b|x)",
            "(?|(a)|(b))\\1",
            "(?(DEFINE)(?<w>\\w))(?&w)+",
            "(a(?1)?b)",
        ];
        let pieces: &[&[u8]] = &[
            b"a",
            b"b",
            b"x",
            b" ",
            b"\n",
            b"\r",
            b"\r\n",
            "é".as_bytes(),
            "É".as_bytes(),
            "€".as_bytes(),
            "\u{1F600}".as_bytes(),
            "\u{85}".as_bytes(),
            b"\x80",
            b"\xbf\xbf",
            b"\xff",
            b"\xc3",
            b"\xe2\x82",
            b"\xed\xa0\x80",
            b"\xf4\x90\x80\x80",
            b"\xc0\xaf",
            // `\xe2@` reads as U+2028 or U+2029 before the `@` with the unit
            // after it, a fragment of its own (`was_newline`, #587).
            b"\xe2@\xa8",
            b"\xe2@\xa9",
            b"ab",
            b"Sherlock ",
            b"Holmes",
        ];
        // A mark makes every attempt observable (the last mark seen on a
        // failing path is reported), so an attempt the fragment would not
        // make shows.
        let marked: Vec<String> = patterns
            .iter()
            .map(|p| format!("(*MARK:M)(?:{p})"))
            .chain(
                [
                    "(*MARK:A)x(?!x)xx",
                    "(*MARK:A)[^b](?!b)abx",
                    "(*MARK:A)a.*x",
                    "(*MARK:A)(?:a|b)[^x]*x",
                    "(*MARK:A)(?=ab)",
                    "(*MARK:A)a(*MARK:B)(*SKIP:A)x|b",
                ]
                .map(String::from),
            )
            .collect();
        let patterns = patterns
            .iter()
            .map(|&p| p.to_owned())
            .chain(marked)
            .collect::<Vec<_>>();
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let bytes: Vec<Vec<u8>> = pieces.iter().map(|p| p.to_vec()).collect();
        let (runs, redone) = lazy_vs_eager(&patterns, &bytes, &mut rng, |p| p.as_bytes().to_vec());
        assert!(runs > 20_000 && redone > 2_000, "{runs} {redone}");
        // The wide libraries, with lone surrogates and (32-bit) values
        // above U+10FFFF as the invalid units.
        let text = [
            "a",
            "b",
            "x",
            " ",
            "\n",
            "\r\n",
            "é",
            "€",
            "\u{1F600}",
            "ab",
            "Sherlock ",
            "Holmes",
        ];
        let mut wide: Vec<Vec<u16>> = text.iter().map(|t| t.encode_utf16().collect()).collect();
        wide.extend([
            vec![0xd800],
            vec![0xdc00],
            vec![0xdfff, 0xd800],
            vec![0xd83d],
        ]);
        let (runs, redone) =
            lazy_vs_eager(&patterns, &wide, &mut rng, |p| p.encode_utf16().collect());
        assert!(runs > 20_000 && redone > 2_000, "{runs} {redone}");
        let mut wide: Vec<Vec<u32>> = text
            .iter()
            .map(|t| t.chars().map(u32::from).collect())
            .collect();
        wide.extend([
            vec![0xd800],
            vec![0xdfff],
            vec![0x11_0000],
            vec![0xffff_ffff],
        ]);
        let (runs, redone) = lazy_vs_eager(&patterns, &wide, &mut rng, |p| {
            p.chars().map(u32::from).collect()
        });
        assert!(runs > 20_000 && redone > 2_000, "{runs} {redone}");
    }

    /// [`lazy_fragment_end_gives_the_eager_result`] at one width: the runs
    /// compared, and how many had a non-ASCII unit after the start.
    fn lazy_vs_eager<U: CodeUnit>(
        patterns: &[String],
        pieces: &[Vec<U>],
        rng: &mut Rng,
        encode: fn(&str) -> Vec<U>,
    ) -> (usize, usize) {
        use crate::options::{
            ANCHORED, CASELESS, CompileOptions, DOTALL, MATCH_INVALID_UTF, MULTILINE,
            NO_START_OPTIMIZE, NOTBOL, NOTEMPTY, NOTEMPTY_ATSTART, NOTEOL, USE_OFFSET_LIMIT, UTF,
        };
        use crate::regex::Regex;
        let compile = [0, CASELESS, MULTILINE, DOTALL, NO_START_OPTIMIZE];
        let matching = [
            0,
            NOTBOL,
            NOTEOL,
            NOTEMPTY,
            NOTEMPTY_ATSTART,
            ANCHORED,
            NOTBOL | NOTEOL,
        ];
        let mut runs = 0usize;
        let mut redone = 0usize;
        for pattern in patterns {
            for &extra in &compile {
                let o = CompileOptions::with_options(
                    UTF | MATCH_INVALID_UTF | USE_OFFSET_LIMIT | extra,
                );
                let Ok(re) = Regex::<U>::new(&encode(pattern), &o) else {
                    continue;
                };
                let program = re.program();
                let Some(prog) = program.vm() else {
                    continue;
                };
                let pattern_ = Pattern {
                    program: prog,
                    facts: *program.facts(),
                };
                let start_opt = StartOpt::new(&pattern_.facts, prog);
                let prefilter = program.prefilter(re.info());
                let pairs = usize::try_from(re.capture_count()).unwrap_or(0) + 2;
                for _ in 0..12 {
                    let n = rng.below(10);
                    let subject: Vec<U> = (0..n)
                        .flat_map(|_| pieces[rng.below(pieces.len())].iter().copied())
                        .collect();
                    for start in 0..=subject.len() {
                        let mut opts = MatchOptions::with_options(rng.pick(&matching));
                        // A low match limit makes an attempt's error the
                        // result, so an attempt the fragment would not
                        // make shows.
                        if rng.below(3) == 0 {
                            opts.limits.match_limit = u32::try_from(1 + rng.below(6)).unwrap_or(1);
                        }
                        // An offset limit stops the search by where it
                        // stands, which may be past the fragment's end
                        // while that is unknown (#674).
                        if rng.below(3) == 0 {
                            opts.limits.offset_limit = start + rng.below(4);
                        }
                        let one = |lazy: bool, step: usize| {
                            FIRST_STEP.with(|s| s.set(step));
                            let mut state = MatchState::new();
                            let mut ov = vec![UNSET; pairs * 2];
                            let r = if lazy {
                                run_with_prefilter(
                                    &pattern_, prefilter, &start_opt, false, false, &subject,
                                    start, &opts, &mut state, &mut ov, None,
                                )
                            } else {
                                match run_inner(
                                    &pattern_,
                                    prefilter,
                                    &start_opt,
                                    FirstEnd::Checked,
                                    false,
                                    false,
                                    &subject,
                                    start,
                                    &opts,
                                    &mut state,
                                    &mut ov,
                                    None,
                                    None,
                                ) {
                                    Ran::Done(r) => r,
                                    Ran::Again(_) => panic!("an eager search found an end"),
                                }
                            };
                            (r, ov, state.nomatch_mark)
                        };
                        let want = one(false, 64);
                        for step in [1, 2, 5, 64] {
                            let got = one(true, step);
                            assert_eq!(
                                got,
                                want,
                                "/{pattern}/ {extra:#x} on {:x?} at {start} with {:#x}, step {step}",
                                subject.iter().map(|u| u.value()).collect::<Vec<_>>(),
                                opts.options,
                            );
                            runs += 1;
                        }
                        if subject
                            .get(start..)
                            .is_some_and(|r| r.iter().any(|u| u.value() >= 0x80))
                        {
                            redone += 1;
                        }
                    }
                }
            }
        }
        FIRST_STEP.with(|s| s.set(64));
        (runs, redone)
    }

    /// With `MATCH_INVALID_UTF` and `NEWLINE_ANY`, the newline check before
    /// a position reads the character it steps back to unchecked, taking
    /// units past the fragment's end as upstream's `WAS_NEWLINE` does: the
    /// lazy and the eager search both find U+2028 in `\xe2@\xa8` (with
    /// `\xa8` a fragment of its own), U+2029 in `\xe2@\xa9` and an overlong
    /// NEL in `\xe0B\x85`, in the VM's `^` and in the start-of-line skip.
    /// #634: while the first fragment's end is unknown, an attempt that
    /// backtracks after reading up to the first invalid sequence stops
    /// there (`vm::exec::LAZY_END`) rather than at its match limit, and the
    /// call runs again with the end known; the search with the end known
    /// from the start runs the attempt to its limit. At each width, with
    /// the horizon's first chunk shorter and longer than the fragment.
    #[test]
    fn lazy_attempt_stops_at_the_invalid_sequence_it_reads() {
        fn check<U: CodeUnit>(source: &str, bad: U, encode: fn(&str) -> Vec<U>) {
            use crate::options::{CompileOptions, MATCH_INVALID_UTF};
            use crate::regex::Regex;
            let o = CompileOptions::with_options(MATCH_INVALID_UTF);
            let re = Regex::<U>::new(&encode(source), &o).unwrap_or_else(|e| panic!("{e:?}"));
            let program = re.program();
            let prog = program.vm().expect("a VM program");
            let pattern = Pattern {
                program: prog,
                facts: *program.facts(),
            };
            let start_opt = StartOpt::new(&pattern.facts, prog);
            let prefilter = program.prefilter(re.info());
            let mut subject = encode(&"a".repeat(30));
            subject.push(bad);
            subject.extend(encode("b"));
            let mut opts = MatchOptions::default();
            opts.limits.match_limit = 100_000;
            let pairs = usize::try_from(re.capture_count()).unwrap_or(0) + 2;
            for (first_end, step) in [
                (FirstEnd::Lazy, 1),
                (FirstEnd::Lazy, 64),
                (FirstEnd::Checked, 64),
            ] {
                FIRST_STEP.with(|s| s.set(step));
                let stopped = LAZY_ENDS.with(Cell::get);
                let mut ov = vec![UNSET; pairs * 2];
                let r = run_inner(
                    &pattern,
                    prefilter,
                    &start_opt,
                    first_end,
                    false,
                    false,
                    &subject,
                    0,
                    &opts,
                    &mut MatchState::new(),
                    &mut ov,
                    None,
                    None,
                );
                let ends = LAZY_ENDS.with(Cell::get) - stopped;
                match first_end {
                    FirstEnd::Lazy => {
                        assert!(matches!(r, Ran::Again(30)), "{source} step {step}");
                        assert_eq!(ends, 1, "{source} step {step}");
                    }
                    _ => {
                        assert!(
                            matches!(&r, Ran::Done(Err(e)) if e.code == crate::codes::ERROR_MATCHLIMIT),
                            "{source} the eager search"
                        );
                        assert_eq!(ends, 0, "{source} the eager search");
                    }
                }
            }
            FIRST_STEP.with(|s| s.set(64));
        }
        // A class at the end, so no required unit past the invalid
        // sequence ends the search before its first attempt. The greedy
        // attempt first fails having read up to the invalid sequence; the
        // lazy one first fails near the start, finds the invalid sequence
        // in the chunk it validates past that read, and stops on a later
        // failure once it reads that far.
        for source in ["(a|aa)*\\1?[bc]", "(a|aa)*?\\1?[bc]"] {
            check(source, 0xffu8, |s| s.as_bytes().to_vec());
            check(source, 0xdc00u16, |s| s.encode_utf16().collect());
            check(source, 0x11_0000u32, |s| s.chars().map(u32::from).collect());
        }
    }

    /// #634's third reproducer's pattern and subject.
    const PATTERN_634: &[u8] = br"(((((((((((((((([[a-z]||[0-9]](((((ab|(?>(((((((\|)))))))|\$)))))K?))\g'30'((.)(*THEN:B)(?1)(?1)|.))|[\w\p{Xan}])))))))))))))) {,2}|\29";
    const SUBJECT_634: &[u8] = b"I have 2 numbers: \xd5\xd5\xd5\xd5\xd5\0\0\x08\0\0\0\0\0\0\0\0\0\0\0\0\0B\0^\\X*\\X*(?i:\\101{2}[\\]-\\N{U+263A}]\\za(?'n0'\\p\xd5\xd5\xd5\xd5\xd5\xd5\xd5\xd5\xd5\xd5\xd5{\xd5\xd5\xd547Xps}\xc5\xbf\\g{1})|(?C1))ccabc";

    /// #634's third reproducer (fuzz input timeout-c1b7b28d): a lazy
    /// invalid-UTF search whose attempt at the fragment's start read past
    /// its end gives the fragment's answer, libpcre2 10.49's `[0, 18]`,
    /// at every match limit from the least the fragment needs.
    #[test]
    fn lazy_search_answers_634_at_any_match_limit() {
        use crate::options::{CompileOptions, MATCH_INVALID_UTF};
        use crate::regex::Regex;
        assert_eq!((PATTERN_634.len(), SUBJECT_634.len()), (135, 126));
        let re = Regex::<u8>::new(
            PATTERN_634,
            &CompileOptions::with_options(MATCH_INVALID_UTF),
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
        for ml in [1974, 10_000, 10_000_000] {
            let mut opts = MatchOptions::default();
            opts.limits.match_limit = ml;
            let mut ov = vec![UNSET; 2 * (usize::try_from(re.capture_count()).unwrap_or(0) + 1)];
            let stopped = LAZY_ENDS.with(Cell::get);
            let r = re.match_at(
                SUBJECT_634,
                0,
                &opts,
                &mut crate::regex::MatchState::new(),
                &mut ov,
            );
            assert_eq!(r.map(|m| m.status), Ok(MatchStatus::Matched), "ml {ml}");
            assert_eq!(ov[..2], [0, 18], "ml {ml}");
            // The lazy search's attempt stopped at the end it read, rather
            // than at its match limit.
            assert_eq!(LAZY_ENDS.with(Cell::get), stopped + 1, "ml {ml}");
        }
    }

    /// #562: a memoizing attempt of a lazy invalid-UTF search (here under
    /// the default limits, so with the made start-of-match facts) stops at
    /// the first fragment's end it reads, as any other attempt does, in
    /// every memoization mode. It backtracked to its match limit, 10M
    /// match calls (0.8 s) at 20 invalid units, for libpcre2 10.49's
    /// answer, no match.
    #[test]
    fn memoizing_lazy_attempt_stops_at_the_fragment_end_562() {
        fn check<U: CodeUnit>(bad: U) {
            use crate::options::{CompileOptions, MATCH_INVALID_UTF};
            use crate::regex::Regex;
            use crate::vm::memo::{self, Mode};
            let unit = |v: u32| U::from_value(v).unwrap_or_else(|| panic!("{v:#x}"));
            let pattern: Vec<U> = br"(?:(?:.?){2,}){3,5}\V+\s|$"
                .iter()
                .map(|&b| unit(u32::from(b)))
                .collect();
            let re = Regex::<U>::new(&pattern, &CompileOptions::with_options(MATCH_INVALID_UTF))
                .unwrap_or_else(|e| panic!("{e:?}"));
            for mode in [Mode::Auto, Mode::Off, Mode::Always] {
                for n in [20, 40] {
                    let mut subject = vec![unit(0)];
                    subject.extend(std::iter::repeat_n(bad, n));
                    memo::set_mode(mode);
                    memo::take_stats();
                    let stopped = LAZY_ENDS.with(Cell::get);
                    let restarted = vm::exec::restarts();
                    let mut ov = vec![UNSET; 4];
                    let r = re.match_at(
                        &subject,
                        0,
                        &MatchOptions::default(),
                        &mut crate::regex::MatchState::new(),
                        &mut ov,
                    );
                    let stats = memo::take_stats();
                    memo::set_mode(Mode::Auto);
                    let at = format!("{mode:?} n {n} {}", bad.value());
                    assert_eq!(r.map(|m| m.status), Ok(MatchStatus::NoMatch), "{at}");
                    assert!(stats.calls < 1000, "{at}: {stats:?}");
                    assert!(LAZY_ENDS.with(Cell::get) > stopped, "{at}");
                    // The stop is no warm-up's end (`memo::RESTART`): no
                    // attempt ran again from the start (`restart_on`), and
                    // the warm-up never switched memoization on (Always
                    // has it on from the start).
                    assert_eq!(vm::exec::restarts(), restarted, "{at}");
                    if mode == Mode::Auto {
                        assert_eq!(stats.activations, 0, "{at}: {stats:?}");
                    }
                }
            }
        }
        check(0xdc00u16);
        check(0x11_0000u32);
    }

    #[test]
    fn newline_before_reads_past_the_fragment() {
        use crate::options::{CompileOptions, MATCH_INVALID_UTF};
        use crate::regex::Regex;
        for subject in [&b"x\xe2@\xa8"[..], b"x\xe2@\xa9", b"x\xe0B\x85"] {
            for (pattern, start, want) in [
                ("(*ANY)(?m)^", 2, [2, 2]),
                ("(*ANY)(?m)^(?C1)", 2, [2, 2]),
                ("(*ANY)(?m)^[@B]", 0, [2, 3]),
            ] {
                let o = CompileOptions::with_options(MATCH_INVALID_UTF);
                let re = Regex::<u8>::new(pattern.as_bytes(), &o).unwrap();
                let program = re.program();
                let prog = program.vm().unwrap();
                let pattern_ = Pattern {
                    program: prog,
                    facts: *program.facts(),
                };
                let start_opt = StartOpt::new(&pattern_.facts, prog);
                let prefilter = program.prefilter(re.info());
                let opts = MatchOptions::default();
                let one = |lazy: bool| {
                    let mut state = MatchState::new();
                    let mut ov = vec![UNSET; 4];
                    let r = if lazy {
                        run_with_prefilter(
                            &pattern_, prefilter, &start_opt, false, false, subject, start, &opts,
                            &mut state, &mut ov, None,
                        )
                    } else {
                        match run_inner(
                            &pattern_,
                            prefilter,
                            &start_opt,
                            FirstEnd::Checked,
                            false,
                            false,
                            subject,
                            start,
                            &opts,
                            &mut state,
                            &mut ov,
                            None,
                            None,
                        ) {
                            Ran::Done(r) => r,
                            Ran::Again(_) => panic!("an eager search found an end"),
                        }
                    };
                    (r.map(|r| r.status), ov[..2].to_vec())
                };
                for lazy in [false, true] {
                    assert_eq!(
                        one(lazy),
                        (Ok(MatchStatus::Matched), want.to_vec()),
                        "/{pattern}/ on {subject:x?} at {start}, lazy {lazy}",
                    );
                }
            }
        }
    }
}
