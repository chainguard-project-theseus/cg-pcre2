//! The eligibility check and the lowering of the IR to a `regex-syntax`
//! [`Hir`] (design 4.4).
//!
//! A pattern is eligible when every node it reaches maps exactly; one node
//! that does not sends the whole pattern to the VM (design 4.1). What maps:
//!
//! - characters, caseless characters, classes, properties, `.` and `\N`
//!   (classes from the IR's own sets, `class.rs`), `\C` without UTF;
//! - concatenation, alternation, groups, captures (`(?|` included: two
//!   captures may share an index), and greedy or lazy repeats; explicit
//!   possessive repeats do not (auto-possessification runs after this, so
//!   every possessive repeat seen here was written so);
//! - `\A`, `\z` and `^` as regex-automata's `Start` and `End`; `^` and `$`
//!   under `PCRE2_MULTILINE` as `StartLF` and `EndLF` with the pattern's
//!   newline as the line terminator; `\b` and `\B` without UCP as
//!   `WordAscii`, when the character tables' word characters are ASCII's.
//!
//! PCRE assertions regex-automata has no look for are rewritten here:
//!
//! - `$` without `PCRE2_MULTILINE` and `\Z` match at the end or before a
//!   final newline. In tail position (nothing can follow them) they become
//!   `(?:\z|(\n)\z)`, where the newline is captured by a synthetic group
//!   past the pattern's own; the engine moves the match end (and any
//!   capture end past it) back to the start of that group. Elsewhere the
//!   pattern goes to the VM.
//! - `^` under `PCRE2_MULTILINE` (without `PCRE2_ALT_CIRCUMFLEX`) does not
//!   match after a newline that ends the subject, where `StartLF` does. It
//!   is eligible only when what follows it in the pattern must consume a
//!   character ([`follow_min`]), so it is never tried at the end.
//! - `\G` at the start of the pattern anchors the search at the start
//!   offset; anywhere else the pattern goes to the VM.
//! - An unlimited repeat of a body that can match empty ends after an empty
//!   iteration in PCRE; it is rewritten so regex-automata does the same
//!   ([`nullable_loop`]).
//! - regex-syntax factors a common prefix out of an alternation, which
//!   changes the order of the matches when the prefix can match in more
//!   than one way; such alternations are kept apart ([`alternation`]).
//!
//! In UTF mode `.` and `\N` (and `\p{Any}` or a class of every
//! character, which upstream compiles to `OP_ALLANY` and the VM runs as a
//! dotall `.`, #375) are lowered as the VM runs them on any subject, valid
//! or not: one unit (not the newline unit), then every
//! continuation unit after it ([`unit_dot`], #330). Which units the first
//! may be depends on what can come before the dot ([`dot_entries`]); a
//! pattern where that cannot be made exact keeps `.` as a class of
//! characters and runs on the VM under `PCRE2_NO_UTF_CHECK`
//! ([`Facts::utf_dot`]).
//! Under `PCRE2_MATCH_INVALID_UTF` dots are always classes of characters
//! and classes leave out the surrogates' byte forms, so no item matches
//! an invalid sequence ([`Facts::invalid_utf`], design 4.4).
//!
//! Everything else goes to the VM: backreferences, lookaround, atomic
//! groups, recursion, conditionals, verbs, callouts, `\K`, `\R`, `\X`,
//! script runs, and UCP `\b` in a pattern whose items consume every ASCII
//! unit ([`Facts::ascii_reach`]).
//!
//! Under a newline convention of more than one unit (`CRLF`, `ANY`,
//! `ANYCRLF`) nothing that reads the newline maps: `.` without DOTALL,
//! `\N`, `$` (but under `PCRE2_DOLLAR_ENDONLY`), `\Z`, the multiline `^`
//! and `$`, and `PCRE2_FIRSTLINE` ([`reads_newline`]). The CRLF advance
//! is the engine's ([`Facts::crlf`]).
//!

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if, clippy::manual_map)]

#[cfg(verus_keep_ghost)]
use crate::compile::prov::{lemma_reached_in, reach_closed, reached_by};
use cg_pcre2_syntax::ir::{Anchor, ClassSet, Condition, Greed, Ir, NodeId, NodeKind, Repeat};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{children_below, is_child};
use regex_syntax::hir::{Capture, Hir, HirKind, Look, Repetition};

#[cfg(verus_keep_ghost)]
use crate::analysis::measure::{
    base_with, items_of, lemma_children_with_lighter, lemma_pw_mono, lemma_weight_with_below,
    lemma_weights_with_push, pw, weight_with, weights_with,
};

use super::class;
use crate::options::{ANCHORED, ENDANCHORED, FIRSTLINE, MATCH_INVALID_UTF, UCP, UTF};
use crate::tables::Tables;
use crate::vm::CodeUnit;
use vstd::prelude::*;

verus! {

// regex-syntax's `Hir`, opaque (verus/theorems/CS2.md, S-s4-7).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExHir(Hir);

// The rest of the regex-syntax `hir` API the lowering uses: opaque
// classes and ranges, and the constructors, callable with no contract
// (verus/theorems/CS2.md, S-s4-7).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExClassUnicode(regex_syntax::hir::ClassUnicode);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExClassUnicodeRange(regex_syntax::hir::ClassUnicodeRange);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExClassBytes(regex_syntax::hir::ClassBytes);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExClassBytesRange(regex_syntax::hir::ClassBytesRange);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExClass(regex_syntax::hir::Class);

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::ClassUnicode::empty ]() -> regex_syntax::hir::ClassUnicode;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::ClassUnicode::push ](class: &mut regex_syntax::hir::ClassUnicode, range: regex_syntax::hir::ClassUnicodeRange);

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::ClassUnicodeRange::new ](start: char, end: char) -> regex_syntax::hir::ClassUnicodeRange;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::ClassBytes::empty ]() -> regex_syntax::hir::ClassBytes;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::ClassBytes::push ](class: &mut regex_syntax::hir::ClassBytes, range: regex_syntax::hir::ClassBytesRange);

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<I: IntoIterator<Item = regex_syntax::hir::ClassBytesRange>>[ regex_syntax::hir::ClassBytes::new::<I> ](ranges: I) -> regex_syntax::hir::ClassBytes;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::ClassBytesRange::new ](start: u8, end: u8) -> regex_syntax::hir::ClassBytesRange;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::class ](class: regex_syntax::hir::Class) -> (r: Hir)
    ensures
        hir_depth(r) == 0,
;

// RN2: one level over the deepest branch, and one more when a common
// prefix is lifted out (`concat(prefix ++ [alternation(suffixes)])`).
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::alternation ](subs: Vec<Hir>) -> (r: Hir)
    ensures
        forall|d: nat| #[trigger] hirs_le(subs@, d) ==> hir_depth(r) <= d + 2,
;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::concat ](subs: Vec<Hir>) -> (r: Hir)
    ensures
        forall|d: nat| #[trigger] hirs_le(subs@, d) ==> hir_depth(r) <= d + 1,
;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<B: Into<Box<[u8]>>>[ Hir::literal::<B> ](lit: B) -> (r: Hir)
    ensures
        hir_depth(r) == 0,
;


#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::empty ]() -> (r: Hir)
    ensures
        hir_depth(r) == 0,
;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ <Hir as Clone>::clone ](h: &Hir) -> (r: Hir)
    ensures
        hir_depth(r) == hir_depth(*h),
;

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExProperties(regex_syntax::hir::Properties);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExLookSet(regex_syntax::hir::LookSet);

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::properties ](h: &Hir) -> &regex_syntax::hir::Properties;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::Properties::look_set_prefix ](p: &regex_syntax::hir::Properties) -> regex_syntax::hir::LookSet;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::Properties::look_set_prefix_any ](p: &regex_syntax::hir::Properties) -> regex_syntax::hir::LookSet;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::Properties::look_set_suffix_any ](p: &regex_syntax::hir::Properties) -> regex_syntax::hir::LookSet;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::Properties::look_set_suffix ](p: &regex_syntax::hir::Properties) -> regex_syntax::hir::LookSet;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::LookSet::contains_word_ascii ](s: regex_syntax::hir::LookSet) -> bool;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::LookSet::contains ](s: regex_syntax::hir::LookSet, look: Look) -> bool;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::look ](look: Look) -> (r: Hir)
    ensures
        hir_depth(r) == 0,
;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::capture ](capture: Capture) -> (r: Hir)
    ensures
        hir_depth(r) <= hir_depth(*capture.sub) + 1,
;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::repetition ](rep: Repetition) -> (r: Hir)
    ensures
        hir_depth(r) <= hir_depth(*rep.sub) + 1,
;

// regex-syntax's `Look`, `Capture` and `Repetition`, with their public
// fields (verus/theorems/CS2.md, S-s4-7).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExLook(Look);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExCapture(Capture);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExRepetition(Repetition);

// regex-syntax's `Literal`, opaque, and `HirKind`, with its variants,
// for the alternation's prefix test (seam S-s2-20).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExLiteral(regex_syntax::hir::Literal);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExHirKind(HirKind);

/// What `Hir::kind` returns: a function of the `Hir`.
#[allow(unreachable_pub)]
pub uninterp spec fn spec_kind(h: Hir) -> HirKind;

/// The nesting depth of an `Hir` (verus/theorems/RN2.md): 0 for a leaf
/// (empty, literal, class, look), one more than its deepest child for a
/// capture, repetition, concatenation or alternation. Opaque, like `Hir`:
/// the constructors' contracts above bound it.
#[allow(unreachable_pub)]
pub uninterp spec fn hir_depth(h: Hir) -> nat;

/// Every `Hir` of `s` is at most `d` deep.
#[allow(unreachable_pub)]
pub open spec fn hirs_le(s: Seq<Hir>, d: nat) -> bool {
    forall|i: int| 0 <= i < s.len() ==> hir_depth(#[trigger] s[i]) <= d
}

/// The depth of the deepest `Hir` of `s`, 0 for none.
#[allow(unreachable_pub)]
pub open spec fn hirs_max(s: Seq<Hir>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if hirs_max(s.drop_last()) >= hir_depth(s.last()) {
        hirs_max(s.drop_last())
    } else {
        hir_depth(s.last())
    }
}

/// [`hirs_max`] bounds every `Hir` of `s`, is the least such bound, and is
/// the depth of one of them (or 0 for none).
proof fn lemma_hirs_max(s: Seq<Hir>, d: nat)
    ensures
        hirs_le(s, hirs_max(s)),
        hirs_le(s, d) ==> hirs_max(s) <= d,
        s.len() == 0 ==> hirs_max(s) == 0,
        s.len() > 0 ==> exists|i: int| 0 <= i < s.len() && hirs_max(s) == hir_depth(#[trigger] s[i]),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        lemma_hirs_max(t, d);
        if hirs_max(t) >= hir_depth(s.last()) && t.len() > 0 {
            let i = choose|i: int| 0 <= i < t.len() && hirs_max(t) == hir_depth(#[trigger] t[i]);
            assert(t[i] == s[i]);
        } else {
            assert(hirs_max(s) == hir_depth(s[s.len() - 1]));
        }
        assert forall|i: int| 0 <= i < s.len() implies hir_depth(#[trigger] s[i]) <= hirs_max(s) by {
            if i < t.len() {
                assert(t[i] == s[i]);
            }
        }
        if hirs_le(s, d) {
            assert forall|i: int| 0 <= i < t.len() implies hir_depth(#[trigger] t[i]) <= d by {
                assert(t[i] == s[i]);
            }
            assert(hir_depth(s[s.len() - 1]) <= d);
        }
    }
}

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::kind ](h: &Hir) -> (r: &HirKind)
    ensures
        *r == spec_kind(*h),
;

// RN2: `into_kind` gives the `Hir`'s own kind, so an alternation's
// branches are each a level below it.
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ Hir::into_kind ](h: Hir) -> (r: HirKind)
    ensures
        r == spec_kind(h),
        r matches HirKind::Alternation(items) ==> forall|i: int|
            0 <= i < items@.len() ==> hir_depth(#[trigger] items@[i]) < hir_depth(h),
;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::Properties::minimum_len ](p: &regex_syntax::hir::Properties) -> Option<usize>;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::Properties::maximum_len ](p: &regex_syntax::hir::Properties) -> Option<usize>;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::Properties::explicit_captures_len ](p: &regex_syntax::hir::Properties) -> usize;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ regex_syntax::hir::Properties::is_utf8 ](p: &regex_syntax::hir::Properties) -> bool;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ <Hir as PartialEq>::eq ](a: &Hir, b: &Hir) -> bool;

/// The deepest pattern lowered, in the measures' levels ([`Measure`],
/// [`Parts`]). The `Hir` built is at most [`hir_depth_bound`] deep, and
/// regex-automata's compiler recurses a few frames per level, so this
/// bounds its native stack (design 6 rule 5, verus/theorems/RN2.md).
pub(super) const MAX_DEPTH: u32 = 64;

/// The deepest `Hir` [`lower`] returns (RN2): four levels per measured
/// level ([`lowered_ok`]), and one more for the `\z` that
/// `PCRE2_ENDANCHORED` appends.
pub(super) open spec fn hir_depth_bound() -> nat {
    (4 * MAX_DEPTH + 1) as nat
}

/// The largest pattern lowered, in expanded items (a counted repeat counts
/// its body once per iteration). Larger patterns go to the VM rather than
/// build a large automaton.
pub(super) const MAX_SIZE: u32 = 100_000;

/// What the engine needs to know about a lowered pattern, beyond the
/// `Hir`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Facts {
    /// UTF mode.
    pub(crate) utf: bool,
    /// The newline code unit (a one-unit convention), or LF under one of
    /// more units, where nothing lowered reads it ([`reads_newline`]).
    pub(crate) newline: u8,
    /// The VM's CRLF advance applies (design 4.3): a newline of more than
    /// one unit and no explicit CR or LF (`PCRE2_INFO_HASCRORLF`).
    pub(crate) crlf: bool,
    /// The pattern's capture count.
    pub(crate) captures: u32,
    /// The synthetic group that captures the final newline a tail `$` or
    /// `\Z` consumed.
    pub(crate) synthetic: Option<u32>,
    /// The pattern has a `^`, so `PCRE2_NOTBOL` changes its meaning.
    pub(crate) circ: bool,
    /// The pattern has a `$`, so `PCRE2_NOTEOL` changes its meaning.
    pub(crate) dollar: bool,
    /// The pattern can match an empty string, so the `NOTEMPTY` options
    /// change its meaning.
    pub(crate) nullable: bool,
    /// Every match starts at the start offset: `PCRE2_ANCHORED` at compile
    /// time, or a leading `\G`.
    pub(crate) anchored: bool,
    /// `PCRE2_FIRSTLINE`.
    pub(crate) firstline: bool,
    /// A look at the start of a match can read the character before it
    /// (`\b`, `\B`, multiline `^`): the inspected text starts there.
    pub(crate) peeks_back: bool,
    /// A look at the end of a match can read the character after it
    /// (`\b`, `\B`, multiline `$`): the inspected text ends after it.
    pub(crate) peeks_ahead: bool,
    /// UTF mode and a `.` or `\N` lowered as a class of characters: the VM
    /// runs it as one unit and the continuation units after it, so it also
    /// matches an invalid sequence of an unchecked subject (#298), and the
    /// lowering could not do the same ([`dot_entries`], #330). `\p{Any}`
    /// and a class of every character count as `.` ([`is_dot`], #375).
    pub(crate) utf_dot: bool,
    /// `PCRE2_MATCH_INVALID_UTF` (which implies UTF mode): the VM matches
    /// fragment by fragment, and the linear engine searches the whole
    /// subject unchecked. An invalid sequence matches no item here either
    /// (dots are classes of characters, and classes, properties and
    /// characters are sequences of valid UTF-8), so a match cannot take
    /// one, and none can start on a unit of one: a continuation unit
    /// starts no character, and an invalid sequence does not start with
    /// a valid one. Between fragments, ASCII `\b` and `\B` see a unit
    /// that is not a word character, as the VM sees the start or end of
    /// the subject; `^`, `$`, `\A`, `\z` and `\Z` hold only where they
    /// would on the whole subject, as upstream's do. What differs runs on
    /// the VM ([`Linear::usable`]): an empty match, which the VM finds
    /// only at a character start (from a start offset on a continuation
    /// unit it goes on to the next one: the empty pattern at offset 1 of
    /// U+20AC's three units matches at 3, where regex-automata matches
    /// at 1), an anchored search (`PCRE2_ANCHORED`, or a leading `\G`) and
    /// `PCRE2_FIRSTLINE`, which upstream's interpreter and the VM apply
    /// again from the start of each later fragment: `/a/` with FIRSTLINE
    /// matches at 2 in `"\n\xffa"`. When the study gives a start of line
    /// (a leading `.*`), upstream's interpreter and the VM try only the
    /// start offset and line starts, in every fragment, so `/.*a/` finds
    /// no match in `"\xffba"` (with `(*NO_START_OPT)` it matches at 1);
    /// a match found away from a line start goes to the VM after the
    /// search ([`exec`]).
    /// Compile-time `PCRE2_ENDANCHORED` holds at each fragment's end too, so
    /// such a pattern does not lower ([`lower_with`]).
    pub(crate) invalid_utf: bool,
    /// The pattern has a UCP `\b` or `\B`, lowered as ASCII's. Upstream decides
    /// it by Unicode properties; on ASCII characters that is ASCII's word
    /// test. Where the units it was decided from are not all ASCII, the VM
    /// answers instead ([`super::exec`]). As the pattern's first item it is
    /// decided only at match starts: at the start offset and every position
    /// up to the match's start (or to the subject's end without one), each
    /// from the character before and the one at that position.
    pub(crate) ascii_only: bool,
    /// With a UCP `\b` or `\B` that is not the first item: the ASCII units
    /// some item can consume (`None` otherwise). It is decided anywhere a
    /// path of the search reached, and a path that has reached a unit no
    /// item consumes goes no further, so with a match it was decided from
    /// units up to the first such unit at or after the match's end (the
    /// match's own are consumable). A pattern whose items consume every
    /// ASCII unit stays on the VM, so the check never reads to the end of
    /// the subject on a match.
    pub(crate) ascii_reach: Option<[u8; 16]>,
    /// Every match starts with a multiline `^` (regex-syntax's
    /// `look_set_prefix`, which the `Hir` gives): at the start of the
    /// subject or after a newline.
    pub(crate) line_start: bool,
    /// Every match starts with `^` or `\A` (`look_set_prefix`, which the
    /// `Hir` gives): the search is anchored at the start of the subject.
    pub(crate) start_anchored: bool,
    /// The pattern's expanded size (`Measure::size`, saturating).
    pub(crate) size: u32,
}

/// A lowered pattern: its `Hir`, or [`Dry`] when only checked.
#[derive(Debug)]
pub(super) struct Lowered<N> {
    pub(super) hir: N,
    pub(super) facts: Facts,
    /// The greedy and lazy repeats, with their greed as written, which
    /// auto-possessification may change (`possess.rs`).
    pub(super) repeats: Vec<(NodeId, Greed)>,
    /// The fewest units a match spans (the `Hir`'s `minimum_len`, 0 when
    /// it gives none; set by [`lower`]).
    pub(super) min_len: usize,
    /// The most units a match spans when every match starts at the
    /// subject's start and ends at its end (`\A` or `^`, and `\z` or a
    /// tail `$`: the `Hir`'s look prefix and suffix), as the meta engine's
    /// `is_impossible` reads it (set by [`lower`]).
    pub(super) whole_max: Option<usize>,
}

/// What the lowering builds (#343): the `Hir` the automaton is compiled
/// from, on the pattern's first linear match, or [`Dry`] (nothing) when
/// the pattern is compiled, which decides whether it is eligible and its
/// [`Facts`]. Every decision the lowering takes reads the IR, the tables
/// and its own measures, never what it built, so both answer the same.
pub(super) trait Build: Sized {
    /// The nesting depth of what was built (RN2): [`hir_depth`] for an
    /// `Hir`.
    spec fn depth(&self) -> nat;

    /// `Hir::empty`.
    fn empty() -> (r: Self)
        ensures
            r.depth() == 0,
    ;

    /// `Hir::literal`.
    fn literal(bytes: &[u8]) -> (r: Self)
        ensures
            r.depth() == 0,
    ;

    /// A character's UTF-8 encoding as a literal.
    fn utf8(ch: char) -> (r: Self)
        ensures
            r.depth() == 0,
    ;

    /// `Hir::look`.
    fn look(look: Look) -> (r: Self)
        ensures
            r.depth() == 0,
    ;

    /// Group `index` around `sub`.
    fn capture(index: u32, sub: Self) -> (r: Self)
        ensures
            r.depth() <= sub.depth() + 1,
    ;

    /// `sub` repeated `min..=max` times.
    fn repeat(sub: Self, min: u32, max: Option<u32>, greedy: bool) -> (r: Self)
        ensures
            r.depth() <= sub.depth() + 1,
    ;

    // The three below are a level (two, three) over their deepest
    // element: over one of them, or over nothing (the third over a
    // level-deep guard, [`alternation`]).

    /// `Hir::concat`.
    fn concat(subs: Vec<Self>) -> (r: Self)
        ensures
            r.depth() <= 1 || exists|i: int| 0 <= i < subs@.len() && r.depth() <= (#[trigger] subs@[i]).depth() + 1,
    ;

    /// `Hir::alternation`, as it is.
    fn raw_alternation(subs: Vec<Self>) -> (r: Self)
        ensures
            r.depth() <= 2 || exists|i: int| 0 <= i < subs@.len() && r.depth() <= (#[trigger] subs@[i]).depth() + 2,
    ;

    /// The alternation that keeps the order of the matches ([`alternation`]).
    fn alternation(subs: Vec<Self>) -> (r: Option<Self>)
        ensures
            r matches Some(h) ==> (h.depth() <= 4 || exists|i: int|
                0 <= i < subs@.len() && h.depth() <= (#[trigger] subs@[i]).depth() + 3),
    ;

    /// Normalized `ranges` as a class (`class::ranges_hir`).
    fn ranges(ranges: &[(u32, u32)], utf: bool, with_surrogates: bool) -> (r: Self)
        ensures
            r.depth() <= 3,
            !utf ==> r.depth() == 0,
    ;

    /// A copy.
    fn dup(&self) -> (r: Self)
        ensures
            r.depth() == self.depth(),
    ;
}

/// Every element of `s` is at most `d` deep ([`Build::depth`]).
spec fn all_le<N: Build>(s: Seq<N>, d: nat) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).depth() <= d
}

impl Build for Hir {
    open spec fn depth(&self) -> nat {
        hir_depth(*self)
    }

    fn empty() -> Hir {
        Hir::empty()
    }

    fn literal(bytes: &[u8]) -> Hir {
        Hir::literal(bytes)
    }

    fn utf8(ch: char) -> Hir {
        let mut buf = Vec::new();
        <u8 as CodeUnit>::encode_utf(ch, &mut buf);
        Hir::literal(buf.as_slice())
    }

    fn look(look: Look) -> Hir {
        Hir::look(look)
    }

    fn capture(index: u32, sub: Hir) -> Hir {
        Hir::capture(Capture { index, name: None, sub: Box::new(sub) })
    }

    fn repeat(sub: Hir, min: u32, max: Option<u32>, greedy: bool) -> Hir {
        Hir::repetition(Repetition { min, max, greedy, sub: Box::new(sub) })
    }

    fn concat(subs: Vec<Hir>) -> Hir {
        let ghost s = subs@;
        proof {
            lemma_hirs_max(s, 0);
        }
        Hir::concat(subs)
    }

    fn raw_alternation(subs: Vec<Hir>) -> Hir {
        let ghost s = subs@;
        proof {
            lemma_hirs_max(s, 0);
        }
        Hir::alternation(subs)
    }

    fn alternation(subs: Vec<Hir>) -> Option<Hir> {
        let ghost s = subs@;
        proof {
            lemma_hirs_max(s, 0);
        }
        alternation(subs)
    }

    fn ranges(ranges: &[(u32, u32)], utf: bool, with_surrogates: bool) -> Hir {
        class::ranges_hir(ranges, utf, with_surrogates)
    }

    fn dup(&self) -> Hir {
        self.clone()
    }
}

/// The lowering's check without its `Hir` ([`Build`]): every node is the
/// bytes the `Hir` the same walk builds would take (#2070), which
/// allocates nothing. The walk's decisions read the IR, the tables and
/// its measures, never what it built, so [`lower`] builds the nodes
/// counted here; their sum, saturating, is [`Lowered::hir`]'s after
/// [`check`], which the linear engine compares with a call's heap limit
/// before it lowers (`Linear::lower_fits`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Dry(pub(super) u64);

/// What one `Hir` node takes besides what it holds (#2070): the node
/// itself (about 48 bytes in its parent's `Vec` or `Box`) and its boxed
/// properties (about 80), with the allocator's headers, rounded up.
pub(super) const NODE_BYTES: u64 = 160;

/// What one range of a class takes in the `Hir` (#2070): 8 bytes in the
/// class's `Vec`, which pushes grow to at most twice its length.
pub(super) const RANGE_BYTES: u64 = 16;

/// One of the surrogates' byte forms in UTF mode ([`class::ranges_hir`],
/// `class::surrogate_hirs`, which makes one to three for each range that
/// meets the surrogates): a concatenation of `ED` and two one-range byte
/// classes, four nodes, and its slot in the alternation's `Vec`, which
/// pushes grow to at most twice its length (a fifth node).
pub(super) const SURROGATE_BYTES: u64 = 5 * NODE_BYTES + 2 * RANGE_BYTES + 1;

/// `a + b`, saturating.
fn dry_sum(a: u64, b: u64) -> (r: u64)
    ensures
        r == (if a + b > u64::MAX { u64::MAX as int } else { a + b }),
{
    a.saturating_add(b)
}

/// `a * b`, saturating.
fn dry_times(a: u64, b: u64) -> (r: u64)
    ensures
        r == (if a * b > u64::MAX { u64::MAX as int } else { a * b }),
{
    a.saturating_mul(b)
}

/// The copies of a repeat's child that regex-automata's NFA compiles for
/// `{min,max}` (#2406): `max` when bounded, else `min`, and at least one
/// (`*`, and the `Hir`'s own copy of a `{0}`).
fn nfa_copies(min: u32, max: Option<u32>) -> (r: u64)
    ensures
        r >= 1,
        r == (match max {
            Some(m) => if m == 0 { 1 } else { m as int },
            None => if min == 0 { 1 } else { min as int },
        }),
{
    let n = match max {
        Some(m) => m,
        None => min,
    };
    if n == 0 {
        1
    } else {
        n as u64
    }
}

/// One node over the nodes of `subs` ([`NODE_BYTES`]).
fn dry_over(subs: &[Dry]) -> (r: Dry) {
    let mut total: u64 = NODE_BYTES;
    let mut k: usize = 0;
    while k < subs.len()
        decreases subs@.len() - k,
    {
        total = dry_sum(total, subs[k].0);
        k += 1;
    }
    Dry(total)
}

impl Build for Dry {
    open spec fn depth(&self) -> nat {
        0
    }

    fn empty() -> Dry {
        Dry(NODE_BYTES)
    }

    fn literal(bytes: &[u8]) -> Dry {
        // (`bytes.len() as u64`: a `usize` fits in a `u64` on every
        // target the crate builds for, and saturates otherwise.)
        let len: u64 = if bytes.len() as u128 <= u64::MAX as u128 {
            bytes.len() as u64
        } else {
            u64::MAX
        };
        Dry(dry_sum(NODE_BYTES, len))
    }

    fn utf8(_ch: char) -> Dry {
        Dry(NODE_BYTES + 4)
    }

    fn look(_look: Look) -> Dry {
        Dry(NODE_BYTES)
    }

    fn capture(_index: u32, sub: Dry) -> Dry {
        Dry(dry_sum(sub.0, NODE_BYTES))
    }

    fn repeat(sub: Dry, min: u32, max: Option<u32>, _greedy: bool) -> Dry {
        // The `Hir` holds `sub` once, but the NFA regex-automata builds
        // from it compiles a copy of `sub` per counted iteration (#2406):
        // `max` copies for `{min,max}`, `min` for `{min,}`, and one for
        // `*`. Each copy is counted at `sub`'s bytes, which are above what
        // its NFA states take.
        Dry(dry_sum(dry_times(sub.0, nfa_copies(min, max)), NODE_BYTES))
    }

    fn concat(subs: Vec<Dry>) -> Dry {
        dry_over(&subs)
    }

    fn raw_alternation(subs: Vec<Dry>) -> Dry {
        dry_over(&subs)
    }

    fn alternation(subs: Vec<Dry>) -> Option<Dry> {
        // [`alternation`] puts at most three levels over the elements.
        let d = dry_over(&subs);
        Some(Dry(dry_sum(d.0, 2 * NODE_BYTES)))
    }

    fn ranges(ranges: &[(u32, u32)], utf: bool, with_surrogates: bool) -> Dry {
        // In UTF mode a range across the surrogates splits in two, and the
        // surrogates' byte forms of each range that meets them are
        // alternated with the class (one alternation node).
        let mut total: u64 = dry_sum(NODE_BYTES, RANGE_BYTES);
        let mut surrogates = false;
        let mut k: usize = 0;
        while k < ranges.len()
            decreases ranges@.len() - k,
        {
            let (lo, hi) = ranges[k];
            total = dry_sum(total, RANGE_BYTES);
            if utf && lo <= 0xdfff && hi >= 0xd800 {
                total = dry_sum(total, RANGE_BYTES);
                if with_surrogates {
                    // One form for the first block of 64 surrogates it
                    // meets, one for the last, and one for all between
                    // (`class::surrogate_hirs`).
                    let first = (if lo < 0xd800 { 0xd800 } else { lo }) >> 6;
                    let last = (if hi > 0xdfff { 0xdfff } else { hi }) >> 6;
                    let forms: u64 = if first == last {
                        1
                    } else if last > first && last - first == 1 {
                        2
                    } else {
                        3
                    };
                    total = dry_sum(total, forms * SURROGATE_BYTES);
                    surrogates = true;
                }
            }
            k += 1;
        }
        if surrogates {
            total = dry_sum(total, NODE_BYTES);
        }
        Dry(total)
    }

    fn dup(&self) -> Dry {
        Dry(self.0)
    }
}

/// Per-node results of the bottom-up pass.
#[derive(Clone, Copy, Default)]
struct Measure {
    /// The shortest match, in characters (saturating).
    min: u32,
    /// Expanded size (saturating).
    size: u32,
    /// `Hir` nesting depth.
    depth: u32,
}

fn sum(a: u32, b: u32) -> (r: u32)
    ensures
        r == (if a + b > u32::MAX { u32::MAX as int } else { a + b }),
{
    a.saturating_add(b)
}

/// The newline code unit of a one-unit convention (`PCRE2_NEWLINE_CR`,
/// `_LF`, `_NUL`), [`newline_unit`]'s answer.
pub(crate) open spec fn newline_unit_spec(newline: u32) -> Option<u8> {
    if newline == 1 {
        Some(0x0du8)
    } else if newline == 2 {
        Some(0x0au8)
    } else if newline == 6 {
        Some(0u8)
    } else {
        None
    }
}

/// The newline code unit of a one-unit convention (`PCRE2_NEWLINE_CR`,
/// `_LF`, `_NUL`).
fn newline_unit(newline: u32) -> (r: Option<u8>)
    ensures
        r matches Some(b) ==> b < 0xff,
        r is Some ==> (newline == 1 || newline == 2 || newline == 6),
        r == newline_unit_spec(newline),
{
    match newline {
        1 => Some(b'\r'),
        2 => Some(b'\n'),
        6 => Some(0),
        _ => None,
    }
}

/// A newline convention of more than one unit: `PCRE2_NEWLINE_CRLF`,
/// `_ANY` or `_ANYCRLF`.
pub(crate) open spec fn multi_newline(newline: u32) -> bool {
    newline == 3 || newline == 4 || newline == 5
}

/// A node of kind `kind` reads the newline: `.` without DOTALL, `\N`,
/// `$` (but under `PCRE2_DOLLAR_ENDONLY`), `\Z`, and the multiline `^`
/// and `$`.
pub(crate) open spec fn reads_newline(kind: NodeKind) -> bool {
    match kind {
        NodeKind::AnyNotNewline => true,
        NodeKind::Assertion(a) => match a {
            Anchor::Dollar { endonly: false }
            | Anchor::SubjectEndOrNewline
            | Anchor::CircMultiline { .. }
            | Anchor::DollarMultiline => true,
            _ => false,
        },
        _ => false,
    }
}

/// A node of kind `kind` in `ir` maps as far as the newline goes: under
/// a newline of more than one unit it does not read it. Opaque, so that
/// `lower_with`'s proof does not unfold it at every node.
#[verifier::opaque]
pub(crate) open spec fn newline_maps(ir: &Ir, kind: NodeKind) -> bool {
    !(multi_newline(ir.newline) && reads_newline(kind))
}

/// The newline conventions the lowering takes: one of one unit, or of
/// more without `PCRE2_FIRSTLINE`. Opaque, as [`newline_maps`].
#[verifier::opaque]
pub(crate) open spec fn newline_takes(ir: &Ir) -> bool {
    ir.newline == 1 || ir.newline == 2 || ir.newline == 6 || (multi_newline(ir.newline) && ir.options.compile
        & FIRSTLINE == 0)
}

/// Whether node kind `kind` reads `ir`'s newline of more than one unit:
/// false is [`newline_maps`].
fn reads_multi(ir: &Ir, kind: &NodeKind) -> (r: bool)
    ensures
        !r ==> newline_maps(ir, *kind),
        !r && *kind is AnyNotNewline ==> !multi_newline(ir.newline),
{
    reveal(newline_maps);
    (ir.newline == 3 || ir.newline == 4 || ir.newline == 5) && reads_newline_of(kind)
}

/// The lowering's newline unit for `ir` and whether the VM's CRLF advance
/// applies ([`Facts::crlf`]): a one-unit newline's unit, or LF under one
/// of more units, where nothing lowered reads it (and FIRSTLINE stays on
/// the VM); `None` for any other.
fn lowering_newline(ir: &Ir) -> (r: Option<(u8, bool)>)
    ensures
        r matches Some((b, _)) ==> b < 0xff,
        r is Some ==> newline_takes(ir),
{
    reveal(newline_takes);
    let multi = ir.newline == 3 || ir.newline == 4 || ir.newline == 5;
    if multi && ir.options.compile & FIRSTLINE != 0 {
        return None;
    }
    match newline_unit(ir.newline) {
        Some(b) => Some((b, false)),
        None => if multi {
            Some((b'\n', !ir.facts.has_cr_or_lf))
        } else {
            None
        },
    }
}

/// [`reads_newline`].
fn reads_newline_of(kind: &NodeKind) -> (r: bool)
    ensures
        r == reads_newline(*kind),
{
    match kind {
        NodeKind::AnyNotNewline => true,
        NodeKind::Assertion(a) => matches!(
            a,
            Anchor::Dollar { endonly: false } | Anchor::SubjectEndOrNewline | Anchor::CircMultiline { .. }
                | Anchor::DollarMultiline
        ),
        _ => false,
    }
}

// ---- The walks' measure ----
//
// Every walk here goes down the arena from the root over an explicit
// stack. A well-formed arena (`Ir::wf`) names only children below their
// parent, so replacing a node on the stack by its children lowers the sum
// of `base_with(ir, 3)^index` over the stack (`analysis::measure`; the
// extra 3 covers a conditional's four children).

/// The stack's weight: each entry's node weighs `base_with(ir, 3)^index`.
spec fn sw<T>(ir: &Ir, s: Seq<(NodeId, T)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sw(ir, s.drop_last()) + weight_with(ir, 3, s.last().0)
    }
}

/// Pushing an entry adds its node's weight.
proof fn lemma_sw_push<T>(ir: &Ir, s: Seq<(NodeId, T)>, x: (NodeId, T))
    ensures
        sw(ir, s.push(x)) == sw(ir, s) + weight_with(ir, 3, x.0),
{
    assert(s.push(x).drop_last() =~= s);
}

/// One more child of node `i` on the stack: the bound on what the children
/// pushed so far weigh grows by one child's.
proof fn lemma_one_more<T>(ir: &Ir, s: Seq<(NodeId, T)>, x: (NodeId, T), base: nat, k: nat, i: int)
    requires
        0 <= x.0.spec_index() < i <= ir.nodes@.len(),
        sw(ir, s) <= base + k * pw(base_with(ir, 3), (i - 1) as nat),
    ensures
        sw(ir, s.push(x)) <= base + (k + 1) * pw(base_with(ir, 3), (i - 1) as nat),
{
    lemma_sw_push(ir, s, x);
    lemma_weight_with_below(ir, 3, x.0, i);
    let p = pw(base_with(ir, 3), (i - 1) as nat);
    assert((k + 1) * p == k * p + p) by (nonlinear_arith);
}

/// `count` children of node `i` (at most its items and four more) weigh
/// less together than the node.
proof fn lemma_kids_lighter(ir: &Ir, i: int, count: nat, base: nat, now: nat)
    requires
        0 <= i < ir.nodes@.len(),
        count <= items_of(&ir.nodes@[i].kind) + 4,
        i == 0 ==> count == 0,
        now <= base + count * pw(base_with(ir, 3), (i - 1) as nat),
    ensures
        now < base + pw(base_with(ir, 3), i as nat),
{
    lemma_children_with_lighter(ir, 3, i, count, count * pw(base_with(ir, 3), (i - 1) as nat));
}

/// Pushes `(c, tag)` for each child `c` of `kind`, node `i` of `ir`, in
/// `for_each_child`'s order. They weigh less together than node `i`.
fn push_children<T: Copy>(kind: &NodeKind, tag: T, stack: &mut Vec<(NodeId, T)>, Ghost(ir): Ghost<&Ir>, Ghost(i): Ghost<int>) -> (r: Option<()>)
    requires
        0 <= i < ir.nodes@.len(),
        *kind == ir.nodes@[i].kind,
        children_below(kind, i),
    ensures
        r is Some ==> (sw(ir, final(stack)@) < sw(ir, old(stack)@) + pw(base_with(ir, 3), i as nat)),
        r is Some ==> (prefix(old(stack)@, final(stack)@)),
        r is Some ==> (*kind is Repeat ==> final(stack)@ == old(stack)@.push((kind->Repeat_0.child, tag))),
        r is Some ==> (!(*kind is Concat || *kind is Alternation || *kind is Group || *kind is Atomic || *kind is Capture
            || *kind is ScanSubstring || *kind is ScriptRun || *kind is Lookaround || *kind is Repeat
            || *kind is Conditional) ==> final(stack)@ == old(stack)@),
{
    let ghost s0 = stack@;
    let ghost p = pw(base_with(ir, 3), (i - 1) as nat);
    match kind {
        NodeKind::Concat(items) | NodeKind::Alternation(items) => {
            let mut k: usize = 0;
            while k < items.len()
                invariant
                    k <= items@.len(),
                    0 <= i < ir.nodes@.len(),
                    forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i,
                    sw(ir, stack@) <= sw(ir, s0) + k * p,
                    p == pw(base_with(ir, 3), (i - 1) as nat),
                    prefix(s0, stack@),
                decreases items@.len() - k,
            {
                let c = items[k];
                proof {
                    lemma_one_more(ir, stack@, (c, tag), sw(ir, s0), k as nat, i);
                }
                stack.try_reserve(1).ok()?;
                stack.push((c, tag));
                k += 1;
            }
            proof {
                if items@.len() > 0 {
                    assert(items@[0].spec_index() < i);
                }
                lemma_kids_lighter(ir, i, items@.len(), sw(ir, s0), sw(ir, stack@));
            }
        },
        NodeKind::Group(child)
        | NodeKind::Atomic(child)
        | NodeKind::Capture { child, .. }
        | NodeKind::ScanSubstring { child, .. }
        | NodeKind::ScriptRun { child, .. } => {
            proof {
                lemma_one_more(ir, stack@, (*child, tag), sw(ir, s0), 0, i);
                lemma_kids_lighter(ir, i, 1, sw(ir, s0), sw(ir, stack@.push((*child, tag))));
            }
            stack.try_reserve(1).ok()?;
            stack.push((*child, tag));
        },
        NodeKind::Lookaround(l) => {
            proof {
                lemma_one_more(ir, stack@, (l.child, tag), sw(ir, s0), 0, i);
                lemma_kids_lighter(ir, i, 1, sw(ir, s0), sw(ir, stack@.push((l.child, tag))));
            }
            stack.try_reserve(1).ok()?;
            stack.push((l.child, tag));
        },
        NodeKind::Repeat(r) => {
            proof {
                lemma_one_more(ir, stack@, (r.child, tag), sw(ir, s0), 0, i);
                lemma_kids_lighter(ir, i, 1, sw(ir, s0), sw(ir, stack@.push((r.child, tag))));
            }
            stack.try_reserve(1).ok()?;
            stack.push((r.child, tag));
        },
        NodeKind::Conditional(c) => {
            let ghost mut k: nat = 0;
            if let Condition::Assertion { callout, assertion } = &c.cond {
                if let Some(id) = callout {
                    proof {
                        lemma_one_more(ir, stack@, (*id, tag), sw(ir, s0), k, i);
                        k = k + 1;
                    }
                    stack.try_reserve(1).ok()?;
                    stack.push((*id, tag));
                }
                proof {
                    lemma_one_more(ir, stack@, (*assertion, tag), sw(ir, s0), k, i);
                    k = k + 1;
                }
                stack.try_reserve(1).ok()?;
                stack.push((*assertion, tag));
            }
            proof {
                lemma_one_more(ir, stack@, (c.yes, tag), sw(ir, s0), k, i);
                k = k + 1;
            }
            stack.try_reserve(1).ok()?;
            stack.push((c.yes, tag));
            if let Some(no) = c.no {
                proof {
                    lemma_one_more(ir, stack@, (no, tag), sw(ir, s0), k, i);
                    k = k + 1;
                }
                stack.try_reserve(1).ok()?;
                stack.push((no, tag));
            }
            proof {
                lemma_kids_lighter(ir, i, k, sw(ir, s0), sw(ir, stack@));
            }
        },
        _ => {
            proof {
                lemma_pw_mono(base_with(ir, 3), 0, i as nat);
            }
        },
    }
    Some(())
}

/// Popping the top entry, node `i` of the arena, takes its weight off.
proof fn lemma_sw_pop<T>(ir: &Ir, s: Seq<(NodeId, T)>)
    requires
        s.len() > 0,
        s.last().0.spec_index() < ir.nodes@.len(),
    ensures
        sw(ir, s) == sw(ir, s.drop_last()) + pw(base_with(ir, 3), s.last().0.spec_index()),
{
}

/// A one-character leaf's measure.
fn leaf(min: u32) -> (r: Measure)
    ensures
        r == (Measure { min, size: 1, depth: 1 }),
{
    Measure { min, size: 1, depth: 1 }
}

/// A lowered node's `Hir` takes at most four levels per measured level
/// (RN2): an alternation takes three where it counts one, and a tail `$`
/// four for a leaf's one.
spec fn lowered_ok<N: Build>(h: Option<N>, m: Measure) -> bool {
    h matches Some(x) ==> x.depth() <= 4 * m.depth
}

/// [`lowered_ok`] for every node of the main pass.
spec fn all_lowered_ok<N: Build>(hirs: Seq<Option<N>>, measures: Seq<Measure>) -> bool {
    forall|j: int| 0 <= j < hirs.len() && j < measures.len() ==> lowered_ok(#[trigger] hirs[j], measures[j])
}

/// The lowered `Hir` and measure of child `c` of node `i`, taken out;
/// `None` unless `c` is below `i` and lowered.
fn take_lowered<N: Build>(hirs: &mut [Option<N>], measures: &[Measure], i: usize, c: NodeId) -> (r: Option<(N, Measure)>)
    requires
        all_lowered_ok(old(hirs)@, measures@),
    ensures
        final(hirs)@.len() == old(hirs)@.len(),
        all_lowered_ok(final(hirs)@, measures@),
        forall|j: int| 0 <= j < old(hirs)@.len() && old(hirs)@[j] is None ==> #[trigger] final(hirs)@[j] is None,
        r matches Some((h, m)) ==> c.spec_index() < measures@.len() && m == measures@[c.spec_index() as int] && h.depth() <= 4 * m.depth,
{
    let j = c.index();
    if j >= i {
        return None;
    }
    Some((hirs.get_mut(j)?.take()?, *measures.get(j)?))
}

/// Lowers `ir`, or `None` when the pattern is not eligible (or memory ran
/// out). `tables` are the compile context's character tables.
pub(super) fn lower(ir: &Ir, tables: &Tables) -> (r: Option<Lowered<Hir>>)
    requires
        ir.wf(),
    ensures
        r matches Some(l) ==> l.facts.newline < 0xff,
        r matches Some(l) ==> reach_facts(ir, l.facts),
        r is Some ==> fragment(ir, tables),
        r matches Some(l) ==> hir_depth(l.hir) <= hir_depth_bound(),
{
    let mut lowered = lower_with::<Hir>(ir, tables, true)?;
    let props = lowered.hir.properties();
    let (first, last) = (props.look_set_prefix_any(), props.look_set_suffix_any());
    let peeks_back = first.contains_word_ascii() || first.contains(Look::StartLF);
    let peeks_ahead = last.contains_word_ascii() || last.contains(Look::EndLF);
    lowered.facts.peeks_back = peeks_back;
    lowered.facts.peeks_ahead = peeks_ahead;
    lowered.facts.line_start = props.look_set_prefix().contains(Look::StartLF);
    lowered.facts.start_anchored = props.look_set_prefix().contains(Look::Start);
    lowered.min_len = props.minimum_len().unwrap_or(0);
    lowered.whole_max = if props.look_set_prefix().contains(Look::Start) && props.look_set_suffix().contains(Look::End) {
        props.maximum_len()
    } else {
        None
    };
    Some(lowered)
}

/// [`lower`] without the `Hir` (#343): the same answer and facts, but for
/// the two the `Hir` gives (`peeks_back` and `peeks_ahead`, false here).
pub(super) fn check(ir: &Ir, tables: &Tables) -> (r: Option<Lowered<Dry>>)
    requires
        ir.wf(),
    ensures
        r matches Some(l) ==> l.facts.newline < 0xff,
        r matches Some(l) ==> reach_facts(ir, l.facts),
        r is Some ==> fragment(ir, tables),
        r matches Some(l) ==> (l.facts.ascii_only ==> word_ascii(tables)),
{
    lower_with::<Dry>(ir, tables, true)
}

/// Setting bit `j` of `x` sets bit `k` just when it was set or `j == k`.
proof fn lemma_bit_add(x: u8, j: u8, k: u8)
    requires
        j < 8,
        k < 8,
    ensures
        ((x | (1u8 << j)) & (1u8 << k) != 0) == ((x & (1u8 << k) != 0) || j == k),
{
    assert(((x | (1u8 << j)) & (1u8 << k) != 0) == ((x & (1u8 << k) != 0) || j == k)) by (bit_vector)
        requires
            j < 8u8,
            k < 8u8,
    ;
}

/// Adds the ASCII units of `lo..=hi` to the bitmap `set`: afterwards it
/// holds what it held and those units ([`super::consumable`]).
fn add_ascii(set: &mut [u8; 16], lo: u32, hi: u32)
    ensures
        forall|x: u8|
            #[trigger] super::consumable(*final(set), x) == (super::consumable(*old(set), x) || (x < 0x80 && lo <= x
                <= hi)),
{
    let ghost s0 = *set;
    let mut c = lo;
    while c <= hi && c < 128
        invariant
            lo <= c,
            c == lo || c <= hi + 1,
            forall|x: u8| #[trigger] super::consumable(*set, x) == (super::consumable(s0, x) || (x < 0x80 && lo <= x < c)),
        ensures
            c > hi || c >= 128,
        decreases 128 - c,
    {
        // (Below 128 the conversion holds, so the loop never breaks.)
        let Ok(b) = u8::try_from(c) else {
            proof {
                assert(false);
            }
            break;
        };
        let i = (b / 8) as usize;
        proof {
            assert(b & 7 < 8) by (bit_vector);
            assert(b / 8 < 16) by (bit_vector)
                requires
                    b < 128u8,
            ;
        }
        let ghost s1 = *set;
        if i < 16 {
            set[i] |= 1u8 << (b & 7);
        }
        proof {
            assert forall|x: u8| #[trigger] super::consumable(*set, x) == (super::consumable(s1, x) || (x < 0x80 && x
                == b)) by {
                assert(x & 7 < 8) by (bit_vector);
                if x < 0x80 {
                    assert(x / 8 < 16) by (bit_vector)
                        requires
                            x < 128u8,
                    ;
                    if x / 8 == b / 8 {
                        lemma_bit_add(s1[i as int], b & 7, x & 7);
                        assert((x & 7 == b & 7 && x / 8 == b / 8) ==> x == b) by (bit_vector);
                    } else {
                        assert(set@[(x / 8) as int] == s1@[(x / 8) as int]);
                    }
                }
            }
        }
        c += 1;
    }
}

/// Every ASCII unit is in the bitmap `set`.
fn every_unit(set: &[u8; 16]) -> bool {
    let mut i: usize = 0;
    while i < 16
        decreases 16 - i,
    {
        if set[i] != 0xff {
            return false;
        }
        i += 1;
    }
    true
}

/// Some range of `r` holds `x` (the IR's [`cg_pcre2_syntax::ir::covers`]).
pub(crate) open spec fn covers(r: Seq<(u32, u32)>, x: u32) -> bool {
    cg_pcre2_syntax::ir::covers(r, x as int)
}

/// The ranges `r` that [`ascii_reach`] lists for a node of kind `kind`
/// hold what that kind consumes: a literal's character, a caseless
/// literal's every case, every ASCII unit but `newline` for `\N` and `.`
/// without DOTALL, every ASCII member of a class (`ClassSet::spec_contains`,
/// property items included), every ASCII code point a property item passes
/// (`PropItem::spec_holds`), and every ASCII unit for an item of any other
/// kind.
pub(crate) open spec fn kind_ranges(kind: NodeKind, newline: u8, r: Seq<(u32, u32)>) -> bool {
    match kind {
        NodeKind::Empty
        | NodeKind::Assertion(_)
        | NodeKind::Concat(_)
        | NodeKind::Alternation(_)
        | NodeKind::Group(_)
        | NodeKind::Capture { .. }
        | NodeKind::Repeat(_) => true,
        NodeKind::Property(p) => forall|x: u32| x < 0x80 && p.spec_holds(x) ==> #[trigger] covers(r, x),
        NodeKind::Class(s) => forall|x: u32| x < 0x80 && s.spec_contains(x) ==> #[trigger] covers(r, x),
        NodeKind::Literal(c) => covers(r, c),
        NodeKind::CaselessLiteral(cl) => covers(r, cl.c) && forall|m: int|
            0 <= m < cl.others@.len() ==> covers(r, #[trigger] cl.others@[m]),
        NodeKind::AnyNotNewline => forall|x: u32| x < 0x80 && x != newline ==> #[trigger] covers(r, x),
        _ => forall|x: u32| x < 0x80 ==> #[trigger] covers(r, x),
    }
}

/// What [`ascii_reach`]'s bitmap `set` holds of node `i` of `ir`
/// ([`super::consumable`]): each ASCII unit [`kind_ranges`] names for its
/// kind.
pub(crate) open spec fn reach_holds(ir: &Ir, i: int, newline: u8, set: [u8; 16]) -> bool {
    match ir.nodes@[i].kind {
        NodeKind::Empty
        | NodeKind::Assertion(_)
        | NodeKind::Concat(_)
        | NodeKind::Alternation(_)
        | NodeKind::Group(_)
        | NodeKind::Capture { .. }
        | NodeKind::Repeat(_) => true,
        NodeKind::Property(p) => forall|x: u8| x < 0x80 && p.spec_holds(x as u32) ==> #[trigger] super::consumable(set, x),
        NodeKind::Class(s) => forall|x: u8| x < 0x80 && s.spec_contains(x as u32) ==> #[trigger] super::consumable(set, x),
        NodeKind::Literal(c) => c < 0x80 ==> super::consumable(set, c as u8),
        NodeKind::CaselessLiteral(cl) => (cl.c < 0x80 ==> super::consumable(set, cl.c as u8)) && forall|m: int|
            0 <= m < cl.others@.len() && #[trigger] cl.others@[m] < 0x80 ==> super::consumable(set, cl.others@[m] as u8),
        NodeKind::AnyNotNewline => newline_unit_spec(ir.newline) == Some(newline) && forall|x: u8|
            x < 0x80 && x != newline ==> #[trigger] super::consumable(set, x),
        _ => forall|x: u8| x < 0x80 ==> #[trigger] super::consumable(set, x),
    }
}

/// [`reach_holds`] stays as the bitmap grows.
proof fn lemma_reach_grow(ir: &Ir, i: int, newline: u8, a: [u8; 16], b: [u8; 16])
    requires
        0 <= i < ir.nodes@.len(),
        reach_holds(ir, i, newline, a),
        forall|x: u8| #[trigger] super::consumable(a, x) ==> super::consumable(b, x),
    ensures
        reach_holds(ir, i, newline, b),
{
    match ir.nodes@[i].kind {
        NodeKind::CaselessLiteral(cl) => {
            assert forall|m: int| 0 <= m < cl.others@.len() && #[trigger] cl.others@[m] < 0x80 implies super::consumable(
                b,
                cl.others@[m] as u8,
            ) by {
                assert(super::consumable(a, cl.others@[m] as u8));
            }
            if cl.c < 0x80 {
                assert(super::consumable(a, cl.c as u8));
            }
        },
        NodeKind::Literal(c) => {
            if c < 0x80 {
                assert(super::consumable(a, c as u8));
            }
        },
        NodeKind::AnyNotNewline => {
            assert forall|x: u8| x < 0x80 && x != newline implies #[trigger] super::consumable(b, x) by {
                assert(super::consumable(a, x));
            }
        },
        NodeKind::Class(s) => {
            assert forall|x: u8| x < 0x80 && s.spec_contains(x as u32) implies #[trigger] super::consumable(b, x) by {
                assert(super::consumable(a, x));
            }
        },
        NodeKind::Property(p) => {
            assert forall|x: u8| x < 0x80 && p.spec_holds(x as u32) implies #[trigger] super::consumable(b, x) by {
                assert(super::consumable(a, x));
            }
        },
        NodeKind::Empty
        | NodeKind::Assertion(_)
        | NodeKind::Concat(_)
        | NodeKind::Alternation(_)
        | NodeKind::Group(_)
        | NodeKind::Capture { .. }
        | NodeKind::Repeat(_) => {},
        _ => {
            assert forall|x: u8| x < 0x80 implies #[trigger] super::consumable(b, x) by {
                assert(super::consumable(a, x));
            }
        },
    }
}

/// A bitmap that holds every ASCII unit of the ranges [`kind_ranges`]
/// lists for node `i` is [`reach_holds`].
proof fn lemma_reach_from(ir: &Ir, i: int, newline: u8, r: Seq<(u32, u32)>, set: [u8; 16])
    requires
        0 <= i < ir.nodes@.len(),
        kind_ranges(ir.nodes@[i].kind, newline, r),
        ir.nodes@[i].kind is AnyNotNewline ==> newline_unit_spec(ir.newline) == Some(newline),
        forall|x: u8| x < 0x80 && covers(r, x as u32) ==> #[trigger] super::consumable(set, x),
    ensures
        reach_holds(ir, i, newline, set),
{
    match ir.nodes@[i].kind {
        NodeKind::Empty
        | NodeKind::Assertion(_)
        | NodeKind::Concat(_)
        | NodeKind::Alternation(_)
        | NodeKind::Group(_)
        | NodeKind::Capture { .. }
        | NodeKind::Repeat(_) => {},
        NodeKind::Class(s) => {
            assert forall|x: u8| x < 0x80 && s.spec_contains(x as u32) implies #[trigger] super::consumable(set, x) by {
                assert(covers(r, x as u32));
            }
        },
        NodeKind::Property(p) => {
            assert forall|x: u8| x < 0x80 && p.spec_holds(x as u32) implies #[trigger] super::consumable(set, x) by {
                assert(covers(r, x as u32));
            }
        },
        NodeKind::Literal(c) => {
            if c < 0x80 {
                assert((c as u8) as u32 == c);
                assert(super::consumable(set, c as u8));
            }
        },
        NodeKind::CaselessLiteral(cl) => {
            if cl.c < 0x80 {
                assert((cl.c as u8) as u32 == cl.c);
                assert(super::consumable(set, cl.c as u8));
            }
            assert forall|m: int| 0 <= m < cl.others@.len() && #[trigger] cl.others@[m] < 0x80 implies super::consumable(
                set,
                cl.others@[m] as u8,
            ) by {
                assert(covers(r, cl.others@[m]));
                assert((cl.others@[m] as u8) as u32 == cl.others@[m]);
            }
        },
        NodeKind::AnyNotNewline => {
            assert forall|x: u8| x < 0x80 && x != newline implies #[trigger] super::consumable(set, x) by {
                assert(covers(r, x as u32));
            }
        },
        _ => {
            assert forall|x: u8| x < 0x80 implies #[trigger] super::consumable(set, x) by {
                assert(covers(r, x as u32));
            }
        },
    }
}

/// The ASCII units some reached item (`flags`) can consume, as a bitmap
/// ([`Facts::ascii_reach`]), with the newline unit `newline` when a tail `$`
/// takes it (`tail_newline`); `None` if memory ran out, or for a `.` or
/// `\N` when `newline` is not `ir`'s one-unit newline. An item of a kind
/// not listed here counts as every unit. The bitmap holds what
/// [`reach_holds`] names for each reached node.
fn ascii_reach(ir: &Ir, flags: &[u8], utf: bool, newline: u8, tail_newline: bool) -> (r: Option<[u8; 16]>)
    ensures
        r matches Some(set) ==> (tail_newline && newline < 0x80 ==> super::consumable(set, newline)),
        r matches Some(set) ==> forall|i: int|
            0 <= i < ir.nodes@.len() && i < flags@.len() && #[trigger] reached(flags@[i]) ==> reach_holds(
                ir,
                i,
                newline,
                set,
            ),
{
    let mut set = [0u8; 16];
    if tail_newline {
        add_ascii(&mut set, newline as u32, newline as u32);
    }
    let mut i: usize = 0;
    while i < ir.nodes.len()
        invariant
            tail_newline && newline < 0x80 ==> super::consumable(set, newline),
            forall|j: int|
                0 <= j < i && j < ir.nodes@.len() && j < flags@.len() && #[trigger] reached(flags@[j]) ==> reach_holds(
                    ir,
                    j,
                    newline,
                    set,
                ),
        decreases ir.nodes@.len() - i,
    {
        let ghost si = set;
        let reached = match flags.get(i) {
            Some(&f) => f & REACHED != 0,
            None => false,
        };
        if reached {
            let ranges = match &ir.nodes[i].kind {
                NodeKind::Empty
                | NodeKind::Assertion(_)
                | NodeKind::Concat(_)
                | NodeKind::Alternation(_)
                | NodeKind::Group(_)
                | NodeKind::Capture { .. }
                | NodeKind::Repeat(_) => Vec::new(),
                NodeKind::Literal(c) => vec![(*c, *c)],
                NodeKind::CaselessLiteral(cl) => {
                    let mut v = vec![(cl.c, cl.c)];
                    let mut k: usize = 0;
                    while k < cl.others.len()
                        invariant
                            v@.len() == k + 1,
                            v@[0] == (cl.c, cl.c),
                            forall|m: int| 0 <= m < k ==> #[trigger] v@[m + 1] == (cl.others@[m], cl.others@[m]),
                        decreases cl.others@.len() - k,
                    {
                        v.push((cl.others[k], cl.others[k]));
                        k += 1;
                    }
                    v
                },
                NodeKind::Class(s) => class::ranges(s, utf)?,
                NodeKind::Property(p) => {
                    let s = ClassSet { ranges: Vec::new(), props: vec![*p], negated: false };
                    let v = class::ranges(&s, utf)?;
                    proof {
                        // The ranges of a set of the one item.
                        assert(s.props@.len() == 1 && s.props@[0] == *p);
                        assert forall|x: u32| x < 0x80 && p.spec_holds(x) implies #[trigger] covers(v@, x) by {
                            assert((x as int) as u32 == x);
                            assert(cg_pcre2_syntax::ir::props_hold(s.props@, x));
                            assert(s.spec_contains(x));
                            assert(cg_pcre2_syntax::ir::covers(v@, x as int));
                        }
                    }
                    v
                },
                // Every unit but the newline's (a one-unit one).
                NodeKind::AnyNotNewline => {
                    let one = match newline_unit(ir.newline) {
                        Some(b) => b == newline,
                        None => false,
                    };
                    if !one {
                        return None;
                    }
                    let nl = newline as u32;
                    let mut v = Vec::new();
                    if nl > 0 {
                        v.push((0, nl - 1));
                    }
                    v.push((nl + 1, 127));
                    v
                },
                _ => vec![(0, 127)],
            };
            proof {
                let r = ranges@;
                match ir.nodes@[i as int].kind {
                    NodeKind::Literal(c) => {
                        assert(r[0] == (c, c));
                        assert(cg_pcre2_syntax::ir::in_range(r[0], c as int));
                    },
                    NodeKind::CaselessLiteral(cl) => {
                        assert(r[0] == (cl.c, cl.c));
                        assert(cg_pcre2_syntax::ir::in_range(r[0], cl.c as int));
                        assert forall|m: int| 0 <= m < cl.others@.len() implies covers(r, #[trigger] cl.others@[m]) by {
                            assert(r[m + 1] == (cl.others@[m], cl.others@[m]));
                            assert(cg_pcre2_syntax::ir::in_range(r[m + 1], cl.others@[m] as int));
                        }
                    },
                    NodeKind::AnyNotNewline => {
                        assert forall|x: u32| x < 0x80 && x != newline implies #[trigger] covers(r, x) by {
                            if newline > 0 && x < newline {
                                assert(r[0] == (0u32, (newline - 1) as u32));
                                assert(cg_pcre2_syntax::ir::in_range(r[0], x as int));
                            } else if newline > 0 {
                                assert(r[1] == ((newline + 1) as u32, 127u32));
                                assert(cg_pcre2_syntax::ir::in_range(r[1], x as int));
                            } else {
                                assert(r[0] == ((newline + 1) as u32, 127u32));
                                assert(cg_pcre2_syntax::ir::in_range(r[0], x as int));
                            }
                        }
                    },
                    NodeKind::Class(s) => {
                        assert forall|x: u32| x < 0x80 && s.spec_contains(x) implies #[trigger] covers(r, x) by {
                            assert((x as int) as u32 == x);
                            assert(cg_pcre2_syntax::ir::covers(r, x as int));
                        }
                    },
                    NodeKind::Property(p) => {},
                    NodeKind::Empty
                    | NodeKind::Assertion(_)
                    | NodeKind::Concat(_)
                    | NodeKind::Alternation(_)
                    | NodeKind::Group(_)
                    | NodeKind::Capture { .. }
                    | NodeKind::Repeat(_) => {},
                    _ => {
                        assert(r[0] == (0u32, 127u32));
                        assert forall|x: u32| x < 0x80 implies #[trigger] covers(r, x) by {
                            assert(cg_pcre2_syntax::ir::in_range(r[0], x as int));
                        }
                    },
                }
                assert(kind_ranges(ir.nodes@[i as int].kind, newline, r));
            }
            let mut k: usize = 0;
            while k < ranges.len()
                invariant
                    forall|x: u8| #[trigger] super::consumable(si, x) ==> super::consumable(set, x),
                    forall|kk: int, x: u8|
                        #![trigger super::consumable(set, x), ranges@[kk]]
                        0 <= kk < k && x < 0x80 && ranges@[kk].0 <= x <= ranges@[kk].1 ==> super::consumable(set, x),
                decreases ranges@.len() - k,
            {
                let (lo, hi) = ranges[k];
                add_ascii(&mut set, lo, hi);
                k += 1;
            }
            proof {
                assert forall|x: u8| x < 0x80 && covers(ranges@, x as u32) implies #[trigger] super::consumable(set, x) by {
                    let kk = choose|kk: int|
                        0 <= kk < ranges@.len() && #[trigger] cg_pcre2_syntax::ir::in_range(ranges@[kk], x as int);
                    assert(ranges@[kk] == ranges@[kk]);
                }
                lemma_reach_from(ir, i as int, newline, ranges@, set);
            }
        }
        proof {
            if tail_newline && newline < 0x80 {
                assert(super::consumable(si, newline));
            }
            assert forall|j: int|
                0 <= j < i + 1 && j < ir.nodes@.len() && j < flags@.len() && #[trigger] crate::linear::lower::reached(flags@[j])
                    implies reach_holds(ir, j, newline, set) by {
                if j < i {
                    lemma_reach_grow(ir, j, newline, si, set);
                }
            }
        }
        i += 1;
    }
    Some(set)
}

/// Whether node `id` (of kind `kind`) is a dot: `.`, `\N`, or in UTF mode
/// an item upstream compiles to `OP_ALLANY` (`\p{Any}`, a class of every
/// character), which the VM runs as a dotall `.` (#375).
fn is_dot(ir: &Ir, id: NodeId, kind: &NodeKind) -> (r: bool)
    ensures
        r ==> (*kind is AnyChar || *kind is AnyNotNewline || *kind is Class || *kind is Property),
{
    match kind {
        NodeKind::AnyChar | NodeKind::AnyNotNewline => true,
        _ => ir.options.compile & UTF != 0 && crate::compile::utf_allany(ir, id, kind),
    }
}

/// What the assertion node `i` (`anchor`) adds to `facts` (`^`, `$`), and
/// the checks [`lower_with`] makes after its main pass: a `(?m)^` that
/// needs something consuming after it, a `\b` or `\B` right after a unit
/// dot. `None` when memory runs out.
// Inlined so that `lower_with` compiles as it would with the code in place.
#[inline(always)]
fn assertion_checks(
    i: usize,
    anchor: Anchor,
    ctx: &Ctx,
    facts: &mut Facts,
    circ_checks: &mut Vec<usize>,
    word_checks: &mut Vec<usize>,
) -> (r: Option<()>)
    requires
        old(word_checks)@.len() > 0 ==> ctx.entries is Some,
    ensures
        final(facts).newline == old(facts).newline,
        final(facts).ascii_reach == old(facts).ascii_reach,
        final(facts).ascii_only == old(facts).ascii_only,
        final(word_checks)@.len() > 0 ==> ctx.entries is Some,
{
    match anchor {
        Anchor::Circ => facts.circ = true,
        Anchor::CircMultiline { alt_circumflex } => {
            facts.circ = true;
            if !alt_circumflex {
                circ_checks.try_reserve(1).ok()?;
                circ_checks.push(i);
            }
        },
        Anchor::DollarMultiline | Anchor::Dollar { .. } => facts.dollar = true,
        Anchor::WordBoundary { .. } => {
            // (A guarded arm: `ctx.entries.as_ref().is_some_and(..)`.)
            let after_dot = match &ctx.entries {
                Some(e) => match e.get(i) {
                    Some(&s) => s & AFTER_DOT != 0,
                    None => false,
                },
                None => false,
            };
            if after_dot {
                word_checks.try_reserve(1).ok()?;
                word_checks.push(i);
            }
        },
        _ => {},
    }
    Some(())
}

/// The reached assertion node `i` (`anchor`, with walk flags `f` and the
/// node's compile `options`) lowered for [`lower_with`]: its look, with
/// what it adds to `facts`, and `ucp_inner` set for a UCP `\b` or `\B`
/// other than the first item (`leading`). `None` where the node does not
/// map.
#[allow(clippy::too_many_arguments)] // `lower_with`'s loop state, split out only to keep its proof under the rlimit share.
#[inline(always)]
fn lower_assertion<N: Build>(
    i: usize,
    f: u8,
    anchor: Anchor,
    options: u32,
    leading: Option<NodeId>,
    endanchored: bool,
    newline: u8,
    synthetic: u32,
    ctx: &mut Ctx,
    facts: &mut Facts,
    ucp_inner: &mut bool,
    Ghost(ir): Ghost<&Ir>,
    Ghost(flags): Ghost<Seq<u8>>,
) -> (r: Option<N>)
    requires
        i < ir.nodes@.len(),
        flags.len() == ir.nodes@.len(),
        f == flags[i as int],
        reached(f),
        ir.nodes@[i as int].kind == NodeKind::Assertion(anchor),
        newline_maps(ir, NodeKind::Assertion(anchor)),
        options == ir.nodes@[i as int].options.compile,
        leading == first_item(ir),
        old(ctx).ok(),
        lead_seen(ir, flags, i as int, leading, *old(ucp_inner), old(facts).ascii_only),
    ensures
        final(ctx).ok(),
        final(ctx).tables == old(ctx).tables,
        final(ctx).utf == old(ctx).utf,
        final(ctx).entries == old(ctx).entries,
        final(facts).newline == old(facts).newline,
        final(facts).ascii_reach == old(facts).ascii_reach,
        r is Some ==> lead_seen(ir, flags, i + 1, leading, *final(ucp_inner), final(facts).ascii_only),
        r is Some ==> maps_node(ir, old(ctx).tables, i as int, tailed(f)),
        r matches Some(h) ==> h.depth() <= 4,
{
    let ghost (inner0, only0) = (*ucp_inner, facts.ascii_only);
    proof {
        reveal(newline_maps);
        if !ucp_word_node(ir, i as int) {
            lemma_seen_not(ir, flags, i as int, leading, inner0, only0, inner0, only0);
        }
    }
    let hir = match anchor {
        Anchor::Dollar { endonly: false } | Anchor::SubjectEndOrNewline => {
            if f & TAIL == 0 {
                return None;
            }
            if endanchored {
                // The end is required anyway: `$` is `\z`.
                N::look(Look::End)
            } else {
                facts.synthetic = Some(synthetic);
                tail_end(newline, synthetic)
            }
        },
        Anchor::MatchStart => {
            // (`if leading != Some(NodeId::new(i))`.)
            let first = match leading {
                Some(l) => l.index() == i,
                None => false,
            };
            if !first {
                return None;
            }
            facts.anchored = true;
            N::empty()
        },
        // UCP `\b` and `\B`: ASCII's, which the engine uses only where the
        // search read ASCII alone ([`Facts::ascii_only`]).
        Anchor::WordBoundary { negated } if options & UCP != 0 => {
            if !ctx.word_ascii() {
                return None;
            }
            if leading != Some(NodeId::new(i)) {
                *ucp_inner = true;
            }
            facts.ascii_only = true;
            proof {
                assert(ucp_word_node(ir, i as int));
                if !*ucp_inner {
                    lemma_leading_is(leading, i);
                }
                lemma_seen_ucp(ir, flags, i as int, leading, inner0, only0, *ucp_inner);
            }
            N::look(if negated {
                Look::WordAsciiNegate
            } else {
                Look::WordAscii
            })
        },
        _ => ctx.look(anchor, options)?,
    };
    Some(hir)
}

/// Whether some node reached (`flags`) is a dot ([`is_dot`]).
fn has_reached_dot(ir: &Ir, flags: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < ir.nodes.len()
        decreases ir.nodes@.len() - i,
    {
        let n = &ir.nodes[i];
        let reached = match flags.get(i) {
            Some(&f) => f & REACHED != 0,
            None => false,
        };
        if reached && is_dot(ir, NodeId::new(i), &n.kind) {
            return true;
        }
        i += 1;
    }
    false
}

/// [`lower`], with UTF-mode dots as units ([`unit_dot`]) when `units` and
/// the pattern allows it, and as classes of characters otherwise.
#[verifier::spinoff_prover]
fn lower_with<N: Build>(ir: &Ir, tables: &Tables, units: bool) -> (r: Option<Lowered<N>>)
    requires
        ir.wf(),
    ensures
        r matches Some(l) ==> l.facts.newline < 0xff,
        r matches Some(l) ==> reach_facts(ir, l.facts),
        r is Some ==> fragment(ir, tables),
        r matches Some(l) ==> (l.facts.ascii_only ==> word_ascii(tables)),
        r matches Some(l) ==> l.hir.depth() <= hir_depth_bound(),
    decreases (if units { 1int } else { 0int }),
{
    let options = ir.options.compile;
    // Under MATCH_INVALID_UTF a dot does not match an invalid sequence,
    // so it is a class of characters, never units ([`Facts::invalid_utf`]).
    let invalid_utf = options & MATCH_INVALID_UTF != 0;
    // Compile-time ENDANCHORED holds at each fragment's end there, as
    // upstream's interpreter and the VM end the subject at the fragment
    // (`/a/` matches in `a\xffb`): the VM's.
    if invalid_utf && options & ENDANCHORED != 0 {
        return None;
    }
    if invalid_utf && units {
        return lower_with(ir, tables, false);
    }
    let utf = options & UTF != 0;
    let (newline, crlf) = lowering_newline(ir)?;
    let n = ir.nodes.len();
    let root = ir.root.index();
    if root >= n {
        return None;
    }

    // Top down: which nodes are reached, which are in tail position
    // (nothing in the pattern can follow them) and which are characters in
    // a sequence ([`RUN`]).
    let mut flags: Vec<u8> = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut flags, n).ok()?;
    crate::budget::resize_within(&mut flags, n, 0u8);
    // The walk holds at most about one entry per node; the capacity is
    // only a hint, so its failure is not one.
    let mut stack = Vec::new();
    let _ = stack.try_reserve(n);
    stack.push((ir.root, true));
    proof {
        assert forall|j: int| 0 <= j < flags@.len() implies !reached(#[trigger] flags@[j]) && !tailed(flags@[j]) by {
            assert(vstd::pervasive::cloned(0u8, flags@[j]));
            assert(flags@[j] == 0u8);
            assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
        }
        assert(stack@[0] == (ir.root, true));
        assert(stack@ =~= seq![(ir.root, true)]);
    }
    // How often the walk meets the first item (UB1 item 6, [`lead_walk`]).
    let ghost lead: int = match first_item(ir) {
        Some(l) => l.spec_index() as int,
        None => -1,
    };
    let ghost mut occ = lemma_walk_start(ir, lead, flags@);
    let ghost mut dup = false;
    let ghost mut odd = false;
    // (A `while let` loop.)
    loop
        invariant
            flags@.len() == n,
            n == ir.nodes@.len(),
            ir.wf(),
            closed(ir, stack@, flags@),
            covered(stack@, flags@, (ir.root, true)),
            forall|j: int| 0 <= j < flags@.len() && !reached(#[trigger] flags@[j]) ==> !tailed(flags@[j]),
            lead_walk(ir, lead, stack@, flags@, occ, dup, odd, -1, 0),
    ensures
        stack@.len() == 0,
        decreases sw(ir, stack@),
    {
        let ghost s_before = stack@;
        let Some((id, is_tail)) = stack.pop() else {
            break;
        };
        let i = id.index();
        let node = ir.get(id)?;
        proof {
            assert(s_before.last() == (id, is_tail));
            lemma_sw_pop(ir, s_before);
            assert(children_below(&ir.nodes@[i as int].kind, i as int));
        }
        let ghost s0 = stack@;
        proof {
            assert(s_before =~= s0.push((id, is_tail)));
        }
        let ghost p = pw(base_with(ir, 3), (i - 1) as nat);
        let ghost fl0 = flags@;
        let f = flags.get_mut(i)?;
        if *f & REACHED != 0 {
            // The IR is a tree; a shared node is not expected.
            return None;
        }
        proof {
            lemma_mark(*f, is_tail);
        }
        *f |= REACHED | if is_tail { TAIL } else { 0 };
        let ghost marked = flags@;
        proof {
            assert(marked =~= fl0.update(i as int, marked[i as int]));
            lemma_walk_pop(ir, lead, s0, (id, is_tail), fl0, marked, occ, dup, odd);
        }
        let ghost w = walked(node.kind, is_tail);
        match &node.kind {
            NodeKind::Concat(items) => {
                let last = items.len().checked_sub(1);
                // (A `for (k, &c) in items.iter().enumerate()` loop.)
                let mut k: usize = 0;
                while k < items.len()
                    invariant
                        k <= items@.len(),
                        0 <= i < n,
                        n == ir.nodes@.len(),
                        flags@.len() == n,
                        forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i,
                        sw(ir, stack@) <= sw(ir, s0) + k * p,
                        p == pw(base_with(ir, 3), (i - 1) as nat),
                        last == (if items@.len() > 0 { Some((items@.len() - 1) as usize) } else { None::<usize> }),
                        w == Seq::new(items@.len(), |q: int| (items@[q], is_tail && q == items@.len() - 1)),
                        stack@.len() == s0.len() + k,
                        prefix(s0, stack@),
                        forall|q: int| 0 <= q < k ==> stack@[s0.len() + q] == #[trigger] w[q],
                        same_marks(flags@, marked),
                        marked.len() == n,
                        reached(marked[i as int]),
                        tailed(marked[i as int]) == is_tail,
                        ir.nodes@[i as int].kind == NodeKind::Concat(*items),
                        lead_walk(ir, lead, stack@, marked, occ, dup, odd, i as int, k as int),
                    decreases items@.len() - k,
                {
                    let c = items[k];
                    // (`if let Some(NodeKind::Literal(_)) = ir.get(c).map(|n| &n.kind)`.)
                    if let Some(cn) = ir.get(c) {
                        if let NodeKind::Literal(_) = cn.kind {
                            let ghost before = flags@;
                            let fc = flags.get_mut(c.index())?;
                            proof {
                                lemma_run(*fc);
                            }
                            *fc |= RUN;
                            proof {
                                assert forall|j: int| 0 <= j < flags@.len() implies reached(#[trigger] flags@[j])
                                    == reached(marked[j]) && tailed(flags@[j]) == tailed(marked[j]) by {
                                    assert(reached(before[j]) == reached(marked[j]));
                                }
                            }
                        }
                    }
                    proof {
                        lemma_one_more(ir, stack@, (c, is_tail && Some(k) == last), sw(ir, s0), k as nat, i as int);
                        assert(w[k as int] == (c, is_tail && Some(k) == last));
                        let r = lemma_walk_push(ir, lead, stack@, marked, occ, dup, odd, i as int, k as int);
                        occ = r.0;
                        dup = r.1;
                    }
                    stack.push((c, is_tail && Some(k) == last));
                    k += 1;
                }
                proof {
                    if items@.len() > 0 {
                        assert(items@[0].spec_index() < i);
                    }
                    lemma_kids_lighter(ir, i as int, items@.len(), sw(ir, s0), sw(ir, stack@));
                    lemma_walk_done(ir, lead, stack@, marked, occ, dup, odd, i as int, items@.len() as int);
                }
            },
            NodeKind::Alternation(items) => {
                // (`stack.extend(items.iter().map(|&c| (c, is_tail)))`.)
                let mut k: usize = 0;
                while k < items.len()
                    invariant
                        k <= items@.len(),
                        0 <= i < n,
                        n == ir.nodes@.len(),
                        forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i,
                        sw(ir, stack@) <= sw(ir, s0) + k * p,
                        p == pw(base_with(ir, 3), (i - 1) as nat),
                        w == Seq::new(items@.len(), |q: int| (items@[q], is_tail)),
                        stack@.len() == s0.len() + k,
                        prefix(s0, stack@),
                        forall|q: int| 0 <= q < k ==> stack@[s0.len() + q] == #[trigger] w[q],
                        marked.len() == n,
                        reached(marked[i as int]),
                        tailed(marked[i as int]) == is_tail,
                        ir.nodes@[i as int].kind == NodeKind::Alternation(*items),
                        lead_walk(ir, lead, stack@, marked, occ, dup, odd, i as int, k as int),
                    decreases items@.len() - k,
                {
                    let c = items[k];
                    proof {
                        lemma_one_more(ir, stack@, (c, is_tail), sw(ir, s0), k as nat, i as int);
                        assert(w[k as int] == (c, is_tail));
                        let r = lemma_walk_push(ir, lead, stack@, marked, occ, dup, odd, i as int, k as int);
                        occ = r.0;
                        dup = r.1;
                    }
                    stack.push((c, is_tail));
                    k += 1;
                }
                proof {
                    if items@.len() > 0 {
                        assert(items@[0].spec_index() < i);
                    }
                    lemma_kids_lighter(ir, i as int, items@.len(), sw(ir, s0), sw(ir, stack@));
                    lemma_walk_done(ir, lead, stack@, marked, occ, dup, odd, i as int, items@.len() as int);
                }
            },
            NodeKind::Group(c) | NodeKind::Capture { child: c, .. } => {
                proof {
                    lemma_one_more(ir, stack@, (*c, is_tail), sw(ir, s0), 0, i as int);
                    lemma_kids_lighter(ir, i as int, 1, sw(ir, s0), sw(ir, stack@.push((*c, is_tail))));
                    assert(w[0] == (*c, is_tail));
                    let r = lemma_walk_push(ir, lead, stack@, marked, occ, dup, odd, i as int, 0);
                    occ = r.0;
                    dup = r.1;
                    lemma_walk_done(ir, lead, stack@.push((*c, is_tail)), marked, occ, dup, odd, i as int, 1);
                }
                stack.push((*c, is_tail));
            },
            kind => {
                let ghost s1 = stack@;
                push_children(kind, false, &mut stack, Ghost(ir), Ghost(i as int))?;
                proof {
                    if *kind is Repeat {
                        assert(w[0] == (kind->Repeat_0.child, false));
                        let r = lemma_walk_push(ir, lead, s1, marked, occ, dup, odd, i as int, 0);
                        occ = r.0;
                        dup = r.1;
                        lemma_walk_done(ir, lead, stack@, marked, occ, dup, odd, i as int, 1);
                    } else if lead_kind(*kind) {
                        lemma_walk_done(ir, lead, stack@, marked, occ, dup, odd, i as int, 0);
                    } else {
                        lemma_walk_odd(ir, lead, s1, stack@, marked, occ, dup, odd, i as int);
                        odd = true;
                    }
                }
            },
        }
        proof {
            assert(same_marks(marked, flags@)) by {
                assert forall|j: int| 0 <= j < marked.len() implies reached(#[trigger] marked[j]) == reached(flags@[j])
                    && tailed(marked[j]) == tailed(flags@[j]) by {}
            }
            lemma_walk_marks(ir, lead, stack@, marked, flags@, occ, dup, odd, -1, 0);
            assert(prefix(s0, stack@));
            assert forall|k: int| 0 <= k < w.len() implies exists|q: int|
                0 <= q < stack@.len() && stack@[q] == #[trigger] w[k] by {
                assert(stack@[s0.len() + k] == w[k]);
            }
            lemma_closed_step(ir, s0, stack@, fl0, marked, id, is_tail);
            lemma_covered_step(s0, stack@, fl0, marked, id, is_tail, (ir.root, true));
            lemma_closed_marks(ir, stack@, marked, flags@);
            lemma_covered_marks(stack@, marked, flags@, (ir.root, true));
            assert forall|j: int| 0 <= j < flags@.len() && !reached(#[trigger] flags@[j]) implies !tailed(flags@[j]) by {
                assert(reached(marked[j]) == reached(flags@[j]) && tailed(marked[j]) == tailed(flags@[j]));
                if j != i {
                    assert(marked[j] == fl0[j]);
                }
            }
        }
    }
    proof {
        assert(stack@ =~= Seq::<(NodeId, bool)>::empty());
    }
    // `\G` is eligible only as the pattern itself or its first item.
    let leading = match &ir.get(ir.root)?.kind {
        // (`items.first().copied()`.)
        NodeKind::Concat(items) => if !items.is_empty() {
            Some(items[0])
        } else {
            None
        },
        _ => Some(ir.root),
    };
    let ghost walked_flags = flags@;
    proof {
        lemma_walk_met(ir, lead, stack@, flags@, occ, dup, odd);
    }

    // UTF-mode dots as units (#330): the states each node can be entered
    // in, or `None` to lower them as classes.
    let has_dot = utf && has_reached_dot(ir, &flags);
    let entries = if units && has_dot {
        dot_entries(ir, &flags)?
    } else {
        None
    };
    // `\b` and `\B` right after a dot need something after them that
    // consumes a character (checked below).
    let mut word_checks: Vec<usize> = Vec::new();
    // A UCP `\b` or `\B` other than the first item ([`Facts::ascii_reach`]).
    let mut ucp_inner = false;

    let endanchored = options & ENDANCHORED != 0;
    let synthetic = ir.captures.checked_add(1)?;
    // (`..Facts::default()`.)
    let mut facts = Facts {
        utf,
        newline,
        crlf,
        captures: ir.captures,
        synthetic: None,
        circ: false,
        dollar: false,
        nullable: false,
        anchored: options & ANCHORED != 0,
        firstline: options & FIRSTLINE != 0,
        peeks_back: false,
        peeks_ahead: false,
        utf_dot: false,
        invalid_utf,
        ascii_only: false,
        ascii_reach: None,
        line_start: false,
        start_anchored: false,
        size: 0,
    };
    let mut ctx = Ctx { utf, surrogates: !invalid_utf, newline, tables, ascii_word: None, entries };
    // `(?m)^` nodes that need a consuming item after them.
    let mut circ_checks: Vec<usize> = Vec::new();
    let mut repeats = Vec::new();

    let mut hirs: Vec<Option<N>> = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut hirs, n).ok()?;
    // (`hirs.resize_with(n, || None)`.)
    let mut j: usize = 0;
    while j < n
        invariant
            hirs@.len() == j,
            j <= n,
            forall|k: int| 0 <= k < j ==> (#[trigger] hirs@[k]) is None,
        decreases n - j,
    {
        hirs.push(None);
        j += 1;
    }
    // (`vec![Measure { .. }; n]`, which aborts if the allocation fails.)
    let mut measures: Vec<Measure> = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut measures, n).ok()?;
    while measures.len() < n
        invariant
            measures@.len() <= n,
            forall|k: int| 0 <= k < measures@.len() ==> (#[trigger] measures@[k]).depth <= MAX_DEPTH,
            crate::budget::spec_capacity(&measures) >= n,
        decreases n - measures@.len(),
    {
        crate::budget::push_within(&mut measures, Measure { min: 0, size: 0, depth: 0 });
    }

    proof {
        lemma_seen_start(ir, flags@, leading);
    }
    // The bytes of the characters of a sequence, gathered.
    let mut run: Vec<u8> = Vec::new();
    // (A `for (i, node) in ir.nodes.iter().enumerate()` loop.)
    let mut i: usize = 0;
    while i < n
        invariant
            n == ir.nodes@.len(),
            flags@.len() == n,
            hirs@.len() == n,
            measures@.len() == n,
            facts.newline == newline,
            facts.ascii_reach is None,
            newline < 0xff,
            ir.wf(),
            ctx.entries is Some ==> units,
            word_checks@.len() > 0 ==> ctx.entries is Some,
            flags@ == walked_flags,
            closed(ir, Seq::empty(), flags@),
            covered(Seq::empty(), flags@, (ir.root, true)),
            leading == first_item(ir),
            options == ir.options.compile,
            utf == (options & UTF != 0),
            ctx.utf == utf,
            ctx.tables == tables,
            ctx.ok(),
            !(options & MATCH_INVALID_UTF != 0 && options & ENDANCHORED != 0),
            newline_takes(ir),
            forall|j: int|
                0 <= j < i && reached(#[trigger] flags@[j]) ==> maps_node(ir, tables, j, tailed(flags@[j])),
            // RN2: what is lowered is at most four levels per measured
            // level, and no measure passes MAX_DEPTH.
            all_lowered_ok(hirs@, measures@),
            forall|j: int| i <= j < n ==> (#[trigger] hirs@[j]) is None,
            forall|j: int| 0 <= j < n ==> (#[trigger] measures@[j]).depth <= MAX_DEPTH,
            // UB1 item 6: each UCP `\b` so far is the first item, unless
            // one is not (`ucp_inner`).
            lead_seen(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only),
        decreases n - i,
    {
        let node = &ir.nodes[i];
        let f = *flags.get(i)?;
        let ghost (inner0, only0) = (ucp_inner, facts.ascii_only);
        if f & REACHED == 0 {
            proof {
                lemma_seen_step(ir, flags@, i as int, leading, inner0, only0, ucp_inner, facts.ascii_only);
            }
            i += 1;
            continue;
        }
        if reads_multi(ir, &node.kind) {
            return None;
        }
        let (hir, m) = match &node.kind {
            NodeKind::Empty => {
                proof {
                    lemma_seen_other(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only);
                }
                (N::empty(), leaf(0))
            },
            NodeKind::Assertion(anchor) => {
                assertion_checks(i, *anchor, &ctx, &mut facts, &mut circ_checks, &mut word_checks)?;
                let hir = lower_assertion(
                    i,
                    f,
                    *anchor,
                    node.options.compile,
                    leading,
                    endanchored,
                    newline,
                    synthetic,
                    &mut ctx,
                    &mut facts,
                    &mut ucp_inner,
                    Ghost(ir),
                    Ghost(flags@),
                )?;
                (hir, leaf(0))
            },
            NodeKind::Concat(items) => {
                let mut subs: Vec<N> = Vec::new();
                crate::vm::verify::vec_try_reserve_exact(&mut subs, items.len()).ok()?;
                // (`..Measure::default()`.)
                let mut m = Measure { min: 0, size: 0, depth: 1 };
                // Adjacent characters become one literal, which is what
                // `Hir::concat` makes of them.
                run.clear();
                // (A `for &c in items` loop.)
                let mut q: usize = 0;
                while q < items.len()
                    invariant
                        hirs@.len() == n,
                        measures@.len() == n,
                        i < n,
                        all_lowered_ok(hirs@, measures@),
                        forall|j: int| i <= j < n ==> (#[trigger] hirs@[j]) is None,
                        forall|j: int| 0 <= j < n ==> (#[trigger] measures@[j]).depth <= MAX_DEPTH,
                        1 <= m.depth,
                        forall|k: int| 0 <= k < subs@.len() ==> (#[trigger] subs@[k]).depth() + 4 <= 4 * m.depth,
                    decreases items@.len() - q,
                {
                    let c = items[q];
                    q += 1;
                    let cm = *measures.get(c.index())?;
                    let run_char = match &ir.get(c)?.kind {
                        NodeKind::Literal(ch) => {
                            if *flags.get(c.index())? & RUN != 0 {
                                Some(*ch)
                            } else {
                                None
                            }
                        },
                        _ => None,
                    };
                    match run_char {
                        Some(ch) => {
                            push_char(&mut run, ch, utf)?;
                        },
                        None => {
                            if !run.is_empty() {
                                subs.push(N::literal(run.as_slice()));
                                run.clear();
                            }
                            subs.push(take_lowered(&mut hirs, &measures, i, c)?.0);
                        },
                    }
                    m.min = sum(m.min, cm.min);
                    m.size = sum(m.size, cm.size);
                    m.depth = m.depth.max(sum(cm.depth, 1));
                }
                if !run.is_empty() {
                    subs.push(N::literal(run.as_slice()));
                }
                proof {
                    assert(all_le(subs@, (4 * m.depth - 4) as nat));
                    lemma_seen_other(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only);
                }
                (N::concat(subs), m)
            },
            // Lowered with its sequence; here only checked and measured.
            NodeKind::Literal(c) => {
                if f & RUN != 0 {
                    if utf {
                        char::from_u32(*c)?;
                    } else {
                        u8::try_from(*c).ok()?;
                    }
                    let ghost m0 = measures@;
                    *measures.get_mut(i)? = leaf(1);
                    proof {
                        assert forall|j: int| 0 <= j < hirs@.len() && j < measures@.len() implies lowered_ok(
                            #[trigger] hirs@[j],
                            measures@[j],
                        ) by {
                            if j != i {
                                assert(measures@[j] == m0[j]);
                            }
                        }
                        assert forall|j: int| 0 <= j < n implies (#[trigger] measures@[j]).depth <= MAX_DEPTH by {
                            if j != i {
                                assert(measures@[j] == m0[j]);
                            }
                        }
                        lemma_seen_step(ir, flags@, i as int, leading, inner0, only0, ucp_inner, facts.ascii_only);
                    }
                    i += 1;
                    continue;
                }
                proof {
                    lemma_seen_other(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only);
                }
                (ctx.item(ir, NodeId::new(i), &node.kind)?, leaf(1))
            },
            NodeKind::Alternation(items) => {
                let mut subs: Vec<N> = Vec::new();
                crate::vm::verify::vec_try_reserve_exact(&mut subs, items.len()).ok()?;
                let mut m = Measure { min: u32::MAX, size: 0, depth: 1 };
                // (A `for &c in items` loop.)
                let mut q: usize = 0;
                while q < items.len()
                    invariant
                        hirs@.len() == n,
                        measures@.len() == n,
                        i < n,
                        all_lowered_ok(hirs@, measures@),
                        forall|j: int| i <= j < n ==> (#[trigger] hirs@[j]) is None,
                        forall|j: int| 0 <= j < n ==> (#[trigger] measures@[j]).depth <= MAX_DEPTH,
                        1 <= m.depth,
                        forall|k: int| 0 <= k < subs@.len() ==> (#[trigger] subs@[k]).depth() + 4 <= 4 * m.depth,
                    decreases items@.len() - q,
                {
                    let c = items[q];
                    q += 1;
                    let (h, cm) = take_lowered(&mut hirs, &measures, i, c)?;
                    subs.push(h);
                    m.min = m.min.min(cm.min);
                    m.size = sum(m.size, cm.size);
                    m.depth = m.depth.max(sum(cm.depth, 1));
                }
                if items.is_empty() {
                    m.min = 0;
                }
                proof {
                    assert(all_le(subs@, (4 * m.depth - 4) as nat));
                    lemma_seen_other(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only);
                }
                (N::alternation(subs)?, m)
            },
            NodeKind::Group(c) => {
                proof {
                    lemma_seen_other(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only);
                }
                take_lowered(&mut hirs, &measures, i, *c)?
            },
            NodeKind::Capture { group, child } => {
                let (h, cm) = take_lowered(&mut hirs, &measures, i, *child)?;
                let hir = capture(*group, h);
                // (`..cm`.)
                let m = Measure { min: cm.min, size: sum(cm.size, 2), depth: sum(cm.depth, 1) };
                proof {
                    lemma_seen_other(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only);
                }
                (hir, m)
            },
            NodeKind::Repeat(r) => {
                let greedy = match r.greed {
                    Greed::Greedy => true,
                    Greed::Lazy => false,
                    Greed::Possessive => return None,
                };
                repeats.try_reserve(1).ok()?;
                repeats.push((NodeId::new(i), r.greed));
                let (h, cm) = take_lowered(&mut hirs, &measures, i, r.child)?;
                // (`if r.max.is_some_and(|max| max < r.min)`.)
                if let Some(max) = r.max {
                    if max < r.min {
                        return None;
                    }
                }
                // Iterations the automaton holds a copy of the body for.
                let copies = r.max.unwrap_or(r.min.saturating_add(1)).max(1);
                let mut m = Measure {
                    min: cm.min.saturating_mul(r.min),
                    size: sum(cm.size.saturating_mul(copies), 1),
                    depth: sum(cm.depth, 1),
                };
                let hir = if r.max.is_none() && cm.min == 0 {
                    let (hir, depth) = nullable_loop(ir, r.child, h, r.min, greedy, &mut ctx)?;
                    m.depth = m.depth.max(depth);
                    hir
                } else {
                    let (hir, levels) = ctx.repetition(ir, r, h, greedy)?;
                    m.depth = sum(cm.depth, levels);
                    hir
                };
                proof {
                    lemma_seen_other(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only);
                }
                (hir, m)
            },
            kind => {
                if utf && ctx.entries.is_none() && is_dot(ir, NodeId::new(i), kind) {
                    facts.utf_dot = true;
                }
                proof {
                    lemma_seen_other(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only);
                }
                (ctx.item(ir, NodeId::new(i), kind)?, leaf(1))
            },
        };
        if m.depth > MAX_DEPTH || m.size > MAX_SIZE {
            return None;
        }
        proof {
            assert(hir.depth() <= 4 * m.depth);
        }
        let ghost h0 = hirs@;
        let ghost m0 = measures@;
        *hirs.get_mut(i)? = Some(hir);
        *measures.get_mut(i)? = m;
        proof {
            assert forall|j: int| 0 <= j < hirs@.len() && j < measures@.len() implies lowered_ok(#[trigger] hirs@[j], measures@[j]) by {
                if j != i {
                    assert(hirs@[j] == h0[j] && measures@[j] == m0[j]);
                }
            }
            assert forall|j: int| 0 <= j < n implies (#[trigger] measures@[j]).depth <= MAX_DEPTH by {
                if j != i {
                    assert(measures@[j] == m0[j]);
                }
            }
            assert forall|j: int| i + 1 <= j < n implies (#[trigger] hirs@[j]) is None by {
                assert(hirs@[j] == h0[j]);
            }
        }
        i += 1;
    }
    if ucp_inner {
        let reach = ascii_reach(ir, &flags, utf, newline, facts.synthetic.is_some())?;
        if every_unit(&reach) {
            return None;
        }
        proof {
            assert(walk_marks(ir, flags@));
            lemma_kids_closed(ir, tables, flags@);
            assert forall|i: int| #[trigger] marked_reached(flags@, i) implies reach_holds(ir, i, newline, reach) by {
                assert(0 <= i < ir.nodes@.len() && i < flags@.len() && reached(flags@[i]));
            }
        }
        facts.ascii_reach = Some(reach);
    }
    // A `(?m)^` with something after it, anywhere in the rest of the
    // pattern, that must consume a character is never tried at the end of
    // the subject (#275: `(?:^(?:x)?|y)z` qualifies through `z`). A `\b`
    // or `\B` right after a unit dot can hold between the dot's first unit
    // and a continuation unit, so the match must not end there (#330);
    // what consumes after it cannot start on a continuation unit.
    proof {
        assert(word_checks@.len() > 0 ==> units);
    }
    if !circ_checks.is_empty() || !word_checks.is_empty() {
        let follow = follow_min(ir, &measures)?;
        // (A `for i in circ_checks` loop.)
        let mut k: usize = 0;
        while k < circ_checks.len()
            decreases circ_checks@.len() - k,
        {
            if *follow.get(circ_checks[k])? == 0 {
                return None;
            }
            k += 1;
        }
        // (A `for i in word_checks` loop.)
        let mut k: usize = 0;
        while k < word_checks.len()
            invariant
                word_checks@.len() > 0 ==> units,
                ir.wf(),
            decreases word_checks@.len() - k,
        {
            if *follow.get(word_checks[k])? == 0 {
                return lower_with(ir, tables, false);
            }
            k += 1;
        }
    }
    proof {
        lemma_maps_from(ir, tables, flags@, root as nat);
        lemma_seen_word_ascii(ir, tables, flags@, i as int, leading, ucp_inner, facts.ascii_only);
        if facts.ascii_only && facts.ascii_reach is None {
            lemma_seen_done(ir, flags@, i as int, leading, ucp_inner, facts.ascii_only);
            let j = choose|j: int| 0 <= j < n && reached(#[trigger] flags@[j]) && ucp_word_node(ir, j);
            let l = leading->Some_0;
            assert(walk_marks(ir, flags@));
            lemma_lead_only(ir, tables, flags@, occ, odd, l);
        }
    }
    let ghost h0 = hirs@;
    let mut hir = hirs.get_mut(root)?.take()?;
    let m = *measures.get(root)?;
    proof {
        assert(lowered_ok(h0[root as int], measures@[root as int]));
        assert(hir.depth() <= 4 * MAX_DEPTH);
    }
    if endanchored {
        hir = N::concat(vec![hir, N::look(Look::End)]);
    }
    facts.nullable = m.min == 0;
    facts.size = m.size;
    Some(Lowered { hir, facts, repeats, min_len: 0, whole_max: None })
}

/// For each node reached from the root, the fewest characters the rest of
/// the pattern must consume after the node matches: a lower bound, since a
/// repeat's body is followed by what follows the repeat, its further
/// iterations counted as empty. Top down over an explicit stack (design 6
/// rule 3); `measures` holds each node's shortest match.
fn follow_min(ir: &Ir, measures: &[Measure]) -> Option<Vec<u32>>
    requires
        ir.wf(),
{
    let mut follow = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut follow, ir.nodes.len()).ok()?;
    follow.resize(ir.nodes.len(), 0u32);
    let mut stack = Vec::new();
    let _ = stack.try_reserve(ir.nodes.len());
    stack.push((ir.root, 0u32));
    // (A `while let` loop.)
    loop
        invariant
            ir.wf(),
        decreases sw(ir, stack@),
    {
        let ghost s_before = stack@;
        let Some((id, after)) = stack.pop() else {
            break;
        };
        *follow.get_mut(id.index())? = after;
        let node = ir.get(id)?;
        let ghost i: int = id.spec_index() as int;
        proof {
            assert(s_before.last() == (id, after));
            lemma_sw_pop(ir, s_before);
            assert(children_below(&ir.nodes@[i as int].kind, i as int));
        }
        let ghost s0 = stack@;
        let ghost p = pw(base_with(ir, 3), (i - 1) as nat);
        match &node.kind {
            NodeKind::Concat(items) => {
                let mut rest = after;
                // (A `for &c in items.iter().rev()` loop.)
                let mut k = items.len();
                while k > 0
                    invariant
                        k <= items@.len(),
                        0 <= i < ir.nodes@.len(),
                        forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i,
                        sw(ir, stack@) <= sw(ir, s0) + (items@.len() - k) * p,
                        p == pw(base_with(ir, 3), (i - 1) as nat),
                    decreases k,
                {
                    k -= 1;
                    let Some(&c) = items.get(k) else {
                        break;
                    };
                    proof {
                        lemma_one_more(ir, stack@, (c, rest), sw(ir, s0), (items@.len() - k - 1) as nat, i as int);
                    }
                    stack.push((c, rest));
                    rest = sum(rest, measures.get(c.index())?.min);
                }
                proof {
                    if items@.len() > 0 {
                        assert(items@[0].spec_index() < i);
                    }
                    lemma_kids_lighter(ir, i as int, (items@.len() - k) as nat, sw(ir, s0), sw(ir, stack@));
                }
            },
            NodeKind::Alternation(items) => {
                // (`stack.extend(items.iter().map(|&c| (c, after)))`.)
                let mut k: usize = 0;
                while k < items.len()
                    invariant
                        k <= items@.len(),
                        0 <= i < ir.nodes@.len(),
                        forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i,
                        sw(ir, stack@) <= sw(ir, s0) + k * p,
                        p == pw(base_with(ir, 3), (i - 1) as nat),
                    decreases items@.len() - k,
                {
                    let c = items[k];
                    proof {
                        lemma_one_more(ir, stack@, (c, after), sw(ir, s0), k as nat, i as int);
                    }
                    stack.push((c, after));
                    k += 1;
                }
                proof {
                    if items@.len() > 0 {
                        assert(items@[0].spec_index() < i);
                    }
                    lemma_kids_lighter(ir, i as int, items@.len(), sw(ir, s0), sw(ir, stack@));
                }
            },
            NodeKind::Group(c) | NodeKind::Capture { child: c, .. } => {
                proof {
                    lemma_one_more(ir, stack@, (*c, after), sw(ir, s0), 0, i as int);
                    lemma_kids_lighter(ir, i as int, 1, sw(ir, s0), sw(ir, stack@.push((*c, after))));
                }
                stack.push((*c, after));
            },
            NodeKind::Repeat(r) => {
                proof {
                    lemma_one_more(ir, stack@, (r.child, after), sw(ir, s0), 0, i as int);
                    lemma_kids_lighter(ir, i as int, 1, sw(ir, s0), sw(ir, stack@.push((r.child, after))));
                }
                stack.push((r.child, after));
            },
            kind => push_children(kind, 0u32, &mut stack, Ghost(ir), Ghost(i as int))?,
        }
    }
    Some(follow)
}

/// [`dot_entries`]' states: a path enters the node right after a dot,
/// whose continuation units the VM has all taken, so the next unit starts a
/// character or is past the end.
const AFTER_DOT: u8 = 1;
/// A path enters the node right after a character, which a stray
/// continuation unit may follow in an unchecked subject.
const AFTER_CHAR: u8 = 2;
/// (In a node's exits.) A path through the node consumes nothing, so the
/// state after it is the state before it.
const PASS: u8 = 4;

/// The states after a node, given `before` and the node's exits.
fn after(before: u8, exits: u8) -> u8 {
    (exits & !PASS) | if exits & PASS != 0 { before } else { 0 }
}

/// The exits recorded for node `c` (`exits.get(c.index()).copied().unwrap_or(0)`).
fn exit_of(exits: &[u8], c: NodeId) -> u8 {
    match exits.get(c.index()) {
        Some(&e) => e,
        None => 0,
    }
}

/// For each node reached, the states a path can enter it in (#330), or
/// `Some(None)` when the dots cannot be lowered as units. `None` when
/// memory runs out, so the pattern goes to the VM.
///
/// The VM's `.` takes one unit and then every continuation unit after it,
/// never fewer, so after a dot the next unit starts a character. A unit
/// dot ([`unit_dot`]) has to take its continuation units the same way,
/// though regex-automata would give them back to whatever follows if that
/// made a match. Nothing but a dot can start on a continuation unit (every
/// character and class is whole UTF-8 sequences), so a dot entered only
/// after a dot, or at a match start (where the engine sees no continuation
/// unit: `exec`), takes a unit that starts a character first. A dot entered
/// after a character must also take a stray continuation unit, as the VM
/// does. A dot entered both ways cannot be lowered exactly, except for the
/// common repeat of a dot, whose first iteration is the one entered after
/// what precedes the repeat ([`unroll_first`]). A match end after a dot is
/// safe: the longest run is tried first, and it succeeds. `\b` and `\B`
/// after a dot are checked in [`lower_with`].
fn dot_entries(ir: &Ir, flags: &[u8]) -> Option<Option<Vec<u8>>>
    requires
        ir.wf(),
{
    let n = ir.nodes.len();
    // Bottom up (children come first in the arena, as `lower_with`
    // requires): the states after each node, with PASS when it can match
    // empty.
    let mut exits: Vec<u8> = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut exits, n).ok()?;
    crate::budget::resize_within(&mut exits, n, 0u8);
    // (A `for (i, node) in ir.nodes.iter().enumerate()` loop.)
    let mut i: usize = 0;
    while i < n
        invariant
            n == ir.nodes@.len(),
            exits@.len() == n,
        decreases n - i,
    {
        let node = &ir.nodes[i];
        // (`flags.get(i).is_none_or(|f| f & REACHED == 0)`.)
        let unreached = match flags.get(i) {
            Some(&f) => f & REACHED == 0,
            None => true,
        };
        if unreached {
            i += 1;
            continue;
        }
        let e = match &node.kind {
            _ if is_dot(ir, NodeId::new(i), &node.kind) => AFTER_DOT,
            NodeKind::Empty | NodeKind::Assertion(_) => PASS,
            NodeKind::Concat(items) => {
                // (`items.iter().fold(PASS, |acc, &c| after(acc, ex(c)))`.)
                let mut acc = PASS;
                let mut k: usize = 0;
                while k < items.len()
                    decreases items@.len() - k,
                {
                    acc = after(acc, exit_of(&exits, items[k]));
                    k += 1;
                }
                acc
            },
            NodeKind::Alternation(items) => {
                if items.is_empty() {
                    PASS
                } else {
                    // (`items.iter().fold(0, |acc, &c| acc | ex(c))`.)
                    let mut acc = 0u8;
                    let mut k: usize = 0;
                    while k < items.len()
                        decreases items@.len() - k,
                    {
                        acc |= exit_of(&exits, items[k]);
                        k += 1;
                    }
                    acc
                }
            },
            NodeKind::Group(c) | NodeKind::Capture { child: c, .. } => exit_of(&exits, *c),
            NodeKind::Repeat(r) => {
                if r.max == Some(0) {
                    PASS
                } else {
                    exit_of(&exits, r.child) | if r.min == 0 { PASS } else { 0 }
                }
            },
            _ => AFTER_CHAR,
        };
        *exits.get_mut(i)? = e;
        i += 1;
    }
    // Top down.
    let mut entries: Vec<u8> = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut entries, n).ok()?;
    crate::budget::resize_within(&mut entries, n, 0u8);
    // Room for one entry per node up front; each push still makes sure of
    // its own room, as a node can be pushed more than once.
    let mut stack = Vec::new();
    stack.try_reserve(n).ok()?;
    stack.push((ir.root, 0u8));
    // (A `while let` loop.)
    loop
        invariant
            ir.wf(),
        decreases sw(ir, stack@),
    {
        let ghost s_before = stack@;
        let Some((id, state)) = stack.pop() else {
            break;
        };
        *entries.get_mut(id.index())? = state;
        let node = ir.get(id)?;
        let ghost i: int = id.spec_index() as int;
        proof {
            assert(s_before.last() == (id, state));
            lemma_sw_pop(ir, s_before);
            assert(children_below(&ir.nodes@[i as int].kind, i as int));
        }
        let ghost s0 = stack@;
        let ghost p = pw(base_with(ir, 3), (i - 1) as nat);
        match &node.kind {
            _ if is_dot(ir, id, &node.kind) => {
                if state & AFTER_DOT != 0 && state & AFTER_CHAR != 0 {
                    return Some(None);
                }
                proof {
                    lemma_pw_mono(base_with(ir, 3), 0, i as nat);
                }
            },
            NodeKind::Concat(items) => {
                let mut s = state;
                // (A `for &c in items` loop.)
                let mut k: usize = 0;
                while k < items.len()
                    invariant
                        k <= items@.len(),
                        0 <= i < ir.nodes@.len(),
                        forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i,
                        sw(ir, stack@) <= sw(ir, s0) + k * p,
                        p == pw(base_with(ir, 3), (i - 1) as nat),
                    decreases items@.len() - k,
                {
                    let c = items[k];
                    proof {
                        lemma_one_more(ir, stack@, (c, s), sw(ir, s0), k as nat, i as int);
                    }
                    stack.try_reserve(1).ok()?;
                    stack.push((c, s));
                    s = after(s, *exits.get(c.index())?);
                    k += 1;
                }
                proof {
                    if items@.len() > 0 {
                        assert(items@[0].spec_index() < i);
                    }
                    lemma_kids_lighter(ir, i as int, items@.len(), sw(ir, s0), sw(ir, stack@));
                }
            },
            NodeKind::Alternation(items) => {
                // (`stack.extend(items.iter().map(|&c| (c, state)))`.)
                let mut k: usize = 0;
                while k < items.len()
                    invariant
                        k <= items@.len(),
                        0 <= i < ir.nodes@.len(),
                        forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i,
                        sw(ir, stack@) <= sw(ir, s0) + k * p,
                        p == pw(base_with(ir, 3), (i - 1) as nat),
                    decreases items@.len() - k,
                {
                    let c = items[k];
                    proof {
                        lemma_one_more(ir, stack@, (c, state), sw(ir, s0), k as nat, i as int);
                    }
                    stack.try_reserve(1).ok()?;
                    stack.push((c, state));
                    k += 1;
                }
                proof {
                    if items@.len() > 0 {
                        assert(items@[0].spec_index() < i);
                    }
                    lemma_kids_lighter(ir, i as int, items@.len(), sw(ir, s0), sw(ir, stack@));
                }
            },
            NodeKind::Group(c) | NodeKind::Capture { child: c, .. } => {
                proof {
                    lemma_one_more(ir, stack@, (*c, state), sw(ir, s0), 0, i as int);
                    lemma_kids_lighter(ir, i as int, 1, sw(ir, s0), sw(ir, stack@.push((*c, state))));
                }
                stack.try_reserve(1).ok()?;
                stack.push((*c, state));
            },
            NodeKind::Repeat(r) => {
                let dot = is_dot(ir, r.child, &ir.get(r.child)?.kind);
                // (`r.max.is_none_or(|max| max > 1)`.)
                let again = match r.max {
                    None => true,
                    Some(max) => max > 1,
                };
                // A repeated dot's later iterations are lowered apart.
                let loops = if again && !dot {
                    *exits.get(r.child.index())? & !PASS
                } else {
                    0
                };
                proof {
                    lemma_one_more(ir, stack@, (r.child, state | loops), sw(ir, s0), 0, i as int);
                    lemma_kids_lighter(ir, i as int, 1, sw(ir, s0), sw(ir, stack@.push((r.child, state | loops))));
                }
                stack.try_reserve(1).ok()?;
                stack.push((r.child, state | loops));
            },
            kind => push_children(kind, 0u8, &mut stack, Ghost(ir), Ghost(i as int))?,
        }
    }
    Some(Some(entries))
}

/// [`unit_dot`]'s first-unit ranges for the units `lo..=hi`: those that
/// start a character or are no character's, and with `continuation` the
/// continuation units too.
fn push_first(first: &mut Vec<(u32, u32)>, lo: u32, hi: u32, continuation: bool) {
    // (A `for (a, b) in [(lo, hi.min(0x7f)), (lo.max(0xc0), hi)]` loop.)
    let (a, b) = (lo, hi.min(0x7f));
    if a <= b {
        first.push((a, b));
    }
    let (a, b) = (lo.max(0xc0), hi);
    if a <= b {
        first.push((a, b));
    }
    if continuation && lo <= 0xbf && hi >= 0x80 {
        first.push((lo.max(0x80), hi.min(0xbf)));
    }
}

/// A UTF-mode `.` (`except` the newline unit) or `\N` as the VM runs it:
/// one unit, then every continuation unit after it (#330). With
/// `continuation`, the first unit may itself be a continuation unit (a
/// stray one after a character); otherwise it starts a character, or is
/// a unit no character has.
fn unit_dot<N: Build>(except: Option<u8>, continuation: bool) -> (r: N)
    ensures
        r.depth() <= 2,
{
    let mut first: Vec<(u32, u32)> = Vec::new();
    // (`except.map(u32::from)`.)
    match except {
        None => push_first(&mut first, 0, 0xff, continuation),
        Some(nl) => {
            let nl = u32::from(nl);
            if let Some(below) = nl.checked_sub(1) {
                push_first(&mut first, 0, below, continuation);
            }
            push_first(&mut first, nl.saturating_add(1), 0xff, continuation);
        },
    }
    first.sort_unstable();
    let rest: [(u32, u32); 1] = [(0x80, 0xbf)];
    N::concat(
        vec![
            N::ranges(&first, false, false),
            repeat(N::ranges(&rest, false, false), 0, None, true),
        ],
    )
}

/// `first` then `rest` repeated: a repeat of `min..=max` items whose first
/// item is `first` and whose others are `rest` (`max` above 1, or none).
/// Two levels over `first`, or three over `rest`.
fn unroll_first<N: Build>(first: N, rest: N, min: u32, max: Option<u32>, greedy: bool) -> (r: N)
    ensures
        r.depth() <= first.depth() + 2 || r.depth() <= rest.depth() + 3,
{
    // (`max.map(|m| m.saturating_sub(1))`.)
    let tail_max = match max {
        Some(m) => Some(m.saturating_sub(1)),
        None => None,
    };
    let tail = repeat(rest, min.saturating_sub(1), tail_max, greedy);
    let body = N::concat(vec![first, tail]);
    if min == 0 {
        repeat(body, 0, Some(1), greedy)
    } else {
        body
    }
}

/// [`lower`]'s node flags: the root reaches the node.
const REACHED: u8 = 1;
/// Nothing in the pattern can follow the node.
const TAIL: u8 = 2;
/// A character in a sequence, lowered with the sequence's other
/// characters as one literal.
const RUN: u8 = 4;

// ---- The fragment (LE1 (a)) ----
//
// The patterns the lowering takes, as the module doc lists them, over a
// well-formed arena: what [`lower`] and [`check`] return `Some` for lies
// in [`fragment`]. The converse is not claimed: the lowering also sends
// to the VM what it cannot make exact (a multiline `^` with nothing that
// must consume after it, `\b` after a unit dot, the depth and size
// limits), so the fragment is an upper bound on what runs here.

/// A word character of the ASCII tables: a letter, a digit or `_`.
pub(crate) open spec fn word_char(c: u8) -> bool {
    (0x30 <= c <= 0x39) || (0x41 <= c <= 0x5a) || (0x61 <= c <= 0x7a) || c == 0x5f
}

/// The word characters of `t` are ASCII's ([`ascii_word`]).
pub(crate) open spec fn word_ascii(t: &Tables) -> bool {
    forall|c: u8|
        #![trigger t@[crate::tables::CTYPES_OFFSET + c]]
        (t@[crate::tables::CTYPES_OFFSET + c] & crate::tables::CTYPE_WORD != 0) == word_char(c)
}

/// [`word_ascii`] reads only the tables' bytes.
pub(crate) proof fn lemma_word_ascii_view(a: &Tables, b: &Tables)
    requires
        word_ascii(a),
        a@ == b@,
    ensures
        word_ascii(b),
{
    assert forall|c: u8| #![trigger b@[crate::tables::CTYPES_OFFSET + c]]
        (b@[crate::tables::CTYPES_OFFSET + c] & crate::tables::CTYPE_WORD != 0) == word_char(c) by {
        assert(a@[crate::tables::CTYPES_OFFSET + c] == b@[crate::tables::CTYPES_OFFSET + c]);
    }
}

/// The item kinds that map to one `Hir` wherever they are: characters,
/// classes, properties, `.`, `\N`, and `\C` without UTF.
pub(crate) open spec fn maps_item(kind: NodeKind, utf: bool) -> bool {
    match kind {
        NodeKind::Literal(_)
        | NodeKind::CaselessLiteral(_)
        | NodeKind::Class(_)
        | NodeKind::Property(_)
        | NodeKind::AnyChar
        | NodeKind::AnyNotNewline => true,
        NodeKind::AnyCodeUnit => !utf,
        _ => false,
    }
}

/// The anchors that map to one regex-automata look wherever they are:
/// `\A`, `^`, `\z`, `$` under `PCRE2_DOLLAR_ENDONLY`, the multiline `^`
/// and `$`, and `\b`, `\B` without UCP over ASCII word tables. `options`
/// are the node's compile options.
pub(crate) open spec fn maps_look(anchor: Anchor, options: u32, tables: &Tables) -> bool {
    match anchor {
        Anchor::SubjectStart
        | Anchor::Circ
        | Anchor::SubjectEnd
        | Anchor::Dollar { endonly: true }
        | Anchor::CircMultiline { .. }
        | Anchor::DollarMultiline => true,
        Anchor::WordBoundary { .. } => options & UCP == 0 && word_ascii(tables),
        _ => false,
    }
}

/// The pattern's first item: the root, or a root sequence's first item.
pub(crate) open spec fn first_item(ir: &Ir) -> Option<NodeId> {
    match ir.nodes@[ir.root.spec_index() as int].kind {
        NodeKind::Concat(items) => if items@.len() > 0 {
            Some(items@[0])
        } else {
            None
        },
        _ => Some(ir.root),
    }
}

/// Node `i` maps, in tail position (nothing can follow it) when `tail`:
/// a `$` or `\Z` only there, `\G` only as the first item, a repeat only
/// greedy or lazy and with `min <= max`.
pub(crate) open spec fn maps_node(ir: &Ir, tables: &Tables, i: int, tail: bool) -> bool {
    let node = ir.nodes@[i];
    match node.kind {
        NodeKind::Empty
        | NodeKind::Concat(_)
        | NodeKind::Alternation(_)
        | NodeKind::Group(_)
        | NodeKind::Capture { .. } => true,
        NodeKind::Repeat(r) => !(r.greed is Possessive) && !(r.max matches Some(max) && max < r.min),
        NodeKind::Assertion(a) => match a {
            Anchor::Dollar { endonly: false } | Anchor::SubjectEndOrNewline => tail && !multi_newline(ir.newline),
            Anchor::MatchStart => first_item(ir) matches Some(l) && l.spec_index() == i,
            // With UCP too, as ASCII's where the search read ASCII ([`Facts::ascii_only`]).
            Anchor::WordBoundary { .. } => word_ascii(tables),
            // The line anchors read the newline ([`reads_newline`]).
            Anchor::CircMultiline { .. } | Anchor::DollarMultiline => !multi_newline(ir.newline),
            _ => maps_look(a, node.options.compile, tables),
        },
        NodeKind::AnyNotNewline => !multi_newline(ir.newline),
        _ => maps_item(node.kind, ir.options.compile & UTF != 0),
    }
}

/// The children the lowering walks into from a node of kind `kind` in
/// tail position `tail`, each with its own tail position: a sequence's
/// last item and an alternative, group or capture of a tail node are in
/// tail position; a repeat's body never is (an iteration can follow).
pub(crate) open spec fn walked(kind: NodeKind, tail: bool) -> Seq<(NodeId, bool)> {
    match kind {
        NodeKind::Concat(items) => Seq::new(items@.len(), |k: int| (items@[k], tail && k == items@.len() - 1)),
        NodeKind::Alternation(items) => Seq::new(items@.len(), |k: int| (items@[k], tail)),
        NodeKind::Group(c) => seq![(c, tail)],
        NodeKind::Capture { child, .. } => seq![(child, tail)],
        NodeKind::Repeat(r) => seq![(r.child, false)],
        _ => Seq::empty(),
    }
}

/// Node `i`, in tail position `tail`, and everything below it map.
pub(crate) open spec fn maps_from(ir: &Ir, tables: &Tables, i: nat, tail: bool) -> bool
    decreases i,
{
    &&& i < ir.nodes@.len()
    &&& maps_node(ir, tables, i as int, tail)
    &&& forall|k: int|
        #![trigger walked(ir.nodes@[i as int].kind, tail)[k]]
        0 <= k < walked(ir.nodes@[i as int].kind, tail).len() ==> {
            let e = walked(ir.nodes@[i as int].kind, tail)[k];
            e.0.spec_index() < i && maps_from(ir, tables, e.0.spec_index(), e.1)
        }
}

/// The documented fragment: a pattern with a newline of one unit, or of
/// more without `PCRE2_FIRSTLINE` (where no node that maps reads it,
/// [`reads_newline`]), without compile-time `PCRE2_ENDANCHORED` under
/// `PCRE2_MATCH_INVALID_UTF`, whose every node reached from the root maps.
pub(crate) open spec fn fragment(ir: &Ir, tables: &Tables) -> bool {
    &&& !(ir.options.compile & MATCH_INVALID_UTF != 0 && ir.options.compile & ENDANCHORED != 0)
    &&& newline_takes(ir)
    &&& maps_from(ir, tables, ir.root.spec_index(), true)
}

/// `flags` marks the nodes of `ir` as the lowering's top-down walk leaves
/// them: one mark per node, the root reached in tail position, and every
/// entry a reached node walks into reached ([`walked`]). The walk's own
/// marks are the least such; any such marking reaches at least the nodes
/// reachable from the root.
pub(crate) closed spec fn walk_marks(ir: &Ir, flags: Seq<u8>) -> bool {
    &&& flags.len() == ir.nodes@.len()
    &&& closed(ir, Seq::empty(), flags)
    &&& covered(Seq::empty(), flags, (ir.root, true))
}

/// Node `i` is marked reached in `flags`.
pub(crate) closed spec fn marked_reached(flags: Seq<u8>, i: int) -> bool {
    0 <= i < flags.len() && reached(flags[i])
}

/// Every child (`is_child`, of any kind) of a node `flags` marks reached
/// is marked reached too. The walk goes into every child of each kind of
/// node that maps, and a node of another kind with children (a lookaround,
/// an atomic group, a conditional, a scan-substring or script-run group)
/// fails the lowering, so the walk's own marks are closed.
pub(crate) closed spec fn kids_closed(ir: &Ir, flags: Seq<u8>) -> bool {
    forall|p: int, c: NodeId|
        #![trigger marked_reached(flags, p), is_child(&ir.nodes@[p].kind, c)]
        marked_reached(flags, p) && is_child(&ir.nodes@[p].kind, c) ==> marked_reached(flags, c.spec_index() as int)
}

/// The bitmap `set` holds what [`reach_holds`] names for every node of
/// `ir` some walk marking reaches ([`walk_marks`], closed under every kind
/// of child, [`kids_closed`]), so for every node the lowering's walk
/// reached, and so for every node `compile::prov::reached_by` the root
/// ([`lemma_reached_marked`]).
pub(crate) open spec fn reach_bitmap(ir: &Ir, newline: u8, set: [u8; 16]) -> bool {
    exists|flags: Seq<u8>|
        #[trigger] walk_marks(ir, flags) && kids_closed(ir, flags) && forall|i: int|
            #[trigger] marked_reached(flags, i) ==> reach_holds(ir, i, newline, set)
}

/// A child a node that maps names is one the walk goes into: each kind
/// of node with children that maps ([`maps_node`]: a sequence, an
/// alternation, a group, a capture or a repeat) walks into all of them.
proof fn lemma_child_walked(ir: &Ir, tables: &Tables, p: int, t: bool, c: NodeId) -> (k: int)
    requires
        0 <= p < ir.nodes@.len(),
        maps_node(ir, tables, p, t),
        is_child(&ir.nodes@[p].kind, c),
    ensures
        0 <= k < walked(ir.nodes@[p].kind, t).len(),
        walked(ir.nodes@[p].kind, t)[k].0 == c,
{
    match ir.nodes@[p].kind {
        NodeKind::Concat(items) => {
            let i = choose|i: int| 0 <= i < items@.len() && #[trigger] items@[i] == c;
            assert(walked(ir.nodes@[p].kind, t)[i] == (items@[i], t && i == items@.len() - 1));
            i
        },
        NodeKind::Alternation(items) => {
            let i = choose|i: int| 0 <= i < items@.len() && #[trigger] items@[i] == c;
            assert(walked(ir.nodes@[p].kind, t)[i] == (items@[i], t));
            i
        },
        NodeKind::Group(g) => {
            assert(walked(ir.nodes@[p].kind, t) == seq![(g, t)]);
            0
        },
        NodeKind::Capture { child, .. } => {
            assert(walked(ir.nodes@[p].kind, t) == seq![(child, t)]);
            0
        },
        NodeKind::Repeat(r) => {
            assert(walked(ir.nodes@[p].kind, t) == seq![(r.child, false)]);
            0
        },
        _ => 0,
    }
}

/// When the walk is done, every child of a node it marked is marked
/// ([`kids_closed`]), where every node it marked maps.
proof fn lemma_kids_closed(ir: &Ir, tables: &Tables, flags: Seq<u8>)
    requires
        flags.len() == ir.nodes@.len(),
        closed(ir, Seq::empty(), flags),
        forall|i: int|
            0 <= i < flags.len() && reached(#[trigger] flags[i]) ==> maps_node(ir, tables, i, tailed(flags[i])),
    ensures
        kids_closed(ir, flags),
{
    assert forall|p: int, c: NodeId|
        #[trigger] marked_reached(flags, p) && #[trigger] is_child(&ir.nodes@[p].kind, c) implies marked_reached(
        flags,
        c.spec_index() as int,
    ) by {
        let t = tailed(flags[p]);
        let k = lemma_child_walked(ir, tables, p, t, c);
        let w = walked(ir.nodes@[p].kind, t);
        assert(covered(Seq::empty(), flags, w[k]));
    }
}

/// Every node `reached_by` the root is marked reached in a walk marking
/// closed under every kind of child.
pub(crate) proof fn lemma_reached_marked(ir: &Ir, flags: Seq<u8>, i: int)
    requires
        walk_marks(ir, flags),
        kids_closed(ir, flags),
        reached_by(ir, i),
    ensures
        marked_reached(flags, i),
{
    let s = ISet::new(|j: int| marked_reached(flags, j));
    assert(covered(Seq::empty(), flags, (ir.root, true)));
    assert forall|p: int, c: NodeId|
        0 <= p < ir.nodes@.len() && #[trigger] s.contains(p) && #[trigger] is_child(&ir.nodes@[p].kind, c) implies s.contains(
        c.spec_index() as int,
    ) by {
        assert(marked_reached(flags, p));
    }
    assert(reach_closed(ir, s));
    lemma_reached_in(ir, s, i);
}

/// UB1 item 4, the lowering's half: for a pattern in the documented
/// fragment, every walk marking ([`walk_marks`], the lowering's own
/// among them, the least) marks every node `reached_by` the root, through
/// children of every kind: a node the walk reaches maps, and a node that
/// maps has only children the walk goes into ([`lemma_child_walked`]).
pub(crate) proof fn lemma_reached_walked(ir: &Ir, tables: &Tables, flags: Seq<u8>, i: int)
    requires
        fragment(ir, tables),
        walk_marks(ir, flags),
        reached_by(ir, i),
    ensures
        marked_reached(flags, i),
{
    let s = ISet::new(
        |j: int| marked_reached(flags, j) && maps_from(ir, tables, j as nat, tailed(flags[j])),
    );
    assert(covered(Seq::empty(), flags, (ir.root, true)));
    assert(s.contains(ir.root.spec_index() as int));
    assert forall|p: int, c: NodeId|
        0 <= p < ir.nodes@.len() && #[trigger] s.contains(p) && #[trigger] is_child(&ir.nodes@[p].kind, c) implies s.contains(
        c.spec_index() as int,
    ) by {
        let t = tailed(flags[p]);
        assert(maps_from(ir, tables, p as nat, t));
        let k = lemma_child_walked(ir, tables, p, t, c);
        let w = walked(ir.nodes@[p].kind, t);
        assert(w[k].0 == c);
        assert(covered(Seq::empty(), flags, w[k]));
        assert(maps_from(ir, tables, w[k].0.spec_index(), w[k].1));
    }
    assert(reach_closed(ir, s));
    lemma_reached_in(ir, s, i);
}

/// The facts' `ascii_reach` bitmap, when there is one, holds what each
/// node of `ir` the walk reached consumes ([`reach_bitmap`]), and the
/// newline unit when a tail `$` takes it (a synthetic group). A reached
/// `.` or `\N` excludes `ir`'s one-unit newline ([`reach_holds`]).
pub(crate) open spec fn reach_facts(ir: &Ir, f: Facts) -> bool {
    &&& (f.ascii_reach matches Some(set) ==> {
        &&& reach_bitmap(ir, f.newline, set)
        &&& (f.synthetic is Some && f.newline < 0x80 ==> super::consumable(set, f.newline))
    })
    &&& (f.ascii_only && f.ascii_reach is None ==> lead_only(ir))
}

// ---- The leading UCP `\b` (UB1 item 6) ----

/// Node `i` is a `\b` or `\B` under UCP, which the lowering takes as
/// ASCII's ([`Facts::ascii_only`]).
pub(crate) open spec fn ucp_word_node(ir: &Ir, i: int) -> bool {
    &&& ir.nodes@[i].kind matches NodeKind::Assertion(Anchor::WordBoundary { .. })
    &&& ir.nodes@[i].options.compile & UCP != 0
}

/// The kinds of node a pattern the lowering takes has ([`maps_node`]),
/// greed aside: auto-possessification may make a repeat possessive in the
/// IR the compiler compiles.
pub(crate) open spec fn lead_kind(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Empty
        | NodeKind::Concat(_)
        | NodeKind::Alternation(_)
        | NodeKind::Group(_)
        | NodeKind::Capture { .. }
        | NodeKind::Repeat(_)
        | NodeKind::Assertion(_)
        | NodeKind::Literal(_)
        | NodeKind::CaselessLiteral(_)
        | NodeKind::Class(_)
        | NodeKind::Property(_)
        | NodeKind::AnyChar
        | NodeKind::AnyNotNewline
        | NodeKind::AnyCodeUnit => true,
        _ => false,
    }
}

/// Node `l` is the pattern's only UCP `\b`, met once: it is a UCP `\b`
/// ([`ucp_word_node`]), every node `reached_by` the root is of a kind the
/// lowering takes ([`lead_kind`]) and is no other UCP `\b`, `l` is the
/// child of no reached node but the root, and it is the root's sequence's
/// item at no index but its first.
pub(crate) open spec fn lead_at(ir: &Ir, l: int) -> bool {
    let root = ir.root.spec_index() as int;
    &&& 0 <= l < ir.nodes@.len()
    &&& ucp_word_node(ir, l)
    &&& forall|i: int|
        #[trigger] reached_by(ir, i) && 0 <= i < ir.nodes@.len() ==> lead_kind(ir.nodes@[i].kind) && (ucp_word_node(ir, i)
            ==> i == l)
    &&& forall|p: int, c: NodeId|
        #![trigger reached_by(ir, p), is_child(&ir.nodes@[p].kind, c)]
        reached_by(ir, p) && 0 <= p < ir.nodes@.len() && is_child(&ir.nodes@[p].kind, c) && c.spec_index() == l ==> p == root
    &&& (ir.nodes@[root].kind matches NodeKind::Concat(items) ==> forall|k: int|
        1 <= k < items@.len() ==> (#[trigger] items@[k]).spec_index() != l)
}

/// UB1 item 6, the lowering's half: the pattern's only UCP `\b` is its
/// first item ([`first_item`]), met once ([`lead_at`]). `reach_facts`
/// states it of an `ascii_only` pattern without a reach bitmap.
pub(crate) open spec fn lead_only(ir: &Ir) -> bool {
    first_item(ir) matches Some(l) && lead_at(ir, l.spec_index() as int)
}

/// The kinds of node whose children the lowering's walk pushes as
/// [`walked`] lists them.
spec fn walks(kind: NodeKind) -> bool {
    kind is Concat || kind is Alternation || kind is Group || kind is Capture || kind is Repeat
}

/// Some entry of `s` is node `lead`.
spec fn in_stack(s: Seq<(NodeId, bool)>, lead: int) -> bool {
    exists|q: int| 0 <= q < s.len() && #[trigger] s[q].0.spec_index() == lead
}

/// Two entries of `s` are node `lead`.
spec fn twice(s: Seq<(NodeId, bool)>, lead: int) -> bool {
    exists|q1: int, q2: int|
        0 <= q1 < q2 < s.len() && #[trigger] s[q1].0.spec_index() == lead && #[trigger] s[q2].0.spec_index() == lead
}

/// Node `lead` is marked reached.
spec fn lead_reached(flags: Seq<u8>, lead: int) -> bool {
    0 <= lead < flags.len() && reached(flags[lead])
}

/// Every place a reached node of a [`walks`] kind names node `lead` (its
/// entry `k` of [`walked`]) is `occ`, but for node `cur_p`'s entries from
/// `cur_k` on, which the walk has not pushed yet.
spec fn lead_occs(ir: &Ir, lead: int, flags: Seq<u8>, occ: Option<(int, int)>, cur_p: int, cur_k: int) -> bool {
    forall|p: int, k: int|
        #![trigger flags[p], walked(ir.nodes@[p].kind, tailed(flags[p]))[k]]
        0 <= p < flags.len() && reached(flags[p]) && walks(ir.nodes@[p].kind) && 0 <= k < walked(
            ir.nodes@[p].kind,
            tailed(flags[p]),
        ).len() && walked(ir.nodes@[p].kind, tailed(flags[p]))[k].0.spec_index() == lead && (p == cur_p ==> k
            < cur_k) ==> occ == Some((p, k))
}

/// What the walk knows of how often it met node `lead` (the first item):
/// `occ` is the first place it pushed it, `dup` that it pushed it again
/// (so a pop will find it marked and fail), and `odd` that it reached a
/// node of a kind the lowering refuses (which pushes children it does not
/// track).
#[verifier::opaque]
spec fn lead_walk(
    ir: &Ir,
    lead: int,
    s: Seq<(NodeId, bool)>,
    flags: Seq<u8>,
    occ: Option<(int, int)>,
    dup: bool,
    odd: bool,
    cur_p: int,
    cur_k: int,
) -> bool {
    &&& (!odd && occ is None ==> !in_stack(s, lead) && !lead_reached(flags, lead))
    &&& (!odd && occ is Some ==> lead_reached(flags, lead) || in_stack(s, lead))
    &&& (dup ==> in_stack(s, lead) && (lead_reached(flags, lead) || twice(s, lead)))
    &&& (!odd && !dup ==> lead_occs(ir, lead, flags, occ, cur_p, cur_k))
    &&& (odd ==> exists|p: int| 0 <= p < flags.len() && reached(#[trigger] flags[p]) && !lead_kind(ir.nodes@[p].kind))
}

/// The walk starts with the root on its stack, nothing marked.
proof fn lemma_walk_start(ir: &Ir, lead: int, flags: Seq<u8>) -> (occ: Option<(int, int)>)
    requires
        forall|j: int| 0 <= j < flags.len() ==> !reached(#[trigger] flags[j]),
    ensures
        lead_walk(ir, lead, seq![(ir.root, true)], flags, occ, false, false, -1, 0),
{
    reveal(lead_walk);
    let s = seq![(ir.root, true)];
    if ir.root.spec_index() == lead {
        assert(s[0].0.spec_index() == lead);
        Some((-1, 0))
    } else {
        assert forall|q: int| 0 <= q < s.len() implies #[trigger] s[q].0.spec_index() != lead by {
            assert(s[q] == s[0]);
        }
        None
    }
}

/// [`lead_walk`] reads only which nodes are marked reached and in tail
/// position.
proof fn lemma_walk_marks(
    ir: &Ir,
    lead: int,
    s: Seq<(NodeId, bool)>,
    a: Seq<u8>,
    b: Seq<u8>,
    occ: Option<(int, int)>,
    dup: bool,
    odd: bool,
    cur_p: int,
    cur_k: int,
)
    requires
        lead_walk(ir, lead, s, a, occ, dup, odd, cur_p, cur_k),
        same_marks(a, b),
    ensures
        lead_walk(ir, lead, s, b, occ, dup, odd, cur_p, cur_k),
{
    reveal(lead_walk);
    assert(lead_reached(a, lead) == lead_reached(b, lead)) by {
        if 0 <= lead < a.len() {
            assert(reached(a[lead]) == reached(b[lead]));
        }
    }
    if !odd && !dup {
        assert forall|p: int, k: int|
            #![trigger b[p], walked(ir.nodes@[p].kind, tailed(b[p]))[k]]
            0 <= p < b.len() && reached(b[p]) && walks(ir.nodes@[p].kind) && 0 <= k < walked(ir.nodes@[p].kind, tailed(b[p])).len()
                && walked(ir.nodes@[p].kind, tailed(b[p]))[k].0.spec_index() == lead && (p == cur_p ==> k < cur_k) implies occ
            == Some((p, k)) by {
            assert(reached(a[p]) == reached(b[p]) && tailed(a[p]) == tailed(b[p]));
            assert(walked(ir.nodes@[p].kind, tailed(a[p]))[k] == walked(ir.nodes@[p].kind, tailed(b[p]))[k]);
        }
    }
    if odd {
        let p = choose|p: int| 0 <= p < a.len() && reached(#[trigger] a[p]) && !lead_kind(ir.nodes@[p].kind);
        assert(reached(a[p]) == reached(b[p]));
    }
}

/// Popping `(id, t)` and marking it reached keeps [`lead_walk`], with no
/// entry of `id` pushed yet; it fails when `id` was marked already.
proof fn lemma_walk_pop(
    ir: &Ir,
    lead: int,
    s: Seq<(NodeId, bool)>,
    e: (NodeId, bool),
    fl0: Seq<u8>,
    marked: Seq<u8>,
    occ: Option<(int, int)>,
    dup: bool,
    odd: bool,
)
    requires
        lead_walk(ir, lead, s.push(e), fl0, occ, dup, odd, -1, 0),
        0 <= e.0.spec_index() < fl0.len(),
        !reached(fl0[e.0.spec_index() as int]),
        marked.len() == fl0.len(),
        reached(marked[e.0.spec_index() as int]),
        forall|j: int| 0 <= j < fl0.len() && j != e.0.spec_index() ==> marked[j] == fl0[j],
    ensures
        lead_walk(ir, lead, s, marked, occ, dup, odd, e.0.spec_index() as int, 0),
{
    reveal(lead_walk);
    let i = e.0.spec_index() as int;
    let s1 = s.push(e);
    assert(s1[s.len() as int] == e);
    assert forall|q: int| 0 <= q < s.len() implies #[trigger] s1[q] == s[q] by {}
    if in_stack(s1, lead) && i != lead {
        let q = choose|q: int| 0 <= q < s1.len() && #[trigger] s1[q].0.spec_index() == lead;
        assert(q < s.len());
        assert(s[q].0.spec_index() == lead);
    }
    if !odd && occ is None {
        assert(!(s1[s.len() as int].0.spec_index() == lead));
        assert forall|q: int| 0 <= q < s.len() implies #[trigger] s[q].0.spec_index() != lead by {
            assert(s1[q] == s[q]);
        }
    }
    if dup {
        if i == lead {
            assert(!lead_reached(fl0, lead));
            let (q1, q2) = choose|q1: int, q2: int|
                0 <= q1 < q2 < s1.len() && #[trigger] s1[q1].0.spec_index() == lead && #[trigger] s1[q2].0.spec_index() == lead;
            assert(s[q1].0.spec_index() == lead);
            assert(lead_reached(marked, lead));
        } else {
            if lead_reached(fl0, lead) {
                assert(marked[lead] == fl0[lead]);
            } else {
                let (q1, q2) = choose|q1: int, q2: int|
                    0 <= q1 < q2 < s1.len() && #[trigger] s1[q1].0.spec_index() == lead && #[trigger] s1[q2].0.spec_index()
                        == lead;
                assert(q2 < s.len());
                assert(s[q1].0.spec_index() == lead && s[q2].0.spec_index() == lead);
            }
        }
    }
    if !odd && occ is Some {
        if lead_reached(fl0, lead) && 0 <= lead < fl0.len() && lead != i {
            assert(marked[lead] == fl0[lead]);
        }
    }
    if !odd && occ is None {
        if 0 <= lead < fl0.len() && lead != i {
            assert(marked[lead] == fl0[lead]);
        }
    }
    if !odd && !dup {
        assert forall|p: int, k: int|
            #![trigger marked[p], walked(ir.nodes@[p].kind, tailed(marked[p]))[k]]
            0 <= p < marked.len() && reached(marked[p]) && walks(ir.nodes@[p].kind) && 0 <= k < walked(
                ir.nodes@[p].kind,
                tailed(marked[p]),
            ).len() && walked(ir.nodes@[p].kind, tailed(marked[p]))[k].0.spec_index() == lead && (p == i ==> k < 0) implies occ
            == Some((p, k)) by {
            assert(marked[p] == fl0[p]);
        }
    }
    if odd {
        let p = choose|p: int| 0 <= p < fl0.len() && reached(#[trigger] fl0[p]) && !lead_kind(ir.nodes@[p].kind);
        assert(p != i);
        assert(marked[p] == fl0[p]);
    }
}

/// Pushing entry `k` of what node `p` (marked reached) walks into keeps
/// [`lead_walk`] with `p`'s entries up to `k` accounted.
proof fn lemma_walk_push(
    ir: &Ir,
    lead: int,
    s: Seq<(NodeId, bool)>,
    flags: Seq<u8>,
    occ: Option<(int, int)>,
    dup: bool,
    odd: bool,
    p: int,
    k: int,
) -> (r: (Option<(int, int)>, bool))
    requires
        lead_walk(ir, lead, s, flags, occ, dup, odd, p, k),
        0 <= p < flags.len(),
        flags.len() == ir.nodes@.len(),
        reached(flags[p]),
        walks(ir.nodes@[p].kind),
        0 <= k < walked(ir.nodes@[p].kind, tailed(flags[p])).len(),
    ensures
        lead_walk(ir, lead, s.push(walked(ir.nodes@[p].kind, tailed(flags[p]))[k]), flags, r.0, r.1, odd, p, k + 1),
{
    reveal(lead_walk);
    let e = walked(ir.nodes@[p].kind, tailed(flags[p]))[k];
    let s1 = s.push(e);
    assert(s1[s.len() as int] == e);
    assert forall|q: int| 0 <= q < s.len() implies #[trigger] s1[q] == s[q] by {}
    if in_stack(s, lead) {
        let q = choose|q: int| 0 <= q < s.len() && #[trigger] s[q].0.spec_index() == lead;
        assert(s1[q].0.spec_index() == lead);
    }
    if twice(s, lead) {
        let (q1, q2) = choose|q1: int, q2: int|
            0 <= q1 < q2 < s.len() && #[trigger] s[q1].0.spec_index() == lead && #[trigger] s[q2].0.spec_index() == lead;
        assert(s1[q1].0.spec_index() == lead && s1[q2].0.spec_index() == lead);
    }
    if e.0.spec_index() == lead && !odd {
        if occ is None {
            let occ2 = Some((p, k));
            assert(in_stack(s1, lead));
            if !dup {
                assert forall|p2: int, k2: int|
                    #![trigger flags[p2], walked(ir.nodes@[p2].kind, tailed(flags[p2]))[k2]]
                    0 <= p2 < flags.len() && reached(flags[p2]) && walks(ir.nodes@[p2].kind) && 0 <= k2 < walked(
                        ir.nodes@[p2].kind,
                        tailed(flags[p2]),
                    ).len() && walked(ir.nodes@[p2].kind, tailed(flags[p2]))[k2].0.spec_index() == lead && (p2 == p ==> k2 < k
                        + 1) implies occ2 == Some((p2, k2)) by {
                    if !(p2 == p && k2 == k) {
                        assert(occ == Some((p2, k2)));
                    }
                }
            }
            (occ2, dup)
        } else {
            assert(in_stack(s1, lead));
            if lead_reached(flags, lead) {
            } else {
                let q = choose|q: int| 0 <= q < s.len() && #[trigger] s[q].0.spec_index() == lead;
                assert(s1[q].0.spec_index() == lead && s1[s.len() as int].0.spec_index() == lead);
                assert(twice(s1, lead));
            }
            (occ, true)
        }
    } else {
        if !odd && !dup {
            assert forall|p2: int, k2: int|
                #![trigger flags[p2], walked(ir.nodes@[p2].kind, tailed(flags[p2]))[k2]]
                0 <= p2 < flags.len() && reached(flags[p2]) && walks(ir.nodes@[p2].kind) && 0 <= k2 < walked(
                    ir.nodes@[p2].kind,
                    tailed(flags[p2]),
                ).len() && walked(ir.nodes@[p2].kind, tailed(flags[p2]))[k2].0.spec_index() == lead && (p2 == p ==> k2 < k
                    + 1) implies occ == Some((p2, k2)) by {
                if p2 == p && k2 == k {
                    assert(false);
                }
            }
        }
        if !odd && occ is None {
            assert forall|q: int| 0 <= q < s1.len() implies #[trigger] s1[q].0.spec_index() != lead by {
                if q < s.len() {
                    assert(s1[q] == s[q]);
                }
            }
        }
        (occ, dup)
    }
}

/// Once every entry of node `cur_p` is pushed, [`lead_walk`] holds with no
/// node left to account.
proof fn lemma_walk_done(
    ir: &Ir,
    lead: int,
    s: Seq<(NodeId, bool)>,
    flags: Seq<u8>,
    occ: Option<(int, int)>,
    dup: bool,
    odd: bool,
    cur_p: int,
    n: int,
)
    requires
        lead_walk(ir, lead, s, flags, occ, dup, odd, cur_p, n),
        0 <= cur_p < flags.len(),
        walks(ir.nodes@[cur_p].kind) ==> n == walked(ir.nodes@[cur_p].kind, tailed(flags[cur_p])).len(),
    ensures
        lead_walk(ir, lead, s, flags, occ, dup, odd, -1, 0),
{
    reveal(lead_walk);
}

/// A node the lowering refuses, marked reached, makes the walk `odd`; its
/// children, pushed or not, keep [`lead_walk`].
proof fn lemma_walk_odd(
    ir: &Ir,
    lead: int,
    s: Seq<(NodeId, bool)>,
    t: Seq<(NodeId, bool)>,
    flags: Seq<u8>,
    occ: Option<(int, int)>,
    dup: bool,
    odd: bool,
    p: int,
)
    requires
        lead_walk(ir, lead, s, flags, occ, dup, odd, p, 0),
        0 <= p < flags.len(),
        reached(flags[p]),
        !lead_kind(ir.nodes@[p].kind),
        prefix(s, t),
    ensures
        lead_walk(ir, lead, t, flags, occ, dup, true, -1, 0),
{
    reveal(lead_walk);
    if in_stack(s, lead) {
        let q = choose|q: int| 0 <= q < s.len() && #[trigger] s[q].0.spec_index() == lead;
        assert(t[q].0.spec_index() == lead);
    }
    if twice(s, lead) {
        let (q1, q2) = choose|q1: int, q2: int|
            0 <= q1 < q2 < s.len() && #[trigger] s[q1].0.spec_index() == lead && #[trigger] s[q2].0.spec_index() == lead;
        assert(t[q1].0.spec_index() == lead && t[q2].0.spec_index() == lead);
    }
    assert(reached(flags[p]));
}

/// What the walk leaves for UB1 item 6: a node the lowering refuses was
/// reached, or every place a reached node names the first item is `occ`.
#[verifier::opaque]
spec fn walk_met(ir: &Ir, lead: int, flags: Seq<u8>, occ: Option<(int, int)>, odd: bool) -> bool {
    &&& (odd ==> exists|p: int| 0 <= p < flags.len() && reached(#[trigger] flags[p]) && !lead_kind(ir.nodes@[p].kind))
    &&& (!odd ==> lead_occs(ir, lead, flags, occ, -1, 0))
}

/// The walk is done (its stack is empty), so the first item was pushed
/// at most once: [`walk_met`].
proof fn lemma_walk_met(
    ir: &Ir,
    lead: int,
    s: Seq<(NodeId, bool)>,
    flags: Seq<u8>,
    occ: Option<(int, int)>,
    dup: bool,
    odd: bool,
)
    requires
        lead_walk(ir, lead, s, flags, occ, dup, odd, -1, 0),
        s.len() == 0,
    ensures
        walk_met(ir, lead, flags, occ, odd),
{
    reveal(lead_walk);
    reveal(walk_met);
}

/// What the lowering's main loop has seen of UCP `\b`s among the first
/// `i` nodes: unless `inner`, every one it lowered is the first item
/// (`leading`); and when `only`, it lowered one.
#[verifier::opaque]
spec fn lead_seen(ir: &Ir, flags: Seq<u8>, i: int, leading: Option<NodeId>, inner: bool, only: bool) -> bool {
    &&& (!inner ==> forall|j: int|
        0 <= j < i && reached(#[trigger] flags[j]) && ucp_word_node(ir, j) ==> (leading matches Some(l) && l.spec_index()
            == j))
    &&& (only ==> exists|j: int| 0 <= j < i && reached(#[trigger] flags[j]) && ucp_word_node(ir, j))
}


/// Nothing is seen before the first node.
proof fn lemma_seen_start(ir: &Ir, flags: Seq<u8>, leading: Option<NodeId>)
    ensures
        lead_seen(ir, flags, 0, leading, false, false),
{
    reveal(lead_seen);
}

/// [`lead_seen`] after node `i`: a UCP `\b` there is the first item unless
/// `inner` is set, and `only` is set only for one.
proof fn lemma_seen_step(
    ir: &Ir,
    flags: Seq<u8>,
    i: int,
    leading: Option<NodeId>,
    inner0: bool,
    only0: bool,
    inner1: bool,
    only1: bool,
)
    requires
        lead_seen(ir, flags, i, leading, inner0, only0),
        0 <= i < flags.len(),
        inner0 ==> inner1,
        only1 ==> only0 || (reached(flags[i]) && ucp_word_node(ir, i)),
        !inner1 && reached(flags[i]) && ucp_word_node(ir, i) ==> (leading matches Some(l) && l.spec_index() == i),
    ensures
        lead_seen(ir, flags, i + 1, leading, inner1, only1),
{
    reveal(lead_seen);
    if only1 && !only0 {
        assert(0 <= i < i + 1 && reached(flags[i]) && ucp_word_node(ir, i));
    }
    if only1 && only0 {
        let j = choose|j: int| 0 <= j < i && reached(#[trigger] flags[j]) && ucp_word_node(ir, j);
        assert(0 <= j < i + 1);
    }
}

/// [`lead_seen`] after node `i`, which is no UCP `\b`: nothing new is
/// seen ([`lemma_seen_step`] with the values kept), or it is unreached.
proof fn lemma_seen_other(ir: &Ir, flags: Seq<u8>, i: int, leading: Option<NodeId>, inner: bool, only: bool)
    requires
        lead_seen(ir, flags, i, leading, inner, only),
        0 <= i < flags.len(),
        !(ir.nodes@[i].kind is Assertion),
    ensures
        lead_seen(ir, flags, i + 1, leading, inner, only),
{
    lemma_seen_step(ir, flags, i, leading, inner, only, inner, only);
}

/// [`lead_seen`] after node `i`, a UCP `\b` the loop lowered: `inner` set
/// unless it is the first item, and `only` set.
proof fn lemma_seen_ucp(
    ir: &Ir,
    flags: Seq<u8>,
    i: int,
    leading: Option<NodeId>,
    inner0: bool,
    only0: bool,
    inner1: bool,
)
    requires
        lead_seen(ir, flags, i, leading, inner0, only0),
        0 <= i < flags.len(),
        reached(flags[i]),
        ucp_word_node(ir, i),
        inner0 ==> inner1,
        !inner1 ==> (leading matches Some(l) && l.spec_index() == i),
    ensures
        lead_seen(ir, flags, i + 1, leading, inner1, true),
{
    lemma_seen_step(ir, flags, i, leading, inner0, only0, inner1, true);
}

/// [`lead_seen`] after node `i`, no UCP `\b`: nothing changed.
proof fn lemma_seen_not(
    ir: &Ir,
    flags: Seq<u8>,
    i: int,
    leading: Option<NodeId>,
    inner0: bool,
    only0: bool,
    inner1: bool,
    only1: bool,
)
    requires
        lead_seen(ir, flags, i, leading, inner0, only0),
        0 <= i < flags.len(),
        !ucp_word_node(ir, i),
        inner1 == inner0,
        only1 == only0,
    ensures
        lead_seen(ir, flags, i + 1, leading, inner1, only1),
{
    lemma_seen_step(ir, flags, i, leading, inner0, only0, inner1, only1);
}

/// The first item is node `i`.
proof fn lemma_leading_is(leading: Option<NodeId>, i: usize)
    requires
        leading == Some(NodeId::spec_new(i)),
    ensures
        leading matches Some(l) && l.spec_index() == i,
{
    NodeId::lemma_index(NodeId::spec_new(i), i);
}

/// [`lead_seen`] of every node, read out.
proof fn lemma_seen_done(ir: &Ir, flags: Seq<u8>, n: int, leading: Option<NodeId>, inner: bool, only: bool)
    requires
        lead_seen(ir, flags, n, leading, inner, only),
    ensures
        !inner ==> forall|j: int|
            0 <= j < n && reached(#[trigger] flags[j]) && ucp_word_node(ir, j) ==> (leading matches Some(l) && l.spec_index()
                == j),
        only ==> exists|j: int| 0 <= j < n && reached(#[trigger] flags[j]) && ucp_word_node(ir, j),
{
    reveal(lead_seen);
}

/// The walk lowered a UCP `\b` as ASCII's (`only`, [`lead_seen`]) only
/// over tables with ASCII's word characters: every `\b` that maps asks
/// for them ([`maps_node`]).
proof fn lemma_seen_word_ascii(ir: &Ir, tables: &Tables, flags: Seq<u8>, n: int, leading: Option<NodeId>, inner: bool, only: bool)
    requires
        lead_seen(ir, flags, n, leading, inner, only),
        forall|j: int| 0 <= j < n && reached(#[trigger] flags[j]) ==> maps_node(ir, tables, j, tailed(flags[j])),
    ensures
        only ==> word_ascii(tables),
{
    if only {
        lemma_seen_done(ir, flags, n, leading, inner, only);
        let j = choose|j: int| 0 <= j < n && reached(#[trigger] flags[j]) && ucp_word_node(ir, j);
        assert(maps_node(ir, tables, j, tailed(flags[j])));
    }
}

/// A node that maps is of a kind the lowering takes.
proof fn lemma_maps_kind(ir: &Ir, tables: &Tables, i: int, tail: bool)
    requires
        0 <= i < ir.nodes@.len(),
        maps_node(ir, tables, i, tail),
    ensures
        lead_kind(ir.nodes@[i].kind),
{
}

/// UB1 item 6, the lowering's half: where the walk met the first item once
/// (`occ`, [`lead_occs`]), every node it marked maps, and every marked UCP
/// `\b` is the first item `l`, [`lead_only`] holds.
proof fn lemma_lead_only(ir: &Ir, tables: &Tables, flags: Seq<u8>, occ: Option<(int, int)>, odd: bool, l: NodeId)
    requires
        ir.wf(),
        walk_marks(ir, flags),
        forall|i: int| 0 <= i < flags.len() && reached(#[trigger] flags[i]) ==> maps_node(ir, tables, i, tailed(flags[i])),
        first_item(ir) == Some(l),
        ucp_word_node(ir, l.spec_index() as int),
        forall|j: int| 0 <= j < flags.len() && reached(#[trigger] flags[j]) && ucp_word_node(ir, j) ==> j == l.spec_index(),
        walk_met(ir, l.spec_index() as int, flags, occ, odd),
    ensures
        lead_only(ir),
{
    let li = l.spec_index() as int;
    let root = ir.root.spec_index() as int;
    reveal(walk_met);
    if odd {
        let p = choose|p: int| 0 <= p < flags.len() && reached(#[trigger] flags[p]) && !lead_kind(ir.nodes@[p].kind);
        lemma_maps_kind(ir, tables, p, tailed(flags[p]));
    }
    assert(lead_occs(ir, li, flags, occ, -1, 0));
    lemma_kids_closed(ir, tables, flags);
    assert(covered(Seq::empty(), flags, (ir.root, true)));
    assert(reached(flags[root]));
    assert(0 <= li < ir.nodes@.len()) by {
        if let NodeKind::Concat(items) = ir.nodes@[root].kind {
            assert(children_below(&ir.nodes@[root].kind, root));
            assert(items@[0].spec_index() < root);
        }
    }
    assert forall|i: int| #[trigger] reached_by(ir, i) && 0 <= i < ir.nodes@.len() implies lead_kind(ir.nodes@[i].kind) && (
    ucp_word_node(ir, i) ==> i == li) by {
        lemma_reached_marked(ir, flags, i);
        lemma_maps_kind(ir, tables, i, tailed(flags[i]));
    }
    // The root's sequence's first item is a place `occ` names.
    if let NodeKind::Concat(items) = ir.nodes@[root].kind {
        lemma_maps_kind(ir, tables, root, tailed(flags[root]));
        let w = walked(ir.nodes@[root].kind, tailed(flags[root]));
        assert(w[0].0 == items@[0]);
        assert(occ == Some((root, 0int)));
        assert forall|k: int| 1 <= k < items@.len() implies (#[trigger] items@[k]).spec_index() != li by {
            assert(w[k].0 == items@[k]);
        }
    }
    assert forall|p: int, c: NodeId|
        #![trigger reached_by(ir, p), is_child(&ir.nodes@[p].kind, c)]
        reached_by(ir, p) && 0 <= p < ir.nodes@.len() && is_child(&ir.nodes@[p].kind, c) && c.spec_index() == li implies p == root by {
        lemma_reached_marked(ir, flags, p);
        let t = tailed(flags[p]);
        assert(maps_node(ir, tables, p, t));
        let k = lemma_child_walked(ir, tables, p, t, c);
        assert(walks(ir.nodes@[p].kind));
        if ir.nodes@[root].kind is Concat {
            assert(occ == Some((p, k)));
        } else {
            assert(li == root);
            assert(children_below(&ir.nodes@[p].kind, p));
            assert(c.spec_index() < p);
            assert(p < ir.nodes@.len());
        }
    }
}

// The traversal's flags, and what it has left to visit.

spec fn reached(f: u8) -> bool {
    f & REACHED != 0
}

spec fn tailed(f: u8) -> bool {
    f & TAIL != 0
}

/// `a` and `b` mark the same nodes reached and in tail position.
spec fn same_marks(a: Seq<u8>, b: Seq<u8>) -> bool {
    &&& a.len() == b.len()
    &&& forall|j: int|
        0 <= j < a.len() ==> reached(#[trigger] a[j]) == reached(b[j]) && tailed(a[j]) == tailed(b[j])
}

/// Entry `e` is still to be visited (on the stack) or visited as it says.
spec fn covered(s: Seq<(NodeId, bool)>, flags: Seq<u8>, e: (NodeId, bool)) -> bool {
    ||| exists|k: int| 0 <= k < s.len() && s[k] == e
    ||| e.0.spec_index() < flags.len() && reached(flags[e.0.spec_index() as int]) && tailed(
        flags[e.0.spec_index() as int],
    ) == e.1
}

/// Every node visited has the entries it walks into covered.
spec fn closed(ir: &Ir, s: Seq<(NodeId, bool)>, flags: Seq<u8>) -> bool {
    forall|p: int, k: int|
        #![trigger flags[p], walked(ir.nodes@[p].kind, tailed(flags[p]))[k]]
        0 <= p < flags.len() && reached(flags[p]) && 0 <= k < walked(ir.nodes@[p].kind, tailed(flags[p])).len()
            ==> covered(s, flags, walked(ir.nodes@[p].kind, tailed(flags[p]))[k])
}

/// `a` is a prefix of `b`.
spec fn prefix<T>(a: Seq<T>, b: Seq<T>) -> bool {
    a.len() <= b.len() && forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k]
}

proof fn lemma_mark(f: u8, t: bool)
    requires
        !reached(f),
        !reached(f) ==> !tailed(f),
    ensures
        reached(f | (REACHED | if t { TAIL } else { 0u8 })),
        tailed(f | (REACHED | if t { TAIL } else { 0u8 })) == t,
{
    if t {
        assert((f & 1u8 == 0u8 && f & 2u8 == 0u8) ==> ((f | (1u8 | 2u8)) & 1u8 != 0u8 && (f | (1u8 | 2u8)) & 2u8 != 0u8))
            by (bit_vector);
    } else {
        assert((f & 1u8 == 0u8 && f & 2u8 == 0u8) ==> ((f | (1u8 | 0u8)) & 1u8 != 0u8 && (f | (1u8 | 0u8)) & 2u8 == 0u8))
            by (bit_vector);
    }
}

proof fn lemma_run(f: u8)
    ensures
        reached(f | RUN) == reached(f),
        tailed(f | RUN) == tailed(f),
{
    assert(((f | 4u8) & 1u8 != 0u8) == (f & 1u8 != 0u8) && ((f | 4u8) & 2u8 != 0u8) == (f & 2u8 != 0u8))
        by (bit_vector);
}

/// One visit: entry `(id, t)` popped off `s0.push((id, t))`, its node
/// marked (`marked`), and the stack grown to `s1` with what it walks into.
proof fn lemma_covered_step(
    s0: Seq<(NodeId, bool)>,
    s1: Seq<(NodeId, bool)>,
    flags: Seq<u8>,
    marked: Seq<u8>,
    id: NodeId,
    t: bool,
    e: (NodeId, bool),
)
    requires
        covered(s0.push((id, t)), flags, e),
        id.spec_index() < flags.len(),
        !reached(flags[id.spec_index() as int]),
        marked.len() == flags.len(),
        reached(marked[id.spec_index() as int]),
        tailed(marked[id.spec_index() as int]) == t,
        forall|j: int|
            0 <= j < flags.len() && j != id.spec_index() ==> #[trigger] marked[j] == flags[j],
        prefix(s0, s1),
    ensures
        covered(s1, marked, e),
{
    if exists|k: int| 0 <= k < s0.push((id, t)).len() && s0.push((id, t))[k] == e {
        let k = choose|k: int| 0 <= k < s0.push((id, t)).len() && s0.push((id, t))[k] == e;
        if k < s0.len() {
            assert(s1[k] == s0[k]);
        } else {
            assert(e == (id, t));
        }
    } else {
        assert(e.0 != id);
        assert(e.0.spec_index() != id.spec_index());
        assert(marked[e.0.spec_index() as int] == flags[e.0.spec_index() as int]);
    }
}

/// [`lemma_covered_step`] for every node visited, and the one visited now.
proof fn lemma_closed_step(
    ir: &Ir,
    s0: Seq<(NodeId, bool)>,
    s1: Seq<(NodeId, bool)>,
    flags: Seq<u8>,
    marked: Seq<u8>,
    id: NodeId,
    t: bool,
)
    requires
        closed(ir, s0.push((id, t)), flags),
        id.spec_index() < flags.len(),
        !reached(flags[id.spec_index() as int]),
        marked.len() == flags.len(),
        reached(marked[id.spec_index() as int]),
        tailed(marked[id.spec_index() as int]) == t,
        forall|j: int|
            0 <= j < flags.len() && j != id.spec_index() ==> #[trigger] marked[j] == flags[j],
        prefix(s0, s1),
        forall|k: int|
            0 <= k < walked(ir.nodes@[id.spec_index() as int].kind, t).len() ==> exists|q: int|
                0 <= q < s1.len() && s1[q] == #[trigger] walked(ir.nodes@[id.spec_index() as int].kind, t)[k],
    ensures
        closed(ir, s1, marked),
{
    assert forall|p: int, k: int|
        0 <= p < marked.len() && reached(#[trigger] marked[p]) && 0 <= k < walked(
            ir.nodes@[p].kind,
            tailed(marked[p]),
        ).len() implies covered(s1, marked, #[trigger] walked(ir.nodes@[p].kind, tailed(marked[p]))[k]) by {
        if p == id.spec_index() {
            let e = walked(ir.nodes@[p].kind, t)[k];
            let q = choose|q: int| 0 <= q < s1.len() && s1[q] == e;
        } else {
            assert(marked[p] == flags[p]);
            lemma_covered_step(s0, s1, flags, marked, id, t, walked(ir.nodes@[p].kind, tailed(flags[p]))[k]);
        }
    }
}

/// Covering depends only on the marks.
proof fn lemma_covered_marks(s: Seq<(NodeId, bool)>, a: Seq<u8>, b: Seq<u8>, e: (NodeId, bool))
    requires
        covered(s, a, e),
        same_marks(a, b),
    ensures
        covered(s, b, e),
{
    if e.0.spec_index() < a.len() {
        assert(reached(a[e.0.spec_index() as int]) == reached(b[e.0.spec_index() as int]));
    }
}

proof fn lemma_closed_marks(ir: &Ir, s: Seq<(NodeId, bool)>, a: Seq<u8>, b: Seq<u8>)
    requires
        closed(ir, s, a),
        same_marks(a, b),
    ensures
        closed(ir, s, b),
{
    assert forall|p: int, k: int|
        0 <= p < b.len() && reached(#[trigger] b[p]) && 0 <= k < walked(ir.nodes@[p].kind, tailed(b[p])).len()
            implies covered(s, b, #[trigger] walked(ir.nodes@[p].kind, tailed(b[p]))[k]) by {
        assert(reached(a[p]) == reached(b[p]) && tailed(a[p]) == tailed(b[p]));
        lemma_covered_marks(s, a, b, walked(ir.nodes@[p].kind, tailed(a[p]))[k]);
    }
}

/// What a node walks into is below it.
proof fn lemma_walked_below(ir: &Ir, i: int, t: bool, k: int)
    requires
        ir.wf(),
        0 <= i < ir.nodes@.len(),
        0 <= k < walked(ir.nodes@[i].kind, t).len(),
    ensures
        walked(ir.nodes@[i].kind, t)[k].0.spec_index() < i,
{
    assert(children_below(&ir.nodes@[i].kind, i));
    match ir.nodes@[i].kind {
        NodeKind::Concat(items) => assert(items@[k].spec_index() < i),
        NodeKind::Alternation(items) => assert(items@[k].spec_index() < i),
        _ => {},
    }
}

/// When the walk is done (nothing left on the stack), every node it
/// visited, below `j`, maps from there.
proof fn lemma_maps_from(ir: &Ir, tables: &Tables, flags: Seq<u8>, j: nat)
    requires
        ir.wf(),
        flags.len() == ir.nodes@.len(),
        closed(ir, Seq::empty(), flags),
        forall|i: int|
            0 <= i < flags.len() && reached(#[trigger] flags[i]) ==> maps_node(ir, tables, i, tailed(flags[i])),
        j < flags.len(),
        reached(flags[j as int]),
    ensures
        maps_from(ir, tables, j, tailed(flags[j as int])),
    decreases j,
{
    let t = tailed(flags[j as int]);
    let w = walked(ir.nodes@[j as int].kind, t);
    assert forall|k: int| #![trigger w[k]] 0 <= k < w.len() implies w[k].0.spec_index() < j && maps_from(
        ir,
        tables,
        w[k].0.spec_index(),
        w[k].1,
    ) by {
        lemma_walked_below(ir, j as int, t, k);
        assert(covered(Seq::empty(), flags, w[k]));
        lemma_maps_from(ir, tables, flags, w[k].0.spec_index());
    }
}

/// Appends one character, as its UTF-8 encoding or as one byte.
fn push_char(out: &mut Vec<u8>, c: u32, utf: bool) -> Option<()> {
    out.try_reserve(4).ok()?;
    if utf {
        <u8 as CodeUnit>::encode_utf(char::from_u32(c)?, out);
    } else {
        out.push(u8::try_from(c).ok()?);
    }
    Some(())
}

/// One character, as its UTF-8 encoding or as one byte.
fn literal<N: Build>(c: u32, utf: bool) -> (r: Option<N>)
    ensures
        r matches Some(h) ==> h.depth() == 0,
{
    if utf {
        let ch = char::from_u32(c)?;
        Some(N::utf8(ch))
    } else {
        Some(N::literal(&[u8::try_from(c).ok()?]))
    }
}

/// Any character, or any but the newline unit.
fn any<N: Build>(utf: bool, with_surrogates: bool, except: Option<u8>) -> (r: N)
    ensures
        r.depth() <= 3,
{
    let max = if utf { 0x10_ffff } else { 0xff };
    // (`except.map(u32::from)`.)
    let ranges: Vec<(u32, u32)> = match except {
        None => vec![(0, max)],
        Some(0) => vec![(1, max)],
        Some(nl) => {
            let nl = u32::from(nl);
            vec![(0, nl - 1), (nl + 1, max)]
        },
    };
    N::ranges(&ranges, utf, with_surrogates)
}

/// `$` or `\Z` in tail position: the end, or the final newline captured
/// by the synthetic group, then the end. Four levels deep (RN2).
fn tail_end<N: Build>(newline: u8, synthetic: u32) -> (r: N)
    ensures
        r.depth() <= 4,
{
    N::raw_alternation(
        vec![
            N::look(Look::End),
            N::concat(vec![capture(synthetic, N::literal(&[newline])), N::look(Look::End)]),
        ],
    )
}

/// What lowering a node needs besides the node.
struct Ctx<'t> {
    utf: bool,
    /// Classes take the byte forms of the surrogates they contain
    /// ([`class::ranges_hir`]): not under `PCRE2_MATCH_INVALID_UTF`.
    surrogates: bool,
    newline: u8,
    tables: &'t Tables,
    /// Whether the tables' word characters are ASCII's, once asked.
    ascii_word: Option<bool>,
    /// The states each node can be entered in ([`dot_entries`]) when
    /// UTF-mode dots are lowered as units.
    entries: Option<Vec<u8>>,
}

/// Whether the word characters of `tables` are ASCII's: the letters,
/// digits and `_` (`(0..=255u8).all(..)`).
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
pub(crate) fn ascii_word(tables: &Tables) -> (r: bool)
    ensures
        r == word_ascii(tables),
{
    let mut c: u8 = 0;
    loop
        invariant
            forall|d: u8|
                d < c ==> (tables@[crate::tables::CTYPES_OFFSET + d] & crate::tables::CTYPE_WORD != 0) == word_char(d),
        decreases 255 - c,
    {
        // (`c.is_ascii_alphanumeric() || c == b'_'`.)
        let ascii = (b'0' <= c && c <= b'9') || (b'A' <= c && c <= b'Z') || (b'a' <= c && c <= b'z') || c == b'_';
        if tables.is_word(c) != ascii {
            return false;
        }
        if c == 255 {
            assert forall|d: u8| (tables@[crate::tables::CTYPES_OFFSET + d] & crate::tables::CTYPE_WORD != 0) == word_char(d) by {
                if d < c {
                } else {
                    assert(d == c);
                }
            }
            return true;
        }
        c += 1;
    }
}

impl Ctx<'_> {
    /// The cached answer of [`ascii_word`], when asked, is the tables'.
    spec fn ok(&self) -> bool {
        self.ascii_word matches Some(v) ==> v == word_ascii(self.tables)
    }

    /// The single-character item `kind` at node `id`: a UTF-mode dot as
    /// units ([`unit_dot`]) when they are lowered so, else
    /// [`Ctx::char_item`].
    fn item<N: Build>(&self, ir: &Ir, id: NodeId, kind: &NodeKind) -> (r: Option<N>)
        ensures
            r is Some ==> maps_item(*kind, self.utf),
            r matches Some(h) ==> h.depth() <= 3,
    {
        let except = match kind {
            NodeKind::AnyNotNewline => Some(self.newline),
            _ if is_dot(ir, id, kind) => None,
            _ => return self.char_item(kind),
        };
        match &self.entries {
            Some(e) => {
                if self.utf {
                    Some(unit_dot(except, *e.get(id.index())? & AFTER_CHAR != 0))
                } else {
                    self.char_item(kind)
                }
            },
            _ => self.char_item(kind),
        }
    }

    /// The repeat `r` of `sub` (its child lowered), and the `Hir` levels it
    /// adds. A unit dot that may take a continuation unit first (entered
    /// after a character) takes only a unit that starts a character in its
    /// later iterations, which follow a dot ([`dot_entries`]). One level
    /// over `sub`, or (three levels counted) two over `sub` or at most five.
    fn repetition<N: Build>(&self, ir: &Ir, r: &Repeat, sub: N, greedy: bool) -> (res: Option<(N, u32)>)
        ensures
            res matches Some((h, levels)) ==> (levels == 1 && h.depth() <= sub.depth() + 1) || (levels == 3 && (
            h.depth() <= sub.depth() + 2 || h.depth() <= 5)),
    {
        let child = &ir.get(r.child)?.kind;
        let except = match child {
            NodeKind::AnyNotNewline => Some(self.newline),
            _ if is_dot(ir, r.child, child) => None,
            _ => return Some((repeat(sub, r.min, r.max, greedy), 1)),
        };
        // (`self.entries.as_ref().is_some_and(|e| e.get(..).is_some_and(..))`.)
        let first_takes_continuation = self.utf && match &self.entries {
            Some(e) => match e.get(r.child.index()) {
                Some(&s) => s & AFTER_CHAR != 0,
                None => false,
            },
            None => false,
        };
        // (`r.max.is_none_or(|max| max > 1)`.)
        let again = match r.max {
            None => true,
            Some(max) => max > 1,
        };
        if first_takes_continuation && again {
            let rest = unit_dot(except, false);
            Some((unroll_first(sub, rest, r.min, r.max, greedy), 3))
        } else {
            Some((repeat(sub, r.min, r.max, greedy), 1))
        }
    }

    /// A single-character item, or `None` for any other node (or one that
    /// does not map).
    fn char_item<N: Build>(&self, kind: &NodeKind) -> (r: Option<N>)
        ensures
            r is Some ==> maps_item(*kind, self.utf),
            r matches Some(h) ==> h.depth() <= 3,
    {
        let utf = self.utf;
        match kind {
            NodeKind::Literal(c) => literal(*c, utf),
            NodeKind::CaselessLiteral(cl) => {
                let mut ranges: Vec<(u32, u32)> = Vec::new();
                ranges.try_reserve(cl.others.len().checked_add(1)?).ok()?;
                // (`ranges.extend(cl.others.iter().map(|&o| (o, o)))`.)
                let mut k: usize = 0;
                while k < cl.others.len()
                    decreases cl.others@.len() - k,
                {
                    let o = cl.others[k];
                    ranges.push((o, o));
                    k += 1;
                }
                ranges.push((cl.c, cl.c));
                class::hir(&ClassSet::from_ranges(ranges), utf, self.surrogates)
            },
            NodeKind::Class(set) => class::hir(set, utf, self.surrogates),
            NodeKind::Property(p) => {
                let set = ClassSet { ranges: Vec::new(), props: vec![*p], negated: false };
                class::hir(&set, utf, self.surrogates)
            },
            NodeKind::AnyChar => Some(any(utf, self.surrogates, None)),
            NodeKind::AnyNotNewline => Some(any(utf, self.surrogates, Some(self.newline))),
            NodeKind::AnyCodeUnit => {
                if !utf {
                    Some(any(false, false, None))
                } else {
                    None
                }
            },
            _ => None,
        }
    }

    /// Whether the tables' word characters are ASCII's ([`ascii_word`]),
    /// asked once.
    fn word_ascii(&mut self) -> (r: bool)
        requires
            old(self).ok(),
        ensures
            final(self).entries == old(self).entries,
            final(self).utf == old(self).utf,
            final(self).tables == old(self).tables,
            final(self).ok(),
            r == word_ascii(old(self).tables),
    {
        // (`get_or_insert_with`.)
        match self.ascii_word {
            Some(v) => v,
            None => {
                let v = ascii_word(self.tables);
                self.ascii_word = Some(v);
                v
            },
        }
    }

    /// An assertion that maps to one regex-automata look wherever it is;
    /// `None` for the others (`$`, `\Z`, `\G`) and for `\b` that does not
    /// map. `options` are the node's compile options.
    fn look<N: Build>(&mut self, anchor: Anchor, options: u32) -> (r: Option<N>)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).tables == old(self).tables,
            r is Some ==> maps_look(anchor, options, old(self).tables),
            final(self).entries == old(self).entries,
            final(self).utf == old(self).utf,
            r matches Some(h) ==> h.depth() == 0,
    {
        let look = match anchor {
            Anchor::SubjectStart | Anchor::Circ => Look::Start,
            Anchor::SubjectEnd | Anchor::Dollar { endonly: true } => Look::End,
            Anchor::CircMultiline { .. } => Look::StartLF,
            Anchor::DollarMultiline => Look::EndLF,
            Anchor::WordBoundary { negated } => {
                if options & UCP != 0 {
                    return None;
                }
                // (`get_or_insert_with`.)
                let ok = match self.ascii_word {
                    Some(v) => v,
                    None => {
                        let v = ascii_word(self.tables);
                        self.ascii_word = Some(v);
                        v
                    },
                };
                if !ok {
                    return None;
                }
                if negated {
                    Look::WordAsciiNegate
                } else {
                    Look::WordAscii
                }
            },
            Anchor::Dollar { endonly: false } | Anchor::SubjectEndOrNewline | Anchor::MatchStart => {
                return None;
            },
        };
        Some(N::look(look))
    }
}

/// A node split by whether a path through it consumes a character.
struct Parts<N> {
    /// The node.
    whole: N,
    /// Its paths that consume a character, in order; `None`: none.
    ne: Option<N>,
    /// Its paths that consume nothing, in order; `None`: none.
    e: Option<N>,
    /// Every consuming path comes before every empty one.
    consume_first: bool,
    /// The nesting depth of the three `Hir`s, in levels of which each
    /// takes at most two of theirs ([`Parts::ok`]).
    depth: u32,
}

impl<N: Build> Parts<N> {
    /// RN2: the three `Hir`s take at most two levels per counted level
    /// (splitting a sequence nests a concatenation in an alternation, four
    /// levels, for each nullable item, which counts two), and the count
    /// is at least two and at most [`MAX_DEPTH`].
    spec fn ok(&self) -> bool {
        &&& self.whole.depth() <= 2 * self.depth
        &&& self.ne matches Some(h) ==> h.depth() <= 2 * self.depth
        &&& self.e matches Some(h) ==> h.depth() <= 2 * self.depth
        &&& 2 <= self.depth <= MAX_DEPTH
    }
}

/// The three `Hir`s of `p` are at most `b` deep.
spec fn parts_le<N: Build>(p: Parts<N>, b: nat) -> bool {
    &&& p.whole.depth() <= b
    &&& p.ne matches Some(h) ==> h.depth() <= b
    &&& p.e matches Some(h) ==> h.depth() <= b
}

/// How deep [`decompose`] makes a node of kind `kind` whose deepest child
/// is `deepest` levels deep ([`Parts::depth`]): a sequence nests four
/// levels per item, a group none, anything else at most four.
spec fn split_bound(kind: NodeKind, deepest: nat) -> nat {
    match kind {
        NodeKind::Concat(items) => 2 * deepest + 4 * items@.len(),
        NodeKind::Group(_) => 2 * deepest,
        _ => 2 * deepest + 4,
    }
}

/// [`Parts::ok`] for each node's parts not yet taken.
spec fn parts_ok<N: Build>(parts: Seq<Option<Parts<N>>>) -> bool {
    forall|k: int| 0 <= k < parts.len() ==> (#[trigger] parts[k] matches Some(p) ==> p.ok())
}

fn capture<N: Build>(index: u32, sub: N) -> (r: N)
    ensures
        r.depth() <= sub.depth() + 1,
{
    N::capture(index, sub)
}

fn repeat<N: Build>(sub: N, min: u32, max: Option<u32>, greedy: bool) -> (r: N)
    ensures
        r.depth() <= sub.depth() + 1,
{
    N::repeat(sub, min, max, greedy)
}

/// An alternation of the parts present, `None` if there are none.
fn alt<N: Build>(parts: Vec<N>) -> (r: Option<N>)
    ensures
        forall|d: nat| #[trigger] all_le(parts@, d) ==> (r matches Some(h) ==> h.depth() <= d + 3 || h.depth() <= 4),
{
    if parts.is_empty() {
        None
    } else {
        let ghost s = parts@;
        let r = N::alternation(parts);
        proof {
            assert forall|d: nat| #[trigger] all_le(s, d) implies (r matches Some(h) ==> h.depth() <= d + 3 || h.depth()
                <= 4) by {
                if let Some(h) = r {
                    if h.depth() > 4 {
                        let i = choose|i: int| 0 <= i < s.len() && h.depth() <= (#[trigger] s[i]).depth() + 3;
                        assert(s[i].depth() <= d);
                    }
                }
            }
        }
        r
    }
}

/// The alternation of `subs`, as `Hir::alternation` builds it, but without
/// a common prefix factored out unless that keeps the order of the matches
/// (#314).
///
/// `Hir::alternation` rewrites `PX|PY` as `P(?:X|Y)`. Leftmost-first, the
/// first tries every way `P` matches with `X` before any with `Y`; the
/// second tries `X` then `Y` after each way `P` matches. They agree when
/// `P` can match in only one way ([`one_way`]), and not otherwise:
/// `\S+b|\S+c` on "abac" is 0..2, `\S+(?:b|c)` 0..4. For such a prefix the
/// first branch gets an empty optional item in front (`(?:)?`, which
/// matches the empty string in one way), so its first item differs from
/// the others' and nothing past it is factored. (Branches that already
/// start with such items shared the first's prefix past them, so the first
/// now has one more than every other, and only those items are factored.)
///
/// For branches at most `d` deep, at most `max(d, 1) + 3` deep (RN2):
/// flattening takes branches a level down, the guard concatenation adds
/// one over the deeper of the branch and the guard (itself a level deep),
/// and `Hir::alternation` two.
// Verus takes no `vec!`.
#[allow(clippy::vec_init_then_push)]
fn alternation(subs: Vec<Hir>) -> (r: Option<Hir>)
    ensures
        forall|d: nat| #[trigger] hirs_le(subs@, d) ==> (r matches Some(h) ==> hir_depth(h) <= d + 3 || hir_depth(h) <= 4),
{
    let ghost s0 = subs@;
    let ghost dmax = hirs_max(s0);
    // The guard's `(?:)?` is a level deep itself.
    let ghost dg: nat = if dmax >= 1 {
        dmax
    } else {
        1
    };
    proof {
        lemma_hirs_max(s0, 0);
    }
    // Flattened as `Hir::alternation` flattens it, to see what it sees.
    // (A `for sub in subs` loop, taking the branches in order.)
    let mut flat: Vec<Hir> = Vec::new();
    flat.try_reserve(subs.len()).ok()?;
    let mut subs = subs;
    subs.reverse();
    proof {
        assert forall|i: int| 0 <= i < subs@.len() implies hir_depth(#[trigger] subs@[i]) <= dmax by {
            assert(subs@[i] == s0[s0.len() - 1 - i]);
        }
    }
    // (A `while let` loop.)
    loop
        invariant
            hirs_le(subs@, dmax),
            hirs_le(flat@, dmax),
        decreases subs@.len(),
    {
        let ghost s1 = subs@;
        let Some(sub) = subs.pop() else {
            break;
        };
        proof {
            assert(hir_depth(sub) <= dmax) by {
                assert(sub == s1[s1.len() - 1]);
            }
        }
        if let HirKind::Alternation(_) = sub.kind() {
            if let HirKind::Alternation(items) = sub.into_kind() {
                let mut items = items;
                flat.try_reserve(items.len()).ok()?;
                let ghost f0 = flat@;
                let ghost i0 = items@;
                flat.append(&mut items);
                proof {
                    assert forall|i: int| 0 <= i < flat@.len() implies hir_depth(#[trigger] flat@[i]) <= dmax by {
                        if i >= f0.len() {
                            assert(flat@[i] == i0[i - f0.len()]);
                        } else {
                            assert(flat@[i] == f0[i]);
                        }
                    }
                }
            }
        } else {
            flat.push(sub);
        }
    }
    // (A let chain over `flat.first_mut()`.)
    if factors_ambiguous_prefix(&flat) {
        let ghost f0 = flat@;
        if let Some(first) = flat.first_mut() {
            let rest = std::mem::replace(first, Hir::empty());
            let mut seq = Vec::with_capacity(2);
            // (`repeat`, which goes through `Build`: Verus refuses the cycle.)
            seq.push(Hir::repetition(Repetition { min: 0, max: Some(1), greedy: true, sub: Box::new(Hir::empty()) }));
            seq.push(rest);
            proof {
                assert(hirs_le(seq@, dg));
            }
            *first = Hir::concat(seq);
            proof {
                assert(hir_depth(*first) <= dg + 1);
            }
        }
        proof {
            assert forall|i: int| 0 <= i < flat@.len() implies hir_depth(#[trigger] flat@[i]) <= dg + 1 by {
                if i > 0 {
                    assert(flat@[i] == f0[i]);
                }
            }
        }
    }
    proof {
        assert(hirs_le(flat@, dg + 1));
    }
    let r = Hir::alternation(flat);
    proof {
        assert forall|d: nat| #[trigger] hirs_le(s0, d) implies hir_depth(r) <= d + 3 || hir_depth(r) <= 4 by {
            lemma_hirs_max(s0, d);
        }
    }
    Some(r)
}

/// Pushes each child of `kind`, node `i` of `ir`, onto `stack`
/// (`for_each_child`'s order). They weigh less together than node `i`.
fn push_kids(kind: &NodeKind, stack: &mut Vec<NodeId>, Ghost(ir): Ghost<&Ir>, Ghost(i): Ghost<int>)
    requires
        0 <= i < ir.nodes@.len(),
        *kind == ir.nodes@[i].kind,
        children_below(kind, i),
    ensures
        weights_with(ir, 3, final(stack)@) < weights_with(ir, 3, old(stack)@) + pw(base_with(ir, 3), i as nat),
{
    let ghost s0 = stack@;
    let ghost p = pw(base_with(ir, 3), (i - 1) as nat);
    let ghost mut k: nat = 0;
    match kind {
        NodeKind::Concat(items) | NodeKind::Alternation(items) => {
            let mut j: usize = 0;
            while j < items.len()
                invariant
                    j <= items@.len(),
                    0 <= i < ir.nodes@.len(),
                    forall|q: int| 0 <= q < items@.len() ==> (#[trigger] items@[q]).spec_index() < i,
                    weights_with(ir, 3, stack@) <= weights_with(ir, 3, s0) + j * p,
                    p == pw(base_with(ir, 3), (i - 1) as nat),
                decreases items@.len() - j,
            {
                let c = items[j];
                proof {
                    lemma_one_kid(ir, stack@, c, weights_with(ir, 3, s0), j as nat, i);
                }
                stack.push(c);
                j += 1;
            }
            proof {
                if items@.len() > 0 {
                    assert(items@[0].spec_index() < i);
                }
                k = items@.len();
            }
        },
        NodeKind::Group(child)
        | NodeKind::Atomic(child)
        | NodeKind::Capture { child, .. }
        | NodeKind::ScanSubstring { child, .. }
        | NodeKind::ScriptRun { child, .. } => {
            proof {
                lemma_one_kid(ir, stack@, *child, weights_with(ir, 3, s0), 0, i);
                k = 1;
            }
            stack.push(*child);
        },
        NodeKind::Lookaround(l) => {
            proof {
                lemma_one_kid(ir, stack@, l.child, weights_with(ir, 3, s0), 0, i);
                k = 1;
            }
            stack.push(l.child);
        },
        NodeKind::Repeat(r) => {
            proof {
                lemma_one_kid(ir, stack@, r.child, weights_with(ir, 3, s0), 0, i);
                k = 1;
            }
            stack.push(r.child);
        },
        NodeKind::Conditional(c) => {
            if let Condition::Assertion { callout, assertion } = &c.cond {
                if let Some(id) = callout {
                    proof {
                        lemma_one_kid(ir, stack@, *id, weights_with(ir, 3, s0), k, i);
                        k = k + 1;
                    }
                    stack.push(*id);
                }
                proof {
                    lemma_one_kid(ir, stack@, *assertion, weights_with(ir, 3, s0), k, i);
                    k = k + 1;
                }
                stack.push(*assertion);
            }
            proof {
                lemma_one_kid(ir, stack@, c.yes, weights_with(ir, 3, s0), k, i);
                k = k + 1;
            }
            stack.push(c.yes);
            if let Some(no) = c.no {
                proof {
                    lemma_one_kid(ir, stack@, no, weights_with(ir, 3, s0), k, i);
                    k = k + 1;
                }
                stack.push(no);
            }
        },
        _ => {},
    }
    proof {
        lemma_kids_lighter(ir, i, k, weights_with(ir, 3, s0), weights_with(ir, 3, stack@));
    }
}

/// [`lemma_one_more`] for a stack of nodes.
proof fn lemma_one_kid(ir: &Ir, s: Seq<NodeId>, x: NodeId, base: nat, k: nat, i: int)
    requires
        0 <= x.spec_index() < i <= ir.nodes@.len(),
        weights_with(ir, 3, s) <= base + k * pw(base_with(ir, 3), (i - 1) as nat),
    ensures
        weights_with(ir, 3, s.push(x)) <= base + (k + 1) * pw(base_with(ir, 3), (i - 1) as nat),
{
    lemma_weights_with_push(ir, 3, s, x);
    lemma_weight_with_below(ir, 3, x, i);
    let p = pw(base_with(ir, 3), (i - 1) as nat);
    assert((k + 1) * p == k * p + p) by (nonlinear_arith);
}

/// The parts of node `id` among the subtree's `ids`, taken out; `deepest`
/// becomes the deepest of their depth and the depths taken before (so,
/// once a node's children are taken, the deepest child's).
fn take<N: Build>(ids: &[NodeId], parts: &mut [Option<Parts<N>>], id: NodeId, deepest: &mut u32) -> (r: Option<
    Parts<N>,
>)
    requires
        parts_ok(old(parts)@),
        *old(deepest) <= MAX_DEPTH,
    ensures
        final(parts)@.len() == old(parts)@.len(),
        parts_ok(final(parts)@),
        *old(deepest) <= *final(deepest) <= MAX_DEPTH,
        r matches Some(p) ==> p.ok() && p.depth <= *final(deepest),
{
    let k = ids.binary_search(&id).ok()?;
    let p = parts.get_mut(k)?.take()?;
    *deepest = (*deepest).max(p.depth);
    Some(p)
}

/// [`Parts`] of the subtree at `root`, or `None` if it has a construct this
/// does not split (a nullable repeat, a lazy optional repeat) or would grow
/// past [`MAX_SIZE`].
fn decompose<N: Build>(ir: &Ir, root: NodeId, ctx: &mut Ctx<'_>) -> (r: Option<Parts<N>>)
    requires
        ir.wf(),
        old(ctx).ok(),
    ensures
        final(ctx).entries == old(ctx).entries,
        final(ctx).utf == old(ctx).utf,
        final(ctx).tables == old(ctx).tables,
        final(ctx).ok(),
        r matches Some(p) ==> p.ok(),
{
    // The subtree's nodes, children before parents (the arena's order).
    let mut ids = Vec::new();
    let mut stack = vec![root];
    // (A `while let` loop.)
    loop
        invariant
            ir.wf(),
            ctx.ok(),
        decreases weights_with(ir, 3, stack@),
    {
        let ghost s_before = stack@;
        let Some(id) = stack.pop() else {
            break;
        };
        ids.try_reserve(1).ok()?;
        ids.push(id);
        let node = ir.get(id)?;
        proof {
            assert(s_before.last() == id);
            assert(s_before =~= stack@.push(id));
            lemma_weights_with_push(ir, 3, stack@, id);
            assert(children_below(&ir.nodes@[id.spec_index() as int].kind, id.spec_index() as int));
        }
        push_kids(&node.kind, &mut stack, Ghost(ir), Ghost(id.spec_index() as int));
    }
    ids.sort_unstable();
    let mut parts: Vec<Option<Parts<N>>> = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut parts, ids.len()).ok()?;
    // (`parts.resize_with(ids.len(), || None)`.)
    let mut j: usize = 0;
    while j < ids.len()
        invariant
            parts@.len() == j,
            j <= ids@.len(),
            forall|q: int| 0 <= q < j ==> (#[trigger] parts@[q]) is None,
        decreases ids@.len() - j,
    {
        parts.push(None);
        j += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < parts@.len() implies (#[trigger] parts@[j] matches Some(p) ==> p.ok()) by {
            assert(parts@[j] is None);
        }
    }
    // Hir nodes built, counting copies (splitting a sequence copies the
    // rest of it once per nullable item).
    let mut grown = 0u32;
    // (A `for (k, &id) in ids.iter().enumerate()` loop.)
    let mut k: usize = 0;
    while k < ids.len()
        invariant
            parts@.len() == ids@.len(),
            ctx.entries == old(ctx).entries,
            ctx.utf == old(ctx).utf,
            ctx.tables == old(ctx).tables,
            ctx.ok(),
            parts_ok(parts@),
        decreases ids@.len() - k,
    {
        let id = ids[k];
        let node = ir.get(id)?;
        // The deepest child's depth, as `take` takes the children.
        let mut deepest = 0u32;
        let p = match &node.kind {
            NodeKind::Empty => Parts { whole: N::empty(), ne: None, e: Some(N::empty()), consume_first: true, depth: 0 },
            NodeKind::Assertion(a) => {
                let h: N = ctx.look(*a, node.options.compile)?;
                Parts { whole: h.dup(), ne: None, e: Some(h), consume_first: true, depth: 0 }
            },
            NodeKind::Group(c) => take(&ids, &mut parts, *c, &mut deepest)?,
            NodeKind::Capture { group, child } => {
                let c = take(&ids, &mut parts, *child, &mut deepest)?;
                // (`c.ne.map(|h| capture(*group, h))`, and `c.e`'s.)
                let ne = match c.ne {
                    Some(h) => Some(capture(*group, h)),
                    None => None,
                };
                let e = match c.e {
                    Some(h) => Some(capture(*group, h)),
                    None => None,
                };
                Parts { whole: capture(*group, c.whole), ne, e, consume_first: c.consume_first, depth: 0 }
            },
            NodeKind::Alternation(items) => {
                let (mut whole, mut ne, mut e) = (Vec::new(), Vec::new(), Vec::new());
                let mut consume_first = true;
                // (A `for &c in items` loop.)
                let mut q: usize = 0;
                while q < items.len()
                    invariant
                        parts@.len() == ids@.len(),
                        ctx.entries == old(ctx).entries,
                        ctx.utf == old(ctx).utf,
                        ctx.tables == old(ctx).tables,
                        ctx.ok(),
                        parts_ok(parts@),
                        deepest <= MAX_DEPTH,
                        all_le(whole@, 2 * deepest as nat),
                        all_le(ne@, 2 * deepest as nat),
                        all_le(e@, 2 * deepest as nat),
                    decreases items@.len() - q,
                {
                    let c = take(&ids, &mut parts, items[q], &mut deepest)?;
                    q += 1;
                    // (`consume_first &= ..`.)
                    consume_first = consume_first && (c.consume_first && (e.is_empty() || c.ne.is_none()));
                    whole.push(c.whole);
                    // (`ne.extend(c.ne)` and `e.extend(c.e)`.)
                    if let Some(h) = c.ne {
                        ne.push(h);
                    }
                    if let Some(h) = c.e {
                        e.push(h);
                    }
                }
                Parts { whole: N::alternation(whole)?, ne: alt(ne), e: alt(e), consume_first, depth: 0 }
            },
            NodeKind::Concat(items) => {
                // From the end: `rest` is the sequence after the item, and
                // `rest_size` its pattern length, a measure of its `Hir`.
                let mut rest_size = 0u32;
                let mut rest = Parts { whole: N::empty(), ne: None, e: Some(N::empty()), consume_first: true, depth: 0 };
                // (A `for &c in items.iter().rev()` loop.)
                let mut q = items.len();
                while q > 0
                    invariant
                        q <= items@.len(),
                        parts@.len() == ids@.len(),
                        ctx.entries == old(ctx).entries,
                        ctx.utf == old(ctx).utf,
                        ctx.tables == old(ctx).tables,
                        ctx.ok(),
                        parts_ok(parts@),
                        deepest <= MAX_DEPTH,
                        // Each item split so far nests the rest at most
                        // four levels deeper.
                        rest.whole.depth() <= 2 * deepest + 4 * (items@.len() - q),
                        rest.ne matches Some(h) ==> h.depth() <= 2 * deepest + 4 * (items@.len() - q),
                        rest.e matches Some(h) ==> h.depth() <= 2 * deepest + 4 * (items@.len() - q),
                    decreases q,
                {
                    q -= 1;
                    let Some(&c) = items.get(q) else {
                        break;
                    };
                    let y = take(&ids, &mut parts, c, &mut deepest)?;
                    let ghost bound: nat = (2 * deepest + 4 * (items@.len() - q - 1)) as nat;
                    // (`ir.get(c).map_or(1, |n| n.span.end.saturating_sub(n.span.start))`.)
                    let size = match ir.get(c) {
                        Some(n) => n.span.end.saturating_sub(n.span.start),
                        None => 1,
                    };
                    rest_size = rest_size.saturating_add(u32::try_from(size).unwrap_or(u32::MAX));
                    grown = grown.saturating_add(rest_size.saturating_mul(2));
                    let whole = N::concat(vec![y.whole.dup(), rest.whole.dup()]);
                    rest = match y.e {
                        // `y` always consumes: so does every path.
                        None => Parts { whole: whole.dup(), ne: Some(whole), e: None, consume_first: true, depth: 0 },
                        Some(ye) => {
                            let mut ne = Vec::new();
                            if let Some(yne) = y.ne {
                                ne.push(N::concat(vec![yne, rest.whole]));
                            }
                            if let Some(rne) = rest.ne {
                                ne.push(N::concat(vec![ye.dup(), rne]));
                            }
                            // (`rest.e.map(|re| Hir::concat(vec![ye, re]))`.)
                            let e = match rest.e {
                                Some(re) => Some(N::concat(vec![ye, re])),
                                None => None,
                            };
                            proof {
                                assert(all_le(ne@, bound + 1));
                            }
                            Parts { whole, ne: alt(ne), e, consume_first: y.consume_first && rest.consume_first, depth: 0 }
                        },
                    };
                }
                rest
            },
            NodeKind::Repeat(r) => {
                let greedy = match r.greed {
                    Greed::Greedy => true,
                    Greed::Lazy => false,
                    Greed::Possessive => return None,
                };
                let c = take(&ids, &mut parts, r.child, &mut deepest)?;
                if c.e.is_some() {
                    return None;
                }
                let whole = ctx.repetition(ir, r, c.whole.dup(), greedy)?.0;
                if r.max == Some(0) {
                    Parts { whole, ne: None, e: Some(N::empty()), consume_first: true, depth: 0 }
                } else if r.min == 0 {
                    // (`Repeat { min: 1, ..*r }`.)
                    let once = Repeat { child: r.child, min: 1, max: r.max, greed: r.greed };
                    Parts {
                        whole,
                        ne: Some(ctx.repetition(ir, &once, c.whole, greedy)?.0),
                        e: Some(N::empty()),
                        // A lazy repeat tries no iteration first.
                        consume_first: greedy,
                        depth: 0,
                    }
                } else {
                    Parts { whole: whole.dup(), ne: Some(whole), e: None, consume_first: true, depth: 0 }
                }
            },
            kind => {
                let h: N = ctx.item(ir, id, kind)?;
                Parts { whole: h.dup(), ne: Some(h), e: None, consume_first: true, depth: 0 }
            },
        };
        proof {
            assert(parts_le(p, split_bound(node.kind, deepest as nat)));
            assert(node.kind is Group ==> 2 <= deepest);
        }
        let mut p = p;
        // Splitting a sequence nests two levels per item that can match
        // empty (an alternation in a concatenation).
        p.depth = match &node.kind {
            NodeKind::Concat(items) => {
                let nullable = u32::try_from(items.len()).unwrap_or(u32::MAX);
                sum(deepest, sum(nullable.saturating_mul(2), 2))
            },
            NodeKind::Group(_) => deepest,
            _ => sum(deepest, 2),
        };
        if grown > MAX_SIZE || p.depth > MAX_DEPTH {
            return None;
        }
        proof {
            assert(p.ok());
        }
        let ghost before = parts@;
        *parts.get_mut(k)? = Some(p);
        proof {
            assert forall|j: int| 0 <= j < parts@.len() implies (#[trigger] parts@[j] matches Some(p) ==> p.ok()) by {
                if j != k {
                    assert(parts@[j] == before[j]);
                }
            }
        }
        k += 1;
    }
    let k = ids.binary_search(&root).ok()?;
    parts.get_mut(k)?.take()
}

/// `ne` repeated any number of times (`nullable_loop`'s `star`).
fn star<N: Build>(ne: &N, greedy: bool) -> (r: N)
    ensures
        r.depth() <= ne.depth() + 1,
{
    repeat(ne.dup(), 0, None, greedy)
}

/// `e` at most once (`nullable_loop`'s `optional`).
fn optional<N: Build>(e: N) -> (r: N)
    ensures
        r.depth() <= e.depth() + 1,
{
    repeat(e, 0, Some(1), true)
}

/// An unlimited repeat of `body` (which can match empty) at least `min`
/// times, as PCRE runs it: the loop ends after an iteration that matched
/// empty (upstream's `KETRMAX`, design 4.3), and that iteration's captures
/// stay. regex-automata instead drops a path that returns to the loop at
/// the same position, which can change the captures and the order of the
/// paths. So the body is split into its consuming and its empty paths
/// (`decompose`): the loop repeats the consuming ones, then tries the
/// empty ones once. That keeps PCRE's order when every consuming path of
/// the body comes before every empty one; other bodies go to the VM. The
/// first `min - 1` iterations are plain copies, as upstream's are.
fn nullable_loop<N: Build>(ir: &Ir, child: NodeId, body: N, min: u32, greedy: bool, ctx: &mut Ctx<'_>) -> (r: Option<(N, u32)>)
    requires
        ir.wf(),
        old(ctx).ok(),
    ensures
        final(ctx).entries == old(ctx).entries,
        final(ctx).utf == old(ctx).utf,
        final(ctx).tables == old(ctx).tables,
        final(ctx).ok(),
        // RN2: two levels over `body`, or two per counted level.
        r matches Some((h, d)) ==> d <= MAX_DEPTH + 3 && (h.depth() <= body.depth() + 2 || h.depth() <= 2 * d),
{
    let ghost db = body.depth();
    let parts = decompose(ir, child, ctx)?;
    let depth = sum(parts.depth, 3);
    let ghost p2: nat = 2 * parts.depth as nat;
    if !parts.consume_first {
        return None;
    }
    let mut seq = Vec::new();
    if min >= 2 {
        seq.push(repeat(body, min - 1, Some(min - 1), greedy));
    }
    let last = if min == 0 {
        if greedy {
            // `x*`: consuming iterations, then one empty one if it matches.
            // (`ne.map(star).into_iter().chain(e.map(optional)).collect()`.)
            let mut items = Vec::new();
            if let Some(ne) = &parts.ne {
                items.push(star(ne, greedy));
            }
            if let Some(e) = parts.e {
                items.push(optional(e));
            }
            proof {
                assert(all_le(items@, p2 + 1));
            }
            N::concat(items)
        } else {
            // `x*?`: an empty iteration only repeats a path already tried.
            // (`ne.map_or_else(Hir::empty, star)`.)
            match &parts.ne {
                Some(ne) => star(ne, greedy),
                None => N::empty(),
            }
        }
    } else {
        // `x+`, `x+?`: one iteration, consuming (then the loop) or empty.
        let mut first = Vec::new();
        if let Some(ne) = &parts.ne {
            let mut s = vec![ne.dup(), star(ne, greedy)];
            if greedy {
                if let Some(e) = &parts.e {
                    s.push(optional(e.dup()));
                }
            }
            proof {
                assert(all_le(s@, p2 + 1));
            }
            first.push(N::concat(s));
        }
        // (`first.extend(parts.e)`.)
        if let Some(e) = parts.e {
            first.push(e);
        }
        proof {
            assert(all_le(first@, p2 + 2));
        }
        alt(first)?
    };
    let ghost b: nat = if db + 1 >= p2 + 5 {
        db + 1
    } else {
        p2 + 5
    };
    seq.push(last);
    proof {
        assert(all_le(seq@, b));
    }
    Some((N::concat(seq), depth))
}

/// Whether `Hir::alternation` would factor out of `alts` (flattened) a
/// common prefix with an item that can match in more than one way: it
/// factors the longest common prefix of the items of concatenations when
/// every branch is one.
fn factors_ambiguous_prefix(alts: &[Hir]) -> bool {
    // (A let-else over `split_first().map(..)`.)
    if alts.is_empty() {
        return false;
    }
    let HirKind::Concat(first) = alts[0].kind() else {
        return false;
    };
    if alts.len() == 1 {
        return false;
    }
    let mut len = first.len();
    // (A `for h in rest` loop.)
    let mut k: usize = 1;
    while k < alts.len()
        invariant
            len <= first@.len(),
        decreases alts@.len() - k,
    {
        let HirKind::Concat(items) = alts[k].kind() else {
            return false;
        };
        // The leading items that agree, at most `len` of them (a `zip`,
        // `take`, `take_while` and `count`).
        let mut n: usize = 0;
        while n < len && n < first.len() && n < items.len() && first[n] == items[n]
            invariant
                n <= len,
            decreases len - n,
        {
            n += 1;
        }
        len = n;
        if len == 0 {
            return false;
        }
        k += 1;
    }
    // (A `get(..len)` and `any`.)
    let mut j: usize = 0;
    while j < len && j < first.len()
        decreases len - j,
    {
        if !one_way(&first[j]) {
            return true;
        }
        j += 1;
    }
    false
}

/// Whether `h` matches in at most one way from any position: it has one
/// length and no group (so one end), or it is a group around such a node.
fn one_way(h: &Hir) -> bool {
    let mut h = h;
    // Each step goes into a capture group's body. A `Hir` is a finite tree
    // of `Box`es, so the walk ends; `steps` bounds it for Verus, which sees
    // `Hir` as opaque, and no tree in memory is deep enough to use it up.
    // Running out answers `false`, which only keeps the alternation from
    // being factored.
    let mut steps: usize = usize::MAX;
    loop
        decreases steps,
    {
        let p = h.properties();
        if p.minimum_len().is_none() || p.minimum_len() != p.maximum_len() {
            return false;
        }
        if p.explicit_captures_len() == 0 {
            return true;
        }
        match h.kind() {
            HirKind::Capture(c) => {
                if steps == 0 {
                    return false;
                }
                steps -= 1;
                h = &c.sub;
            },
            _ => return false,
        }
    }
}

} // verus!
