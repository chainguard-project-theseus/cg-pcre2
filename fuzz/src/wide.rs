//! The `regex_wide` target (#216, design 4.9): the `regex` target's input
//! with a width byte in front, compiled and matched through `Regex<u16>`
//! or `Regex<u32>`.
//!
//! An input is one width byte (bit 0 clear: 16 bits, set: 32 bits), then
//! an input of the `regex` target (`crate::Input`). Its pattern and
//! subject bytes are read as little-endian code units of that width, and
//! a trailing partial unit is dropped. The header's pattern length counts
//! bytes; its start offset counts units. The option words are the
//! `regex` target's, so `PCRE2_UTF` and `PCRE2_NO_UTF_CHECK` reach the
//! UTF-16 and UTF-32 paths, invalid subjects included.
//!
//! [`check`] applies the `regex` target's properties (no panic, no
//! internal error, the ovector contract, the heap limit, small-limit
//! results equal default-limit results), with the error codes and texts of
//! the width. There is no linear property: a wide pattern always runs on
//! the VM (design 4.9 rule 6), which [`check`] asserts instead.
//!
//! In its place there is a cross-width property (#446, [`check_widths`]):
//! when the pattern and the subject are both Unicode scalar values, the
//! same text compiled and matched at u8, u16 and u32 in UTF mode gives the
//! same result, its offsets mapped to scalar positions. This checks the
//! per-width lowering (design 4.9 rule 3) and the UTF-16 and UTF-32
//! decoders against the 8-bit path, which the `regex` target checks.
//!
//! The property is advisory in the fuzz binary: it runs only with
//! `CG_PCRE2_CROSS_WIDTH=1` in the environment (`CG_PCRE2_CROSS_WIDTH=1 make
//! fuzz`), so a random presubmit run
//! cannot fail on a new disagreement. The crate's tests always run it, over
//! the seeds and the regression inputs (in the `fuzz` check, before the
//! campaign), so that check stays deterministic. No CI leg runs it on random
//! input; campaigns are manual.
//! New disagreements go to the tracking issue (#571).
//!
//! The mutator ([`mutate`], [`crossover`]) transcodes the pattern to UTF-8,
//! runs the grammar-aware mutator on it, and transcodes the result back,
//! so wide patterns get the same structural mutations as 8-bit ones.
//! Patterns that do not transcode (lone surrogates, values above
//! U+10FFFF) go to libFuzzer's byte mutator. A share of mutations writes
//! one edge value ([`WIDE_UNITS`]: surrogates, a pair, noncharacters, the
//! end of UTF-32 and past it) into the pattern or the subject, since the
//! grammar writes only ASCII escapes.
//!
//! Seeds are upstream's testinput11 and testinput12 (the 16- and 32-bit
//! tests) converted to each width as pcre2test does: UTF-8 transcoded in
//! UTF mode, one unit per byte or escaped value otherwise.

use cg_pcre2::linear::runs_linear;
use cg_pcre2::options::{
    EXTRA_ALLOW_SURROGATE_ESCAPES, NO_START_OPTIMIZE, PARTIAL_HARD, UNSET, USE_OFFSET_LIMIT, UTF,
};
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::{CompileOptions, MatchState, MatchStatus, Regex, Width, codes};
use cg_pcre2_testdata::{Piece, TestFile};

use crate::grammar::{self, Plan};
use crate::seed::Matching;
use crate::{
    HEADER_LEN, Input, LIMIT_ERRORS, LIMITS_AT, MAX_LEN, PLEN_AT, UNTOUCHED, budget_limit,
    check_compile_error, check_heap, check_match_error, check_outcome, default_limits, split_input,
    without_trailer,
};

#[cfg(test)]
thread_local! {
    /// Test-only: perturb the default-limit rerun's ovector so the limits
    /// property fails.
    static FORCE_LIMITS_DISAGREEMENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The width byte for `U`.
fn width_byte<U: CodeUnit>() -> u8 {
    u8::from(U::WIDTH == Width::W32)
}

/// The code units of `bytes`, little-endian; a trailing partial unit is
/// dropped.
pub fn units<U: CodeUnit>(bytes: &[u8]) -> Vec<U> {
    let n = size_of::<U>();
    bytes
        .chunks_exact(n)
        .filter_map(|c| {
            let mut b = [0u8; 4];
            b.get_mut(..n)?.copy_from_slice(c);
            U::from_value(u32::from_le_bytes(b))
        })
        .collect()
}

/// The little-endian bytes of `units`.
pub fn bytes<U: CodeUnit>(units: &[U]) -> Vec<u8> {
    let n = size_of::<U>();
    units
        .iter()
        .flat_map(|u| u.value().to_le_bytes().into_iter().take(n))
        .collect()
}

/// Encodes a seed for `U`: the width byte, then the `regex` target's input
/// with the units' bytes. `None` past [`MAX_LEN`].
pub fn encode<U: CodeUnit>(
    options: u32,
    extra_options: u32,
    pattern: &[U],
    subject: &[U],
) -> Option<Vec<u8>> {
    let inner = crate::encode(options, extra_options, &bytes(pattern), &bytes(subject))?;
    if inner.len() >= MAX_LEN {
        return None;
    }
    let mut out = Vec::with_capacity(inner.len() + 1);
    out.push(width_byte::<U>());
    out.extend_from_slice(&inner);
    Some(out)
}

/// Encodes a seed for `U` with the header fields `m` sets
/// (`crate::seed::Matching`), and where `m` has a replacement of at most
/// 255 units (its bytes read as the pattern's are), the trailer in units:
/// the replacement, then its length.
fn encode_matching<U: CodeUnit>(
    options: u32,
    extra_options: u32,
    pattern: &[U],
    subject: &[U],
    m: &Matching,
    utf: bool,
) -> Option<Vec<u8>> {
    let trailer = m.replacement.as_deref().and_then(|r| {
        let units = pattern_units::<U>(r, utf);
        let n = U::from_value(u32::try_from(units.len()).ok().filter(|&n| n <= 255)?)?;
        Some((units, n))
    });
    let mut s = subject.to_vec();
    if let Some((r, n)) = &trailer {
        s.extend_from_slice(r);
        s.push(*n);
    }
    let mut out = encode(options, extra_options, pattern, &s)?;
    m.apply(&mut out[1..=HEADER_LEN], trailer.is_some());
    Some(out)
}

/// Runs one input of the `regex_wide` target, panicking when a property
/// fails (see the module docs).
pub fn check(data: &[u8]) {
    let Some((&width, rest)) = data.split_first() else {
        return;
    };
    if width & 1 == 0 {
        check_units::<u16>(rest);
    } else {
        check_units::<u32>(rest);
    }
}

/// `data` (the input after the width byte) decoded, with its pattern and
/// subject in units of `U`, the subject without the replacement trailer
/// that limits bit 7 puts at its end in units (`crate::without_trailer`).
/// The decoded input's own subject is the bytes, trailer included.
fn decode_units<U: CodeUnit>(data: &[u8]) -> Option<(Input<'_>, Vec<U>, Vec<U>)> {
    let narrow = Input::decode_with_trailer(data)?;
    let pattern = units::<U>(narrow.pattern);
    let mut subject = units::<U>(narrow.subject);
    let len = without_trailer(&subject, data[LIMITS_AT]).len();
    subject.truncate(len);
    Some((narrow, pattern, subject))
}

fn check_units<U: CodeUnit>(data: &[u8]) {
    let Some((narrow, pattern, subject)) = decode_units::<U>(data) else {
        return;
    };
    if cross_width_enabled() {
        check_widths(&narrow, &pattern, &subject);
    }
    let mut matching = narrow.matching;
    if narrow.compile.options & USE_OFFSET_LIMIT != 0 {
        matching.limits.offset_limit = subject.len() / 2;
    }
    let mut input = Input {
        compile: narrow.compile,
        matching,
        // The header's start offset, at most the subject's length: there
        // are no more units than bytes, so this is the same minimum.
        start: narrow.start.min(subject.len()),
        pairs: narrow.pairs,
        pattern: &pattern,
        subject: &subject,
    };
    let first = Regex::<U>::new(input.pattern, &input.compile);
    crate::check_compiles_again(&first, &input);
    let re = match first {
        Ok(re) => re,
        Err(e) => {
            check_compile_error(&e, &input);
            return;
        }
    };
    assert!(
        !runs_linear(&re, &input.matching),
        "a {:?} pattern runs on the linear engine",
        U::WIDTH
    );
    let limits = &mut input.matching.limits;
    limits.match_limit = budget_limit(
        limits.match_limit,
        input.subject.len(),
        input.start,
        re.capture_count(),
    );
    let groups = usize::try_from(re.capture_count()).unwrap_or(usize::MAX);
    let pairs = match input.pairs {
        0 => groups.saturating_add(1),
        n => n,
    };
    let mut ovector = vec![UNTOUCHED; pairs.saturating_mul(2)];
    let mut state = MatchState::new();
    let got = re.match_at(
        input.subject,
        input.start,
        &input.matching,
        &mut state,
        &mut ovector,
    );
    check_heap(&re, &input, &state);
    match got {
        Ok(outcome) => check_outcome(&re, &input, &outcome, &ovector, groups),
        Err(e) => {
            check_match_error(e.code, U::WIDTH);
            return;
        }
    }

    // The same match under the default limits, reusing the state, gives
    // the same result: the small limits did not change it.
    let roomy = default_limits(&input.matching);
    let mut again = vec![UNTOUCHED; ovector.len()];
    let second = re.match_at(input.subject, input.start, &roomy, &mut state, &mut again);
    #[cfg(test)]
    if FORCE_LIMITS_DISAGREEMENT.get()
        && let Some(v) = again.first_mut()
    {
        *v = v.wrapping_add(1);
    }
    assert_eq!(got, second, "result depends on the limits");
    assert_eq!(ovector, again, "ovector depends on the limits");
}

// ---- The cross-width property (#446) ----

/// Whether [`check_widths`] runs: always in the crate's tests, and in the
/// fuzz binary only with `CG_PCRE2_CROSS_WIDTH=1` (read once).
fn cross_width_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    cfg!(test)
        || *ENABLED
            .get_or_init(|| std::env::var_os("CG_PCRE2_CROSS_WIDTH").is_some_and(|v| v == "1"))
}

#[cfg(test)]
thread_local! {
    /// Test-only: perturb the 32-bit result so the cross-width property
    /// fails.
    static FORCE_WIDTH_DISAGREEMENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// An offset as the cross-width property compares it: a scalar position,
/// or one of the ovector's markers.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Offset {
    /// The offset of the scalar with this index (the text's scalar count
    /// at its end).
    At(usize),
    /// Inside a character's encoding: never right on valid UTF without
    /// `\C`, so a finding wherever another width gives a position.
    Inside,
    /// `PCRE2_UNSET`.
    Unset,
    /// Not written.
    Untouched,
}

/// One width's result in scalar terms.
#[derive(Debug, PartialEq, Eq)]
enum Seen {
    /// The compile error code and its offset.
    CompileError(i32, Offset),
    /// The match error code, with the pattern's capture count.
    MatchError(i32, u32),
    /// A match attempt's result: the capture count, the status, the
    /// outcome's capture count, the ovector, the start of a match and the
    /// mark.
    Outcome {
        groups: u32,
        status: MatchStatus,
        captures: u32,
        ovector: Vec<Offset>,
        startchar: Option<Offset>,
        mark: Option<String>,
    },
}

/// The cross-width runs' share of the match budget: each gets an eighth
/// of `crate::budget_limit`'s, so the three runs cost less than the
/// width's own run. A limit error only skips the comparison.
const CROSS_SHARE: u32 = 8;

/// What one width's run gave: compared, or not comparable.
enum Run {
    Seen(Seen),
    /// The pattern did not compile in UTF mode (no `PCRE2_UTF` and no
    /// `(*UTF)`).
    Skip,
    /// A limit error: the widths may differ here, since the 8-bit pattern
    /// can run on the linear engine, which reaches a result where the VM
    /// stops at a limit (ABI-013), and the matchers' memory per width is
    /// not the same.
    Limit,
}

/// The cross-width input: the scalar text and the header's settings,
/// width-free.
struct Scalars<'a> {
    narrow: &'a Input<'a>,
    /// The compile options: the header's, or with
    /// `PCRE2_NO_START_OPTIMIZE` added ([`start_optimization_only`]).
    compile: CompileOptions,
    /// The share of the match budget each run gets: [`CROSS_SHARE`], or 1
    /// for [`start_optimization_only`]'s runs.
    share: u32,
    pattern: Vec<char>,
    subject: Vec<char>,
    /// The start offset, as a scalar index.
    start: usize,
    /// The 8-bit subject's length and start offset (the longest), which
    /// every width's `match_limit` is budgeted over.
    utf8_len: usize,
    utf8_start: usize,
}

/// The text of `units` as scalars: UTF-8, UTF-16 or UTF-32 decoded. `None` when
/// a unit is not part of a Unicode scalar value (a lone surrogate, a value
/// above U+10FFFF).
fn chars<U: CodeUnit>(units: &[U]) -> Option<Vec<char>> {
    if U::WIDTH == Width::W8 {
        let bytes: Vec<u8> = units
            .iter()
            .map(|u| u8::try_from(u.value()).ok())
            .collect::<Option<_>>()?;
        Some(std::str::from_utf8(&bytes).ok()?.chars().collect())
    } else if U::WIDTH == Width::W16 {
        let wide: Vec<u16> = units
            .iter()
            .map(|u| u16::try_from(u.value()).ok())
            .collect::<Option<_>>()?;
        char::decode_utf16(wide).map(Result::ok).collect()
    } else {
        units.iter().map(|u| char::from_u32(u.value())).collect()
    }
}

/// `text` in `V`'s UTF, with the unit offset of each scalar and of the end.
fn encode_at<V: CodeUnit>(text: &[char]) -> (Vec<V>, Vec<usize>) {
    let mut out = Vec::new();
    let mut starts = Vec::with_capacity(text.len() + 1);
    for &c in text {
        starts.push(out.len());
        V::encode_utf(c, &mut out);
    }
    starts.push(out.len());
    (out, starts)
}

/// The unit offset `at` as an [`Offset`] against a text's scalar starts.
fn offset(starts: &[usize], at: usize) -> Offset {
    match at {
        UNSET => Offset::Unset,
        UNTOUCHED => Offset::Untouched,
        _ => starts.binary_search(&at).map_or(Offset::Inside, Offset::At),
    }
}

/// `\C` (one code unit) somewhere in the pattern: its match depends on the
/// width. Escapes are skipped pairwise, so `\\C` is not one, and `\c`
/// takes one more character, even a backslash, so `\c\\C` is one; a `\C`
/// inside `\Q...\E` or a comment counts, which only skips more.
fn has_backslash_c(pattern: &[char]) -> bool {
    let mut it = pattern.iter();
    while let Some(&c) = it.next() {
        if c == '\\' {
            match it.next().copied() {
                Some('C') => return true,
                // `\c` takes the next character, even a backslash.
                Some('c') => {
                    it.next();
                }
                _ => {}
            }
        }
    }
    false
}

/// `(*UTF8)`, `(*UTF16)` or `(*UTF32)` somewhere in the pattern: upstream
/// takes only the library's own width's as a start item, and refuses the
/// others (error 160).
fn has_utf_n(pattern: &[char]) -> bool {
    let text: String = pattern.iter().collect();
    ["(*UTF8)", "(*UTF16)", "(*UTF32)"]
        .iter()
        .any(|item| text.contains(item))
}

/// The cross-width property (#446): when the pattern and the subject are
/// Unicode scalar values, compiles and matches them at u8, u16 and u32 and
/// panics unless the three agree, offsets compared as scalar positions:
/// the compile error code and offset, or the capture count, then the match
/// error code, or the status, capture count, ovector, start of a match and
/// mark. The start offset and the offset limit are taken in scalars, so
/// every width runs the same match.
///
/// Not compared, since the widths legitimately differ there:
///
/// - text that is not all scalar values (a lone surrogate, a value past
///   U+10FFFF, or a partial unit, as UTF-16 or UTF-32): no other width can
///   hold it, and invalid text, with or without `PCRE2_MATCH_INVALID_UTF`,
///   is read per width;
/// - a pattern that does not compile in UTF mode: the non-UTF code-unit
///   range is the width's (`\x{100}` is an error only at 8 bits);
/// - `\C`, which matches one code unit;
/// - `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES`, an error in UTF-16 mode;
/// - a pattern whose study read a later branch of a group repeated `{0}`
///   (`Info::skip_zero_branch`, #272), see [`run_at`];
/// - `(*UTF8)`, `(*UTF16)` and `(*UTF32)`, each a start item at its own
///   width only;
/// - results upstream gives differently per width too ([`tolerated`]);
/// - a match where any width returns a limit error ([`Run::Limit`]).
fn check_widths<U: CodeUnit>(narrow: &Input<'_>, pattern: &[U], subject: &[U]) {
    let (Some(pattern), Some(subject)) = (chars(pattern), chars(subject)) else {
        return;
    };
    // A partial last unit was dropped, so this width does not hold the
    // header's whole text.
    let n = size_of::<U>();
    if !narrow.pattern.len().is_multiple_of(n) || !narrow.subject.len().is_multiple_of(n) {
        return;
    }
    if narrow.compile.extra_options & EXTRA_ALLOW_SURROGATE_ESCAPES != 0
        || has_backslash_c(&pattern)
        || has_utf_n(&pattern)
    {
        return;
    }
    let start = narrow.start.min(subject.len());
    let utf8 = |cs: &[char]| cs.iter().map(|c| c.len_utf8()).sum();
    let x = Scalars {
        narrow,
        compile: narrow.compile.clone(),
        share: CROSS_SHARE,
        utf8_len: utf8(&subject),
        utf8_start: utf8(&subject[..start]),
        start,
        pattern,
        subject,
    };
    let Some(seen) = run_all(&x) else {
        return;
    };
    if !agree(&seen) && tolerated(&x, &seen) {
        return;
    }
    #[cfg(test)]
    let seen = forced(seen);
    assert!(
        agree(&seen),
        "the widths disagree on {:?} against {:?}: u8, u16 and u32 give {seen:?}",
        x.pattern.iter().collect::<String>(),
        x.subject.iter().collect::<String>(),
    );
}

/// A group name or `(*MARK)` name past its limit. Upstream counts both
/// limits in code units (`MAX_NAME_SIZE`, 128 at every width; `MAX_MARK`,
/// 255 at 8 bits and 65535 at 16 and 32), so a name of non-ASCII scalars
/// can be too long at one width only.
fn name_too_long(seen: &Seen) -> bool {
    matches!(
        seen,
        Seen::CompileError(
            codes::ERROR_SUBPATTERN_NAME_TOO_LONG | codes::ERROR_VERB_NAME_TOO_LONG,
            _
        )
    )
}

/// Test-only: the results with the last replaced when
/// `FORCE_WIDTH_DISAGREEMENT` is set.
#[cfg(test)]
fn forced(mut seen: Vec<Seen>) -> Vec<Seen> {
    if FORCE_WIDTH_DISAGREEMENT.get()
        && let Some(last) = seen.last_mut()
    {
        *last = Seen::CompileError(i32::MIN, Offset::Inside);
    }
    seen
}

/// The three widths' results (u8, u16, u32); `None` when one is not
/// compared ([`Run::Skip`], [`Run::Limit`]).
fn run_all(x: &Scalars<'_>) -> Option<Vec<Seen>> {
    [run_at::<u8>(x), run_at::<u16>(x), run_at::<u32>(x)]
        .into_iter()
        .map(|run| match run {
            Run::Seen(s) => Some(s),
            Run::Skip | Run::Limit => None,
        })
        .collect()
}

fn agree(seen: &[Seen]) -> bool {
    seen.windows(2).all(|w| w[0] == w[1])
}

/// Results that differ by width in upstream too (each checked against
/// pcre2test 10.49 at `-8`, `-16` and `-32`), so not a finding:
///
/// - a name too long at some width ([`name_too_long`]);
/// - the same compile error where an 8- or 16-bit offset is inside a
///   character: upstream steps one code unit past some errors
///   (`(?\u{203a})` is error 111 at offset 3 at 8 bits, inside the
///   character, and 3 at 16 and 32 bits, after it);
/// - `(?(VERSION=` followed by one character and the end: upstream
///   checks the length left in code units, so it is error 179 where the
///   character takes more than one unit and 142 where it takes one;
/// - [`start_optimization_only`].
fn tolerated(x: &Scalars<'_>, seen: &[Seen]) -> bool {
    // UTF-8 never takes fewer units than UTF-16, nor UTF-16 than UTF-32,
    // so where the widths differ on a name's length the 8-bit run is one
    // that refuses it.
    // u16 and u32 are still compared with each other, unless u16 refuses
    // the name too (an astral character takes two of its units), through
    // the start-of-match tolerances over those two widths alone.
    if let [s8, s16, s32] = seen
        && name_too_long(s8)
    {
        let wide = &seen[1..];
        return s16 == s32 || name_too_long(s16) || start_optimization_only(x, wide);
    }
    let errors: Option<Vec<(i32, Offset)>> = seen
        .iter()
        .map(|s| match *s {
            Seen::CompileError(code, at) => Some((code, at)),
            _ => None,
        })
        .collect();
    if let Some(errors) = errors {
        let same_code = errors.windows(2).all(|w| w[0].0 == w[1].0);
        let positions: Vec<Offset> = errors
            .iter()
            .map(|e| e.1)
            .filter(|&at| at != Offset::Inside)
            .collect();
        if same_code && positions.len() < errors.len() && positions.windows(2).all(|w| w[0] == w[1])
        {
            return true;
        }
        let version = [
            codes::ERROR_VERSION_CONDITION_SYNTAX,
            codes::ERROR_MISSING_NAME_TERMINATOR,
        ];
        return !same_code && errors.iter().all(|e| version.contains(&e.0));
    }
    start_optimization_only(x, seen)
}

/// A result that ends the search for a match before a later start can
/// match: a nested-recursion error, a partial match under
/// `PCRE2_PARTIAL_HARD` (which returns the first partial it finds), or a
/// no-match of a pattern with a verb that can end it there (`(*COMMIT)`,
/// or `(*SKIP)`, each with or without a name, found as text). `(*PRUNE)`
/// is not one: it only moves the search on one character.
fn stopped_early(x: &Scalars<'_>, seen: &Seen) -> bool {
    let pattern = &x.pattern;
    match seen {
        Seen::MatchError(code, _) => *code == codes::ERROR_RECURSELOOP,
        Seen::Outcome {
            status: MatchStatus::Partial,
            ..
        } => x.narrow.matching.options & PARTIAL_HARD != 0,
        Seen::Outcome {
            status: MatchStatus::NoMatch,
            ..
        } => {
            let text: String = pattern.iter().collect();
            ["(*COMMIT", "(*SKIP"]
                .iter()
                .any(|verb| text.contains(verb))
        }
        _ => false,
    }
}

/// The widths differ only where upstream's start-of-match optimizations
/// can show. They work on code units (a first or required code unit, a
/// start bitmap of first units), so each width skips different starts.
/// Rerun with `PCRE2_NO_START_OPTIMIZE`, which tries every start, the
/// three must agree. Then, by the case:
///
/// - no width matched: what differs is a no-match's mark, a
///   nested-recursion error (`PCRE2_ERROR_RECURSELOOP`) at a start one
///   width tried, or a partial match found at a start one width skipped;
/// - some width matched: an optimization skips only starts that cannot
///   match, so it changes a match only by skipping a stop
///   ([`stopped_early`]: a recursion error, a hard partial match, a
///   `(*COMMIT)` or a `(*SKIP)`) that the other widths reached first. That stop
///   is a zero-width prefix of the start, so the rerun reaches it too and
///   must not match; one that matches means a no-match width skipped a
///   start that matches, which is a finding.
///
/// One input of each kind of difference the first fuzz run found was
/// checked against pcre2test 10.49 at `-8`, `-16` and `-32`, which gives
/// the same result per width (`/(*COMMIT)\xff/utf` on `\x{e1}\x{ff}` is
/// no match at 8 bits, where U+00E1 and U+00FF share the first unit
/// 0xc3, and matches at 16 and 32).
///
/// The reruns get the whole match budget; when one still stops at a
/// limit, nothing tells the widths apart and the difference is let
/// through.
/// `seen` is the u8, u16 and u32 results, or the u16 and u32 ones alone
/// (after the 8-bit run refused a name).
fn start_optimization_only(x: &Scalars<'_>, seen: &[Seen]) -> bool {
    let matched = |s: &Seen| {
        matches!(
            s,
            Seen::Outcome {
                status: MatchStatus::Matched,
                ..
            }
        )
    };
    if x.compile.options & NO_START_OPTIMIZE != 0 {
        return false;
    }
    // Only the kinds of result an optimization changes: never an offset
    // inside a character (no `\C`, valid text), never an error other than
    // a recursion error.
    let only_known = seen.iter().all(|s| match s {
        Seen::MatchError(code, _) => *code == codes::ERROR_RECURSELOOP,
        Seen::Outcome {
            ovector, startchar, ..
        } => !ovector.contains(&Offset::Inside) && *startchar != Some(Offset::Inside),
        Seen::CompileError(..) => false,
    });
    if !only_known {
        return false;
    }
    let any_match = seen.iter().any(matched);
    if any_match {
        let mut matches = seen.iter().filter(|s| matched(s));
        let first = matches.next();
        let consistent = matches.all(|s| Some(s) == first);
        let stopped = seen
            .iter()
            .filter(|s| !matched(s))
            .all(|s| stopped_early(x, s));
        if !consistent || !stopped {
            return false;
        }
    }
    let rerun = match every_start(x, seen.len() == 2) {
        EveryStart::Agree(rerun) => rerun,
        EveryStart::Limit => return true,
        EveryStart::Other => return false,
    };
    // A stop that explains a width's no-match is a zero-width prefix
    // reached at a start the matching widths skipped, which the run over
    // every start reaches first too: it cannot match. If it does, the
    // no-match width skipped a start that matches.
    !(any_match && matched(&rerun))
}

/// The three widths rerun with `PCRE2_NO_START_OPTIMIZE`.
enum EveryStart {
    /// They agree, on this result.
    Agree(Seen),
    /// One stopped at a limit.
    Limit,
    /// They disagree, or one is not compared.
    Other,
}

/// The run over every start at each width, with the whole match budget.
/// With `wide_only`, u16 and u32 alone (the 8-bit result is set aside).
fn every_start(x: &Scalars<'_>, wide_only: bool) -> EveryStart {
    let plain = Scalars {
        compile: CompileOptions {
            options: x.compile.options | NO_START_OPTIMIZE,
            ..x.compile.clone()
        },
        share: 1,
        pattern: x.pattern.clone(),
        subject: x.subject.clone(),
        ..*x
    };
    let mut seen = Vec::with_capacity(3);
    let narrow = (!wide_only).then(|| run_at::<u8>(&plain));
    for run in narrow
        .into_iter()
        .chain([run_at::<u16>(&plain), run_at::<u32>(&plain)])
    {
        match run {
            Run::Seen(s) => seen.push(s),
            Run::Limit => return EveryStart::Limit,
            Run::Skip => return EveryStart::Other,
        }
    }
    match seen.pop() {
        Some(last) if agree(&seen) && seen.first() == Some(&last) => EveryStart::Agree(last),
        _ => EveryStart::Other,
    }
}

/// One width's run of the cross-width input.
fn run_at<V: CodeUnit>(x: &Scalars<'_>) -> Run {
    let (pattern, pattern_starts) = encode_at::<V>(&x.pattern);
    let re = match Regex::<V>::new(&pattern, &x.compile) {
        Ok(re) => re,
        // Only a pattern compiled with `PCRE2_UTF` is known to be read as
        // UTF at every width; a `(*UTF)` the error came before is not.
        Err(e) if x.compile.options & UTF != 0 => {
            return Run::Seen(Seen::CompileError(
                e.code,
                offset(&pattern_starts, e.offset),
            ));
        }
        Err(_) => return Run::Skip,
    };
    if re.info().all_options & UTF == 0 {
        return Run::Skip;
    }
    // #272: upstream steps over only the first branch of a group repeated
    // `{0}` when it looks for the first code unit, and cg-pcre2 does the
    // same, so a later branch's item becomes a first code unit the match
    // never needs. That unit rules out different starts at each width,
    // matching starts included: `/(?:x|(?=\x{3800})){0}\p{Xan}/utf` on
    // `\x{3900}\x{3800}` matches `\x{3900}` at 8 bits, where both start
    // with 0xe3, and `\x{3800}` at 16 and 32 (pcre2test 10.49 too).
    if re.info().skip_zero_branch {
        return Run::Skip;
    }
    let (subject, starts) = encode_at::<V>(&x.subject);
    let groups = re.capture_count();
    let mut matching = x.narrow.matching;
    matching.limits.match_limit = (budget_limit(
        matching.limits.match_limit,
        x.utf8_len,
        x.utf8_start,
        groups,
    ) / x.share)
        .max(1);
    if x.compile.options & USE_OFFSET_LIMIT != 0 {
        matching.limits.offset_limit = starts[x.subject.len() / 2];
    }
    let start = starts[x.start];
    let pairs = match x.narrow.pairs {
        0 => usize::try_from(groups)
            .unwrap_or(usize::MAX)
            .saturating_add(1),
        n => n,
    };
    let mut ovector = vec![UNTOUCHED; pairs.saturating_mul(2)];
    let got = re.match_at(
        &subject,
        start,
        &matching,
        &mut MatchState::new(),
        &mut ovector,
    );
    let o = match got {
        Ok(o) => o,
        Err(e) if LIMIT_ERRORS.contains(&e.code) => return Run::Limit,
        Err(e) => return Run::Seen(Seen::MatchError(e.code, groups)),
    };
    Run::Seen(Seen::Outcome {
        groups,
        status: o.status,
        captures: o.captures,
        ovector: ovector.iter().map(|&v| offset(&starts, v)).collect(),
        startchar: (o.status == MatchStatus::Matched).then(|| offset(&starts, o.startchar)),
        mark: o
            .mark
            .and_then(|i| re.mark(i))
            .map(|m| chars(m).map_or_else(|| format!("{m:?}"), |c| c.into_iter().collect())),
    })
}

// ---- The mutator ----

/// `units` as UTF-8: UTF-16 or UTF-32 decoded. `None` when a unit is not
/// part of a Unicode scalar value (a lone surrogate, a value above
/// U+10FFFF).
fn to_utf8<U: CodeUnit>(units: &[U]) -> Option<Vec<u8>> {
    Some(chars(units)?.into_iter().collect::<String>().into_bytes())
}

/// `bytes` as units of `U`: valid UTF-8 encoded in the width's UTF, and
/// each byte of an invalid sequence one unit of its value.
fn from_utf8<U: CodeUnit>(bytes: &[u8]) -> Vec<U> {
    let mut out = Vec::new();
    for chunk in bytes.utf8_chunks() {
        for c in chunk.valid().chars() {
            U::encode_utf(c, &mut out);
        }
        out.extend(
            chunk
                .invalid()
                .iter()
                .filter_map(|&b| U::from_value(u32::from(b))),
        );
    }
    out
}

/// A `regex` target input's header, pattern bytes and subject bytes.
type Parts<'a> = (&'a [u8], &'a [u8], &'a [u8]);

/// A wide input split into its width byte and the rest's [`Parts`].
fn split(data: &[u8]) -> Option<(u8, Parts<'_>)> {
    let (&width, rest) = data.split_first()?;
    Some((width, split_input(rest)?))
}

/// Header, pattern and subject as one input, the pattern length set; `None`
/// past `max` or when the pattern length does not fit the header.
fn join(
    prefix: &[u8],
    header: &[u8],
    pattern: &[u8],
    subject: &[u8],
    max: usize,
) -> Option<Vec<u8>> {
    let plen = u16::try_from(pattern.len()).ok()?;
    let len = prefix
        .len()
        .checked_add(HEADER_LEN)?
        .checked_add(pattern.len())?
        .checked_add(subject.len())?;
    if len > max.min(MAX_LEN) {
        return None;
    }
    let mut out = Vec::with_capacity(len);
    out.extend_from_slice(prefix);
    out.extend_from_slice(header.get(..PLEN_AT)?);
    out.extend_from_slice(&plen.to_le_bytes());
    out.extend_from_slice(pattern);
    out.extend_from_slice(subject);
    Some(out)
}

/// The wide input as a `regex` target input: its pattern transcoded to
/// UTF-8, the header and subject unchanged. `None` when the pattern is not
/// whole units or does not transcode.
pub fn narrow(data: &[u8]) -> Option<Vec<u8>> {
    let (width, (header, pattern, subject)) = split(data)?;
    let utf8 = if width & 1 == 0 {
        narrow_pattern::<u16>(pattern)?
    } else {
        narrow_pattern::<u32>(pattern)?
    };
    join(&[], header, &utf8, subject, usize::MAX)
}

fn narrow_pattern<U: CodeUnit>(pattern: &[u8]) -> Option<Vec<u8>> {
    if !pattern.len().is_multiple_of(size_of::<U>()) {
        return None;
    }
    to_utf8(&units::<U>(pattern))
}

/// The inverse of [`narrow`]: a `regex` target input with its pattern
/// transcoded to the units `width` selects, at most `max` bytes.
pub fn widen(width: u8, data: &[u8], max: usize) -> Option<Vec<u8>> {
    let (header, pattern, subject) = split_input(data)?;
    let wide = if width & 1 == 0 {
        bytes(&from_utf8::<u16>(pattern))
    } else {
        bytes(&from_utf8::<u32>(pattern))
    };
    join(&[width], header, &wide, subject, max)
}

/// Unit values the wide decoders and narrowing turn on: the 8-bit and
/// 16-bit edges, Unicode newlines, surrogates, noncharacters, the UTF-32
/// range and past it. A value is cut to the width's bits.
const WIDE_UNITS: &[u32] = &[
    0x85,
    0xff,
    0x100,
    0x2028,
    0x263a,
    0xd800,
    0xdbff,
    0xdc00,
    0xdfff,
    0xfffe,
    0xffff,
    0x1_0000,
    0x10_ffff,
    0x11_0000,
    0xd800_0000,
    0x7fff_ffff,
    0xffff_ffff,
];

/// The share of mutations that write one [`WIDE_UNITS`] value (or, at 16
/// bits, a surrogate pair) into the pattern or the subject: the grammar
/// writes only ASCII escapes, and the byte mutator rarely lands a whole
/// aligned unit.
const UNIT_PERCENT: u64 = 15;

/// A splitmix64 step of `x`: the unit mutation's choices, independent of
/// the grammar's.
fn mix(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `n` below `bound` (0 when `bound` is 0).
fn below(r: u64, bound: usize) -> usize {
    u64::try_from(bound)
        .ok()
        .filter(|&b| b > 0)
        .and_then(|b| usize::try_from(r % b).ok())
        .unwrap_or(0)
}

/// The input with one wide unit replacing or inserted before a unit of the
/// pattern or the subject, chosen by `r`; `None` past `max`.
fn mutate_units<U: CodeUnit>(data: &[u8], max: usize, r: u64) -> Option<Vec<u8>> {
    let (width, (header, pattern, subject)) = split(data)?;
    let into_pattern = r & 1 == 0;
    let mut units = units::<U>(if into_pattern { pattern } else { subject });
    let r = mix(r);
    let value = WIDE_UNITS[below(r, WIDE_UNITS.len())];
    let mut new = Vec::new();
    match char::from_u32(value) {
        // At 16 bits a character past U+FFFF goes in as its pair.
        Some(c) if U::WIDTH == Width::W16 && value > 0xffff => U::encode_utf(c, &mut new),
        _ => new.push(U::from_value(value & U::MAX)?),
    }
    let at = below(mix(r), units.len() + 1);
    let end = if r & 2 == 0 {
        at
    } else {
        (at + 1).min(units.len())
    };
    units.splice(at..end, new);
    let part = bytes(&units);
    if into_pattern {
        join(&[width], header, &part, subject, max)
    } else {
        join(&[width], header, pattern, &part, max)
    }
}

/// The mutator: [`UNIT_PERCENT`] of the time one wide unit written in
/// ([`WIDE_UNITS`]), otherwise [`grammar::mutate`] on the [`narrow`]ed
/// input, its result [`widen`]ed. A subject-only mutation is given in the
/// wide input's offsets; an input that does not narrow goes to the byte
/// mutator.
pub fn mutate(data: &[u8], max: usize, seed: u32) -> Plan {
    let r = mix(u64::from(seed) ^ 0x5749_4445); // "WIDE"
    if r % 100 < UNIT_PERCENT {
        let got = match data.first() {
            Some(w) if w & 1 == 0 => mutate_units::<u16>(data, max, r / 100),
            Some(_) => mutate_units::<u32>(data, max, r / 100),
            None => None,
        };
        return got.map_or(Plan::Bytes, Plan::Input);
    }
    let (Some((width, (_, _, subject))), Some(small)) = (split(data), narrow(data)) else {
        return Plan::Bytes;
    };
    match grammar::mutate(&small, max, seed) {
        Plan::Bytes => Plan::Bytes,
        Plan::Subject(_) if !subject.is_empty() && data.len() < max => {
            Plan::Subject(data.len() - subject.len())
        }
        Plan::Subject(_) => Plan::Bytes,
        Plan::Input(out) => widen(width, &out, max).map_or(Plan::Bytes, Plan::Input),
    }
}

/// Crossover: [`grammar::crossover`] on the [`narrow`]ed inputs, widened
/// to the first input's width. `None` when either does not narrow or the
/// result does not fit.
pub fn crossover(a: &[u8], b: &[u8], max: usize, seed: u32) -> Option<Vec<u8>> {
    let width = *a.first()?;
    let got = grammar::crossover(&narrow(a)?, &narrow(b)?, max, seed)?;
    widen(width, &got, max)
}

// ---- Seeds ----

/// The pattern's units: UTF-8 transcoded in UTF mode, one unit per byte
/// otherwise (pcre2test's `to16`/`to32`).
fn pattern_units<U: CodeUnit>(pattern: &[u8], utf: bool) -> Vec<U> {
    if utf {
        from_utf8(pattern)
    } else {
        pattern
            .iter()
            .filter_map(|&b| U::from_value(u32::from(b)))
            .collect()
    }
}

/// A subject line's units at `U`'s width: the line's own bytes as the
/// pattern's, an escaped value encoded in UTF mode and one unit otherwise.
/// `None` when a value does not fit a unit or the subject passes
/// [`MAX_LEN`].
fn subject_units<U: CodeUnit>(pieces: &[Piece], utf: bool, out: &mut Vec<U>) -> Option<()> {
    let mut line = Vec::new();
    for piece in pieces {
        if let Piece::Byte(b) = piece {
            line.push(*b);
            continue;
        }
        out.extend(pattern_units::<U>(&line, utf));
        line.clear();
        match piece {
            &Piece::Char(c, _) => match char::from_u32(c) {
                Some(ch) if utf => U::encode_utf(ch, out),
                _ => out.push(U::from_value(c)?),
            },
            Piece::Repeat(body, count) => {
                let mut once = Vec::new();
                subject_units(body, utf, &mut once)?;
                if !once.is_empty() {
                    for _ in 0..*count {
                        if out.len().saturating_add(once.len()) > MAX_LEN {
                            return None;
                        }
                        out.extend_from_slice(&once);
                    }
                }
            }
            Piece::Byte(_) => {}
        }
        if out.len() > MAX_LEN {
            return None;
        }
    }
    out.extend(pattern_units::<U>(&line, utf));
    (out.len() <= MAX_LEN).then_some(())
}

/// The seed inputs at `U`'s width from one parsed testinput file: every
/// pattern with its option modifiers, once per subject line with the
/// header fields its modifiers set (`crate::seed::Matching`), or once with
/// an empty subject.
pub fn file_seeds<U: CodeUnit>(file: &TestFile) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for block in &file.blocks {
        let Ok(pattern) = &block.pattern else {
            continue;
        };
        let (options, extra) = block
            .modifiers
            .as_deref()
            .map_or((0, 0), crate::seed::options);
        let utf = options & UTF != 0;
        let pattern = pattern_units::<U>(pattern, utf);
        let mut subjects: Vec<(Vec<U>, Matching)> = block
            .subjects
            .iter()
            .filter_map(|s| {
                let line = s.parsed.as_ref().ok()?;
                if utf && !line.utf8_ok {
                    return None;
                }
                let mut units = Vec::new();
                subject_units(&line.pieces, utf, &mut units)?;
                Some((units, Matching::of(block, s)))
            })
            .collect();
        if subjects.is_empty() {
            subjects.push((Vec::new(), Matching::default()));
        }
        out.extend(
            subjects
                .iter()
                .filter_map(|(s, m)| encode_matching(options, extra, &pattern, s, m, utf)),
        );
    }
    out
}

/// `testinputN`, parsed against itself: its outputs are per width
/// (`testoutputN-16`, `-32`), and seeds need none.
pub fn load(n: u32) -> Option<TestFile> {
    let name = format!("testinput{n}");
    let input = std::fs::read(format!("{}/{name}", cg_pcre2_testdata::TESTDATA)).ok()?;
    Some(cg_pcre2_testdata::parse(&name, &input, &input))
}

/// The seed corpus: testinput11 and testinput12 at 16 bits, then at 32.
pub fn seeds() -> Vec<Vec<u8>> {
    let files: Vec<TestFile> = [11, 12].into_iter().filter_map(load).collect();
    let mut out = Vec::new();
    for f in &files {
        out.extend(file_seeds::<u16>(f));
    }
    for f in &files {
        out.extend(file_seeds::<u32>(f));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use cg_pcre2::options::{ENDANCHORED, NO_UTF_CHECK, PARTIAL_SOFT};

    fn ascii<U: CodeUnit>(s: &str) -> Vec<U> {
        s.bytes()
            .filter_map(|b| U::from_value(u32::from(b)))
            .collect()
    }

    fn decoded<U: CodeUnit>(data: &[u8]) -> (Vec<U>, Vec<U>, usize) {
        let (input, pattern, subject) = decode_units::<U>(&data[1..]).unwrap();
        let start = input.start.min(subject.len());
        (pattern, subject, start)
    }

    #[test]
    fn decode_round_trips_a_seed() {
        let data = encode::<u16>(0, 0, &ascii("a(b)c"), &ascii("xabc")).unwrap();
        assert_eq!(data[0], 0);
        assert_eq!(decoded::<u16>(&data), (ascii("a(b)c"), ascii("xabc"), 0));
        check(&data);
        let data = encode::<u32>(0, 0, &ascii("a(b)c"), &ascii("xabc")).unwrap();
        assert_eq!(data[0], 1);
        assert_eq!(decoded::<u32>(&data), (ascii("a(b)c"), ascii("xabc"), 0));
        check(&data);
    }

    // The subject modifiers go into the header after the width byte, and
    // a replacement into a trailer of units (#1575).
    #[test]
    fn seeds_carry_the_subject_modifiers() {
        let m = Matching {
            options: PARTIAL_SOFT,
            pairs: 1,
            start: 2,
            limits: 1,
            dfa: true,
            replacement: Some("é".into()),
        };
        let data = encode_matching::<u16>(UTF, 0, &ascii("b"), &ascii("abc"), &m, true).unwrap();
        let h = &data[1..=HEADER_LEN];
        assert_eq!(h[8..12], PARTIAL_SOFT.to_le_bytes());
        assert_eq!((h[13], h[14], h[15]), (1 << 1, 1 << 6 | 1 << 7 | 1, 2));
        assert!(data.ends_with(&[b'c', 0, 0xe9, 0, 1, 0]), "{data:?}");
        // The target's subject leaves the trailer out, as the driver does.
        assert_eq!(decoded::<u16>(&data), (ascii("b"), ascii("abc"), 2));
        check(&data);
        // An empty subject with a trailer decodes as empty.
        let empty = encode_matching::<u32>(UTF, 0, &ascii("b"), &[], &m, true).unwrap();
        assert!(empty.ends_with(&[0xe9, 0, 0, 0, 1, 0, 0, 0]), "{empty:?}");
        assert_eq!(decoded::<u32>(&empty), (ascii("b"), Vec::new(), 0));
        check(&empty);
        // Negative: no replacement, no trailer and no bit 7.
        let m = Matching {
            replacement: None,
            ..m
        };
        let data = encode_matching::<u32>(0, 0, &ascii("b"), &ascii("abc"), &m, false).unwrap();
        assert_eq!(data[1 + 14], 1 << 6 | 1);
        assert!(data.ends_with(&[b'c', 0, 0, 0]));
        assert_eq!(decoded::<u32>(&data), (ascii("b"), ascii("abc"), 2));
        check(&data);
    }

    #[test]
    fn units_are_little_endian_and_drop_a_partial_tail() {
        assert_eq!(units::<u16>(&[0x61, 0, 0x00, 0xd8, 0x7f]), [0x61, 0xd800]);
        assert_eq!(units::<u32>(&[1, 0, 0, 0x80, 2, 0, 0]), [0x8000_0001]);
        assert_eq!(bytes::<u16>(&[0x1234]), [0x34, 0x12]);
        assert_eq!(bytes::<u32>(&[0x1234_5678]), [0x78, 0x56, 0x34, 0x12]);
        // The start offset counts units, capped at the subject's.
        let mut data = encode::<u16>(0, 0, &ascii("b"), &ascii("abc")).unwrap();
        data[1 + 15] = 5;
        assert_eq!(decoded::<u16>(&data).2, 3);
        check(&data);
    }

    #[test]
    fn short_and_odd_inputs_do_not_panic() {
        check(&[]);
        check(&[0]);
        check(&[1; HEADER_LEN + 1]);
        check(&[0xff; HEADER_LEN + 9]);
        check(&[0xfe; HEADER_LEN + 9]);
        let mut data = vec![0u8; HEADER_LEN + 1];
        data[1 + PLEN_AT] = 0xff; // pattern length past the end
        data.extend_from_slice(&bytes::<u16>(&ascii("(a+)+$")));
        check(&data);
    }

    // UTF-16 and UTF-32: pairs, invalid patterns with the width's codes,
    // and unchecked invalid subjects.
    #[test]
    fn utf_paths_at_each_width() {
        let emoji = '\u{1f600}';
        let mut pattern16 = ascii::<u16>("(");
        <u16 as CodeUnit>::encode_utf(emoji, &mut pattern16);
        pattern16.extend(ascii::<u16>(")+."));
        assert_eq!(pattern16.len(), 6);
        let subject16: [u16; 6] = [0xd83d, 0xde00, 0xd83d, 0xde00, 0x61, 0xdc00];
        let mut data = encode(UTF, 0, &pattern16, &subject16).unwrap();
        check(&data);
        data[1 + 8..1 + 12].copy_from_slice(&NO_UTF_CHECK.to_le_bytes());
        check(&data);

        let pattern32: [u32; 5] = [0x28, 0x1f600, 0x29, 0x2b, 0x2e];
        let subject32: [u32; 4] = [0x1f600, 0x61, 0xd800, 0x11_0000];
        let mut data = encode(UTF, 0, &pattern32, &subject32).unwrap();
        check(&data);
        data[1 + 8..1 + 12].copy_from_slice(&NO_UTF_CHECK.to_le_bytes());
        check(&data);

        // An invalid pattern is the width's UTF error, which the check
        // accepts.
        let compile =
            |p: &[u16]| Regex::<u16>::new(p, &cg_pcre2::CompileOptions::with_options(UTF));
        assert_eq!(
            compile(&[0x61, 0xdc00]).unwrap_err().code,
            codes::ERROR_UTF16_ERR3
        );
        check(&encode::<u16>(UTF, 0, &[0x61, 0xdc00], &[]).unwrap());
        check(&encode::<u16>(UTF, 0, &[0xd800], &[]).unwrap());
        check(&encode::<u32>(UTF, 0, &[0x11_0000], &[]).unwrap());
        check(&encode::<u32>(UTF, 0, &[0xdfff], &[]).unwrap());
        // Non-UTF: values above 0xff are single units.
        check(&encode::<u16>(0, 0, &ascii("\\x{ffff}+"), &[0xffff, 0xffff]).unwrap());
        check(&encode::<u32>(0, 0, &ascii("\\x{ffffffff}"), &[u32::MAX]).unwrap());
    }

    #[test]
    fn small_limits_trip_without_failing_the_check() {
        let mut data =
            encode::<u32>(0, 0, &ascii("(a+)+$"), &ascii("aaaaaaaaaaaaaaaaaaaab")).unwrap();
        data[1 + 14] = 0b01_01_01; // match 1, depth 1, heap 0
        check(&data);
    }

    /// Self-test: a forced difference between the small-limit and the
    /// default-limit results is reported as a finding (a panic).
    #[test]
    fn limits_disagreement_is_a_finding() {
        let data = encode::<u16>(0, 0, &ascii("a(b|c)+d"), &ascii("xabcbd")).unwrap();
        check(&data);
        FORCE_LIMITS_DISAGREEMENT.set(true);
        let got = std::panic::catch_unwind(|| check(&data));
        FORCE_LIMITS_DISAGREEMENT.set(false);
        let msg = got.expect_err("no finding");
        let msg = msg.downcast_ref::<String>().cloned().unwrap_or_default();
        assert!(msg.contains("depends on the limits"), "{msg}");
    }

    /// The cross-width runs of a UTF input given as UTF-8 text, at u16.
    fn widths(options: u32, extra: u32, pattern: &str, subject: &str) -> Vec<u8> {
        encode::<u16>(
            options,
            extra,
            &from_utf8(pattern.as_bytes()),
            &from_utf8(subject.as_bytes()),
        )
        .unwrap()
    }

    /// Whether a forced difference between the widths is a finding for
    /// `data`: whether the cross-width property compares it.
    fn compared(data: &[u8]) -> bool {
        check(data);
        FORCE_WIDTH_DISAGREEMENT.set(true);
        let got = std::panic::catch_unwind(|| check(data));
        FORCE_WIDTH_DISAGREEMENT.set(false);
        match got {
            Ok(()) => false,
            Err(msg) => {
                let msg = msg.downcast_ref::<String>().cloned().unwrap_or_default();
                assert!(msg.contains("the widths disagree"), "{msg}");
                true
            }
        }
    }

    /// Self-test: a forced difference between the widths is reported as a
    /// finding (a panic), from an input of either width.
    #[test]
    fn width_disagreement_is_a_finding() {
        let data = widths(UTF, 0, "a(b|\u{e9}|\u{1f600})+d", "xab\u{1f600}\u{e9}d");
        assert!(compared(&data));
        let wide32 = encode::<u32>(
            UTF,
            0,
            &from_utf8("(?<n>\u{1f600})".as_bytes()),
            &from_utf8("\u{e9}\u{1f600}".as_bytes()),
        )
        .unwrap();
        assert!(compared(&wide32));
    }

    /// The cross-width input of `pattern` and `subject` in UTF mode, start 0.
    fn with_scalars<T>(pattern: &str, subject: &str, f: impl FnOnce(&Scalars<'_>) -> T) -> T {
        let data = widths(UTF, 0, pattern, subject);
        let input = Input::decode(&data[1..]).unwrap();
        let x = Scalars {
            narrow: &input,
            compile: input.compile.clone(),
            share: CROSS_SHARE,
            pattern: pattern.chars().collect(),
            subject: subject.chars().collect(),
            start: 0,
            utf8_len: subject.len(),
            utf8_start: 0,
        };
        f(&x)
    }

    // Each tolerance is its upstream case only: widened, the near miss
    // beside it is a finding.
    #[test]
    fn tolerances_are_their_upstream_cases() {
        let no_match = Seen::Outcome {
            groups: 0,
            status: MatchStatus::NoMatch,
            captures: 0,
            ovector: vec![Offset::Untouched; 2],
            startchar: None,
            mark: None,
        };
        let error = |code, at| Seen::CompileError(code, Offset::At(at));
        with_scalars("a", "a", |x| {
            // A name too long at 8 bits only, not at 16 bits only; u16 and
            // u32 are still compared unless u16 refuses it too.
            let long = codes::ERROR_SUBPATTERN_NAME_TOO_LONG;
            assert!(tolerated(x, &[error(long, 3), error(1, 1), error(1, 1)]));
            assert!(!tolerated(x, &[error(1, 1), error(long, 3), error(1, 1)]));
            assert!(!tolerated(x, &[error(long, 3), error(1, 1), error(2, 1)]));
            assert!(tolerated(x, &[error(long, 3), error(long, 3), error(1, 1)]));
            // `(?(VERSION=`: the codes differ; the same code at another
            // offset is a finding.
            let (version, name) = (
                codes::ERROR_VERSION_CONDITION_SYNTAX,
                codes::ERROR_MISSING_NAME_TERMINATOR,
            );
            assert!(tolerated(
                x,
                &[error(version, 12), error(name, 10), error(name, 10)]
            ));
            assert!(!tolerated(
                x,
                &[error(name, 3), error(name, 4), error(name, 4)]
            ));
        });
        // With no match anywhere and every start agreeing: a recursion
        // error at one width is let through, another error is not, and
        // neither is an offset inside a character.
        with_scalars("a", "b", |x| {
            let no_match = || Seen::Outcome {
                groups: 0,
                status: MatchStatus::NoMatch,
                captures: 0,
                ovector: vec![Offset::Untouched; 2],
                startchar: None,
                mark: None,
            };
            let error = |code| Seen::MatchError(code, 0);
            let recursion = error(codes::ERROR_RECURSELOOP);
            assert!(start_optimization_only(
                x,
                &[no_match(), recursion, no_match()]
            ));
            let other = error(i32::MIN + 1);
            assert!(!start_optimization_only(
                x,
                &[no_match(), other, no_match()]
            ));
            let partial = |at| Seen::Outcome {
                groups: 0,
                status: MatchStatus::Partial,
                captures: 0,
                ovector: vec![at, Offset::At(1)],
                startchar: None,
                mark: None,
            };
            let at0 = || partial(Offset::At(0));
            let inside = partial(Offset::Inside);
            assert!(!start_optimization_only(x, &[at0(), inside, at0()]));
        });
        // A 16-bit no-match where 8 and 32 bits match after a `(*COMMIT)`
        // that no start reaches before the match: every start matches, so
        // the 16-bit run skipped a matching start.
        with_scalars("\u{ff}(*COMMIT)", "\u{e1}\u{ff}", |x| {
            let Run::Seen(matched) = run_at::<u8>(x) else {
                panic!("not compared");
            };
            let Run::Seen(same) = run_at::<u32>(x) else {
                panic!("not compared");
            };
            assert!(!start_optimization_only(x, &[matched, no_match, same]));
        });
        // A hard partial match at a start the 8-bit first-unit scan skips
        // (upstream too): 8 bits matches later, 16 and 32 find the partial
        // first. Soft partial matching prefers a later match, so there it
        // is a finding.
        let partial = Seen::Outcome {
            groups: 0,
            status: MatchStatus::Partial,
            captures: 0,
            ovector: vec![Offset::At(0), Offset::At(1)],
            startchar: None,
            mark: None,
        };
        for (options, stops) in [(PARTIAL_HARD, true), (PARTIAL_SOFT, false)] {
            let mut data = widths(UTF, 0, "a", "a");
            data[1 + 8..1 + 12].copy_from_slice(&options.to_le_bytes());
            let input = Input::decode(&data[1..]).unwrap();
            let x = Scalars {
                narrow: &input,
                compile: input.compile.clone(),
                share: CROSS_SHARE,
                pattern: vec!['a'],
                subject: vec!['a'],
                start: 0,
                utf8_len: 1,
                utf8_start: 0,
            };
            assert_eq!(stopped_early(&x, &partial), stops);
        }
    }

    // The minimum length of `/cA|((e|\1?)|1)\W/` is 1 (ABI-043, #560), so
    // every width matches the one-character subject, and the run compares
    // it (a forced difference is a finding).
    #[test]
    fn optional_self_reference_matches_at_every_width() {
        let pattern = "cA|((e|\\1?)|1)\\W";
        assert!(compared(&widths(UTF, 0, pattern, "\u{2028}")));
        assert!(compared(&widths(UTF, 0, pattern, "\u{2028}!")));
    }

    // A name the 8-bit run refuses, with u16 and u32 then differing on a
    // no-match's mark through the minimum length in units (the presubmit
    // finding, pcre2test 10.49 too): u16 and u32 go through the start
    // tolerances on their own; a 32-bit error there is a finding.
    #[test]
    fn name_refused_then_wide_pair_compared() {
        let mark = format!(
            "(*SKIP:A)\\P{{Hex}}abc.|(*:{})\u{100}{{5}}",
            "a".repeat(256)
        );
        let subject = "\u{10000}{C\u{180e}";
        assert!(!compared(&widths(UTF, 0, &mark, subject)));
        with_scalars(&mark, subject, |x| {
            let Run::Seen(s8) = run_at::<u8>(x) else {
                panic!("not compared");
            };
            assert!(name_too_long(&s8));
            let Run::Seen(s16) = run_at::<u16>(x) else {
                panic!("not compared");
            };
            let Run::Seen(s32) = run_at::<u32>(x) else {
                panic!("not compared");
            };
            assert!(s16 != s32, "the pair agrees: {s16:?}");
            assert!(!tolerated(x, &[s8, s16, Seen::MatchError(0, 0)]));
        });
    }

    // #568: under `PCRE2_ENDANCHORED`, as a match option and as a compile
    // option, `/\D|(?0).\x{e9}*/utf` matches `abcd` at 0..4 at every width,
    // as pcre2test 10.49 does at -8, -16 and -32. Before #551 the 8-bit
    // engine gave `PCRE2_ERROR_RECURSELOOP`, which this target tolerated.
    // The widths are now compared, and agree.
    #[test]
    fn end_anchored_recursion_matches_at_every_width() {
        let pattern = "\\D|(?0).\\x{e9}*";
        let mut data = widths(UTF, 0, pattern, "abcd");
        assert!(compared(&data));
        data[1 + 8..1 + 12].copy_from_slice(&ENDANCHORED.to_le_bytes());
        assert!(compared(&data));
        let compiled = widths(UTF | ENDANCHORED, 0, pattern, "abcd");
        assert!(compared(&compiled));
        for data in [&data, &compiled] {
            let input = Input::decode(&data[1..]).unwrap();
            let anchored = Scalars {
                narrow: &input,
                compile: input.compile.clone(),
                share: CROSS_SHARE,
                pattern: pattern.chars().collect(),
                subject: "abcd".chars().collect(),
                start: 0,
                utf8_len: 4,
                utf8_start: 0,
            };
            let whole = |run: Run| match run {
                Run::Seen(Seen::Outcome {
                    status: MatchStatus::Matched,
                    ovector,
                    ..
                }) => ovector == [Offset::At(0), Offset::At(4)],
                _ => false,
            };
            assert!(whole(run_at::<u8>(&anchored)));
            assert!(whole(run_at::<u16>(&anchored)));
            assert!(whole(run_at::<u32>(&anchored)));
        }
    }

    // The PR's presubmit fuzz findings: a no-match whose mark differs at
    // each width and with every start tried, a hard partial match at a
    // start the 8-bit first-unit scan skips, where 8 bits matches later,
    // and a mark name the 8-bit run refuses while u16 and u32 differ on a
    // no-match's mark, all upstream's per-width results (pcre2test 10.49 at
    // -8, -16 and -32); and upstream's minimum length longer than a match,
    // which cg-pcre2 corrects (ABI-043, #560), so every width agrees.
    #[test]
    fn presubmit_findings_pass() {
        for text in [
            "AAAACAAAAAAAAAAAAAAAAAAWASgAKgBwAGwAYgA6ACgAKgA6AEEAKQAoACoAYQBzAHIAOgBcAFYAKQB8\
             ACgAPwBDACcAYQApAGIAJwApACgAPwBzADoAKAAqAHAAbABiADoAKAAqADoAQQApAFwAKAB8ACgAPwBD\
             ACcAYQApAGIAJwApAC4APwA/AFwAeABmAGYAKQB7AFwAXgB8ACgAKgBDAE8ATQBNAEkAVAA6AFgAKQBc\
             AF0AKQAoACoAcABsAGEAOgAoAD8AQwApAHwAXABcACkAewAwAH0AKQBbAOkAWwA6AGEAbABwAGgAYQA6\
             AF0AMAAtADkAXQAoAD8AJwBuADAAJwBhACoAPwAAXikAXAArAHsAMAB9AFwA/9v/33sAMAB9AC4AIgBb\
             AGEALQB6AF0AIAAAMSggAAAALAAAAH0AAAA/AAAAKAAAAD8AAAAtAAAAaQAAADoAAAAoAAAAPwAAAHMA\
             AAA6AAAALgAAACkAAAApAAAAKQAAAHsAAAAxAAAALAAAADIAAAB9AAAAKwAAACkAAABcAAAAcAAAAHsA\
             //9MAAAAdQAAAH0AWwAoAAAAPwAAAHIAAAA6AAAAXAAAAGgAAAArAAAAXAAAAEgAAABcAAAAeAAAAHsA\
             AAA0AAAAMgAAAGYAAAB9AAAAXAAAAHAAAABaEAAAKQAAAFwAAAB4AAAAewAAAGQAAAA4AAAAMAAAADAA\
             AAB9AAAAWwAAAHMAAABrAAAAXQAAAFwAAAB4AAAAewAAADQAAAAyAAAANwAAAH0AAAB/AQAASwAAACot\
             ACAAWwBiAF0AIAApACAAJgAgAFsAYQAtAGMAXQAgAF0AKQBhAFwAbgBDAEQAQgBBAEIAQwAAXQAgACkA\
             IC8AJgAgAFsAYQAtAGMAXQAgAF0AKQBhAFwAbgBDAEQAQgBBAEIAQwA=",
            "AAAACAAAAAAAKwAAAAAAAABEAVsAQQAtAFoAXgBbADoAcAB1AG4AYwB0ADoAXQBdAHwAKAA/ADoAXABR\
             ACgAKgBcAEUARQQAGCAAfAAoACoAcABsAGEAOgAoACoAcwBjAHIAaQBwAHQAXwByAHUAbgA6AC4AewA0\
             AH0AKAA/ADoAWwBcAHgAMAAwAC0AXAB4AHsANgAwADAAMAB9AFwAeAB7ADMAMAAwADAAfQAtAFwAeAB7\
             AGYAZgBmAGYAfQBdAHsANQAsADcAfQA/AFsAXgBcAEUAXAB3AF0AKQB7ADEAMAAwAH0AKQBhAFsAXABX\
             AFwAcABMAF0AKQBcAP//IwB7ADIAMQAyAGEAfQApACgAPwBuADoAXABCACkAKAA/ADwAPQBhACkAIwAo\
             AD8AOgBcAH0A//8pACoAWwBeAF4AXQA/AAEwXAB4AHsAMQAwADAAfQD//wAABgCXm3Rtcm5hbCBlcnJv\
             cgoAOiYrACsA",
            "AQAACAAAAAAAAAAAAAAAQwAUASgAAAA/AAAAcgAAADoAAAAoAAAAPwAAAF4AAAA6AAAAXAAAAC5iAAB8\
             AAAAXAAAAFcAAAApAAAAKQAAAFwAAABjAAAAQQAAAHwAAAAoAAAAPwAAAHgAAAB4AAAAOgAAACgAAAA/\
             AAAAPAAAAG4AAAAwAAAAPgAAACgAAAA/AAAAOgAAAC4AAAApAAAAXAAAAGUAAAB8AAAAXAAAADEAAAA/\
             AAAAKQAAAHwAAABcAAAAKQAAAHsAAAAyAAAAfQAAAAoAAABcAAAAZwAAAC0AAAAxAAAAKQAAACgAAAA/\
             AAAAcgAAADoAAAAoAAAAPwAAAF4AAAA6AAAAXAAAAC5iAAB8AAAAXAAAAFcAAAApAAAAKQAAACggAAA=",
            "AQAACAAAAAAAAAAAAAAAAAA4BSgAAAAqAAAAUwAAAEsAAABJAAAAUAAAADoAAABBAAAAKQAAAFwAAABQ\
             AAAAewAAAEgAAABlAAAAeAAAAH0AAABhAAAAYgAAAGMAAAAuAAAAfAAAACgAAAAqAAAAOgAAADAAAAAx\
             AAAAMgAAADMAAAA0AAAANQAAADYAAAA3AAAAOAAAADkAAABBAAAAQgAAAEMAAABEAAAARQAAAEYAAAAw\
             AAAAMQAAADIAAAAzAAAANAAAADUAAAA2AAAANwAAADgAAAA5AAAAQQAAAEIAAABDAAAARAAAAEUAAABG\
             AAAAMAAAADEAAAAyAAAAMwAAADQAAAA1AAAANgAAADcAAAA4AAAAOQAAAEEAAABCAAAAQwAAAEQAAABF\
             AAAARgAAADAAAAAxAAAAMgAAADMAAAA0AAAANQAAADYAAAA3AAAAOAAAADkAAABBAAAAQgAAAEMAAABE\
             AAAARQAAAEYAAAAwAAAAMQAAADIAAAAzAAAANAAAADUAAAA2AAAANwAAADgAAAA5AAAAQQAAAEIAAABD\
             AAAARAAAAEUAAABGAAAAMAAAADEAAAAyAAAAMwAAADQAAAA1AAAANgAAADcAAAA4AAAAOQAAAEEAAABC\
             AAAAQwAAAEQAAABFAAAARgAAADAAAAAxAAAAMgAAADMAAAA0AAAANQAAADYAAAA3AAAAOAAAADkAAABB\
             AAAAQgAAAEMAAABEAAAARQAAAEYAAAAwAAAAMQAAADIAAAAzAAAANAAAADUAAAA2AAAANwAAADgAAAA5\
             AAAAQQAAAEIAAABDAAAARAAAAEUAAABGAAAAMAAAADEAAAAyAAAAMwAAADQAAAA1AAAANgAAADcAAAA4\
             AAAAOQAAAEEAAABCAAAAQwAAAEQAAABFAAAARgAAADAAAAAxAAAAMgAAADMAAAA0AAAANQAAADYAAAA3\
             AAAAOAAAADkAAABBAAAAQgAAAEMAAABEAAAARQAAAEYAAAAwAAAAMQAAADIAAAAzAAAANAAAADUAAAA2\
             AAAANwAAADgAAAA5AAAAQQAAAEIAAABDAAAARAAAAEUAAABGAAAAMAAAADEAAAAyAAAAMwAAADQAAAA1\
             AAAANgAAADcAAAA4AAAAOQAAAEEAAABCAAAAQwAAAEQAAABFAAAARgAAADAAAAAxAAAAMgAAADMAAAA0\
             AAAANQAAADYAAAA3AAAAOAAAADkAAABBAAAAQgAAAEMAAABEAAAARQAAAEYAAAAwAAAAMQAAADIAAAAz\
             AAAANAAAADUAAAA2AAAANwAAADgAAAA5AAAAQQAAAEIAAABDAAAARAAAAEUAAABGAAAAMAAAADEAAAAy\
             AAAAMwAAADQAAAA1AAAANgAAADcAAAA4AAAAOQAAAEEAAABCAAAAQwAAAEQAAABFAAAARgAAADAAAAAx\
             AAAAMgAAADMAAAA0AAAANQAAADYAAAA3AAAAOAAAADkAAABBAAAAQgAAAEMAAABEAAAARQAAAEYAAAAp\
             AAAAAAEAAHsAAAA0AAAAfQAAACgAAAA/AAAAYQAAAFAAAAApAAAAAEoAACgAAAA/AAAAaQAAAG0AAAAt\
             AAAAcwAAAHgAAAApAAAAXAAAAHAAAAB7AAAATAAAAHUAAAB9AAAAewAAADEAAAAsAAAAMgAAAH0AAAAr\
             AAAAKAAAACoAAABQAAAAUgAAAFUAAABOAAAARQAAADoAAABBAAAAKQAAACgAAAAqAAAARgAAAEEAAABJ\
             AAAATAAAADoAAABYAAAAKQAAAFwAAAD//wAAXAAAAP//AAAAAAEAewAAAEMAAAAOGAAA",
        ] {
            check(&crate::tests::base64(text));
        }
    }

    // The three widths' results are mapped to the same scalar positions:
    // the ovector, the start of the match and the mark, and a compile
    // error's offset.
    #[test]
    fn widths_compare_in_scalar_positions() {
        let run = |pattern: &str, subject: &str, start: u8| {
            let mut data = widths(UTF, 0, pattern, subject);
            data[1 + 15] = start;
            let input = Input::decode(&data[1..]).unwrap();
            let x = Scalars {
                narrow: &input,
                compile: input.compile.clone(),
                share: CROSS_SHARE,
                pattern: pattern.chars().collect(),
                subject: subject.chars().collect(),
                start: usize::from(start),
                utf8_len: subject.len(),
                utf8_start: subject
                    .chars()
                    .take(usize::from(start))
                    .map(char::len_utf8)
                    .sum(),
            };
            let seen = |r: Run| match r {
                Run::Seen(s) => s,
                Run::Skip | Run::Limit => panic!("not compared"),
            };
            let got = [
                seen(run_at::<u8>(&x)),
                seen(run_at::<u16>(&x)),
                seen(run_at::<u32>(&x)),
            ];
            assert!(got[0] == got[1] && got[0] == got[2], "{got:?}");
            check(&data);
            got.into_iter().next().unwrap()
        };
        let got = run(
            "\u{1f600}(*MARK:\u{e9}\u{1f600})(\u{e9})\\K.",
            "\u{e9}\u{1f600}\u{1f600}\u{e9}\u{263a}",
            1,
        );
        assert_eq!(
            got,
            Seen::Outcome {
                groups: 1,
                status: MatchStatus::Matched,
                captures: 2,
                ovector: vec![Offset::At(4), Offset::At(5), Offset::At(3), Offset::At(4)],
                startchar: Some(Offset::At(2)),
                mark: Some("\u{e9}\u{1f600}".into()),
            }
        );
        // The error's offset is the pattern's end, scalar 3.
        assert_eq!(
            run("\u{1f600}(\u{e9}", "", 0),
            Seen::CompileError(codes::ERROR_MISSING_CLOSING_PARENTHESIS, Offset::At(3))
        );
        assert_eq!(offset(&[0, 2, 3], 1), Offset::Inside);
        assert_eq!(offset(&[0, 2, 3], UNSET), Offset::Unset);
    }

    // The property skips only what legitimately differs between widths.
    #[test]
    fn cross_width_exclusions_are_narrow() {
        // Not UTF mode, `\C`, surrogate escapes: skipped.
        assert!(!compared(&widths(0, 0, "a\u{e9}", "a\u{e9}")));
        assert!(!compared(&widths(UTF, 0, "a\\C", "a\u{e9}")));
        // `\c\` is a control character, so the `\C` after it is real.
        assert!(!compared(&widths(UTF, 0, "\\c\\\\C", "\u{1c}\u{e9}")));
        assert!(!compared(&widths(
            UTF,
            EXTRA_ALLOW_SURROGATE_ESCAPES,
            "a",
            "a"
        )));
        // `(*UTF)` is UTF mode; `\\C` is a backslash and a C.
        assert!(compared(&widths(0, 0, "(*UTF)a\u{e9}", "a\u{e9}")));
        assert!(compared(&widths(UTF, 0, "a\\\\C", "a\\C")));
        // A lone surrogate, at 16 or 32 bits, or a value past U+10FFFF:
        // skipped. The same text with a pair is compared.
        assert!(!compared(
            &encode::<u16>(UTF, 0, &ascii("a"), &[0x61, 0xd800]).unwrap()
        ));
        assert!(!compared(
            &encode::<u32>(UTF, 0, &ascii("a"), &[0x61, 0x11_0000]).unwrap()
        ));
        assert!(compared(
            &encode::<u16>(UTF, 0, &ascii("a"), &[0x61, 0xd83d, 0xde00]).unwrap()
        ));
        // A limit error at any width: skipped.
        let mut data = widths(UTF, 0, "(a+)+$", "aaaaaaaaaaaaaaaaaaaab");
        data[1 + 14] = 0b01_01_01; // match 1, depth 1, heap 0
        assert!(!compared(&data));
        // A compile error is compared.
        assert!(compared(&widths(UTF, 0, "(\u{e9}", "")));
        // `(*UTF16)` is a start item at 16 bits only: skipped.
        assert!(!compared(&widths(UTF, 0, "(*UTF16)a", "a")));
        // Upstream's error offset inside a UTF-8 character: skipped (an
        // offset after one, "(\u{e9}" above, is compared).
        assert!(!compared(&widths(UTF, 0, "(?\u{203a}a)", "")));
        // `(?(VERSION=` and one character: 179 or 142 by its units.
        assert!(!compared(&widths(UTF, 0, "(?(VERSION=\u{e9}", "")));
        assert!(compared(&widths(UTF, 0, "(?(VERSION=\u{e9})a)", "")));
        // The first code unit is 0xc4 at 8 bits, which U+0101 starts with,
        // so only the 8-bit match passes the mark (upstream too: "No
        // match, mark = A" at 8 bits, "No match" at 16 and 32). Skipped;
        // with the start optimizations off, or a match, it is compared.
        let mark = "(*:A)\u{100}x";
        assert!(!compared(&widths(UTF, 0, mark, "\u{101}x")));
        assert!(compared(&widths(
            UTF | NO_START_OPTIMIZE,
            0,
            mark,
            "\u{101}x"
        )));
        assert!(compared(&widths(UTF, 0, mark, "\u{101}\u{100}x")));
        // A `(*COMMIT)` reached at a start only 8 bits tries: no match at
        // 8 bits, a match at 16 and 32 (upstream too). Skipped; without
        // the verb the match at every width is compared.
        assert!(!compared(&widths(
            UTF,
            0,
            "(*COMMIT)\u{ff}",
            "\u{e1}\u{ff}"
        )));
        assert!(compared(&widths(UTF, 0, "\u{ff}", "\u{e1}\u{ff}")));
        // A first code unit from a `{0}` group's second branch (#272):
        // a match at a different start per width, as upstream. Not
        // compared; with one branch it is compared.
        for skip in [
            "(?:x|(?=\u{3800})){0}\\p{Xan}",
            "(?:x|(?=\u{3800})){0,0}\\p{Xan}",
            "(?:x|(?=\u{3800})){ 0 }\\p{Xan}",
        ] {
            assert!(!compared(&widths(UTF, 0, skip, "\u{3900}\u{3800}")));
        }
        // The same text where no group is (a class, `\Q...\E`) is compared.
        let class = "\u{ff}[(|){0}]?";
        assert!(compared(&widths(UTF, 0, class, "\u{e1}\u{ff}")));
        let one = "(?:(?=\u{3800})){0}\\p{Xan}";
        assert!(compared(&widths(UTF, 0, one, "\u{3900}\u{3800}")));
        // A name too long in UTF-8 units only (the minimized seed of
        // testinput2's name-length test): skipped where the widths differ,
        // compared where every width refuses it.
        let name = format!("(?<\u{e9}{}>.)", "a".repeat(127));
        assert!(!compared(&widths(UTF, 0, &name, "")));
        assert!(!compared(&widths(
            UTF,
            0,
            &format!("(*:\u{e9}{})", "a".repeat(254)),
            ""
        )));
        let name = format!("(?<\u{e9}{}>.)", "a".repeat(128));
        assert!(compared(&widths(UTF, 0, &name, "")));
        assert!(compared(&widths(
            UTF,
            0,
            &format!("(?<{}>.)", "a".repeat(127)),
            ""
        )));
    }

    #[test]
    fn narrow_and_widen_round_trip() {
        for width in [0u8, 1] {
            let pattern = "(?<n>\u{e9}|\u{1f600})+\\x{100}";
            let data = if width == 0 {
                encode::<u16>(UTF, 0, &from_utf8(pattern.as_bytes()), &[0x61, 0xd800])
            } else {
                encode::<u32>(UTF, 0, &from_utf8(pattern.as_bytes()), &[0x61, 0xd800])
            }
            .unwrap();
            let small = narrow(&data).unwrap();
            let input = Input::decode(&small).unwrap();
            assert_eq!(input.pattern, pattern.as_bytes());
            assert_eq!(widen(width, &small, MAX_LEN).unwrap(), data);
        }
        // A lone surrogate or a partial unit does not narrow.
        assert!(narrow(&encode::<u16>(0, 0, &[0xd800], &[]).unwrap()).is_none());
        assert!(narrow(&encode::<u32>(0, 0, &[0x11_0000], &[]).unwrap()).is_none());
        let mut odd = encode::<u16>(0, 0, &ascii("ab"), &[]).unwrap();
        odd[1 + PLEN_AT] = 3;
        assert!(narrow(&odd).is_none());
        assert_eq!(mutate(&odd, MAX_LEN, 1), Plan::Bytes);
    }

    // The mutator keeps the width and mutates the pattern structurally.
    #[test]
    fn mutator_keeps_the_width() {
        let seed16 = encode::<u16>(
            UTF,
            0,
            &from_utf8("(a|\u{1f600})+b".as_bytes()),
            &ascii("xab"),
        )
        .unwrap();
        let seed32 = encode::<u32>(0, 0, &ascii("a(b|c)*d"), &ascii("abd")).unwrap();
        for data in [&seed16, &seed32] {
            let mut inputs = 0;
            let mut subjects = 0;
            for seed in 0..200 {
                match mutate(data, MAX_LEN, seed) {
                    Plan::Input(out) => {
                        inputs += 1;
                        assert_eq!(out[0], data[0]);
                        let (_, (_, pattern, _)) = split(&out).unwrap();
                        assert_eq!(pattern.len() % if data[0] == 0 { 2 } else { 4 }, 0);
                        check(&out);
                    }
                    Plan::Subject(at) => {
                        subjects += 1;
                        let (_, (_, _, subject)) = split(data).unwrap();
                        assert_eq!(at, data.len() - subject.len());
                    }
                    Plan::Bytes => {}
                }
            }
            assert!(inputs > 50, "{inputs} pattern mutations");
            assert!(subjects > 0, "no subject mutations");
            let got = crossover(&seed16, &seed32, MAX_LEN, 7).unwrap();
            assert_eq!(got[0], seed16[0]);
            check(&got);
        }
    }

    // Unit mutations write the width's edge values, surrogate pairs at 16
    // bits, into the pattern and the subject, and keep the layout.
    #[test]
    fn unit_mutations_write_wide_values() {
        let seed16 = encode::<u16>(UTF, 0, &ascii("a(b)c"), &ascii("abc")).unwrap();
        let seed32 = encode::<u32>(UTF, 0, &ascii("a(b)c"), &ascii("abc")).unwrap();
        let mut pairs = 0;
        let mut big = 0;
        for seed in 0..2000 {
            for data in [&seed16, &seed32] {
                let r = mix(u64::from(seed) ^ 0x5749_4445);
                if r % 100 >= UNIT_PERCENT {
                    continue;
                }
                let Plan::Input(out) = mutate(data, MAX_LEN, seed) else {
                    panic!("no unit mutation for seed {seed}");
                };
                assert_eq!(out[0], data[0]);
                let (_, (_, pattern, subject)) = split(&out).unwrap();
                if out[0] == 0 {
                    assert_eq!(pattern.len() % 2, 0);
                    let all: Vec<u16> = units(pattern).into_iter().chain(units(subject)).collect();
                    pairs += usize::from(all.windows(2).any(|w| {
                        (0xd800..0xdc00).contains(&w[0]) && (0xdc00..0xe000).contains(&w[1])
                    }));
                } else {
                    assert_eq!(pattern.len() % 4, 0);
                    let all: Vec<u32> = units(pattern).into_iter().chain(units(subject)).collect();
                    big += usize::from(all.iter().any(|&u| u > 0x10_ffff));
                }
                check(&out);
            }
        }
        assert!(pairs > 0 && big > 0, "{pairs} pairs, {big} past U+10FFFF");
        // Too long to grow: the byte mutator.
        assert!(mutate_units::<u16>(&seed16, seed16.len(), 0).is_none());
    }

    #[test]
    fn seeds_come_from_testinput11_and_12_at_both_widths() {
        let seeds = seeds();
        let at = |w: u8| seeds.iter().filter(|s| s[0] == w).count();
        assert!(at(0) > 400 && at(1) > 400, "{} and {}", at(0), at(1));
        // testinput11's non-UTF `\x{100}` subjects are one unit.
        let file = load(11).unwrap();
        let wide = file_seeds::<u16>(&file);
        assert!(wide.iter().any(|s| {
            let (_, subject, _) = decoded::<u16>(s);
            subject.iter().any(|&u| u > 0xff)
        }));
        for s in &seeds {
            check(s);
        }
    }

    /// The whole wide corpus through the check (`cargo test --release --
    /// --ignored`).
    #[test]
    #[ignore = "seeds_come_from_testinput11_and_12_at_both_widths checks every seed"]
    fn every_seed_passes() {
        for s in seeds() {
            check(&s);
        }
    }

    // The committed wide seeds, fuzz/seeds-wide (#1572; fuzz/README.md,
    // "CVE inputs"), decode at their width and pass the check: the four
    // 32-bit CVE inputs, each with a unit past U+10FFFF or a match past 64
    // units, the code points and lengths their bugs needed.
    #[test]
    fn committed_wide_seeds_pass() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds-wide");
        let mut cves = Vec::new();
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            let data = std::fs::read(&path).unwrap();
            let name = path.display();
            assert!(data.len() <= MAX_LEN, "{name}: longer than {MAX_LEN}");
            let (width, (_, pattern, _)) = split(&data).unwrap();
            assert!(!pattern.is_empty(), "{name}: no pattern");
            let unit = if width & 1 == 0 { 2 } else { 4 };
            assert_eq!(pattern.len() % unit, 0, "{name}: partial pattern unit");
            check(&data);
            let file = path.file_name().unwrap().to_str().unwrap().to_owned();
            if file.starts_with("cve-") {
                assert_eq!(width, 1, "{name}: not 32-bit");
                cves.push(file);
            }
        }
        cves.sort();
        assert_eq!(
            cves,
            [
                "cve-2017-7186-ucd-above-10ffff",
                "cve-2017-7244-xclass-above-10ffff",
                "cve-2017-7245-copy-long-match",
                "cve-2017-7246-copy-longer-match",
            ],
            "cve-* seeds in {}",
            dir.display()
        );
        let at = |file: &str| {
            let data = std::fs::read(dir.join(file)).unwrap();
            let (_, (_, pattern, subject)) = split(&data).unwrap();
            (units::<u32>(pattern), units::<u32>(subject))
        };
        for file in &cves[..2] {
            let (_, subject) = at(file);
            assert!(subject.iter().any(|&u| u > 0x10_ffff), "{file}");
        }
        for file in &cves[2..] {
            let (pattern, subject) = at(file);
            assert_eq!(pattern, ascii::<u32>("\\S+\\d+"), "{file}");
            assert!(subject.len() > 64, "{file}");
        }
    }
}
