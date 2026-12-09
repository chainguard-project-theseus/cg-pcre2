//! cg-pcre2's fuzz harness (design 8, `ci/fuzz.sh`): the input format and the
//! property check behind the `regex` target, and the seed corpus built from
//! upstream's testinput files. [`wide`] has the `regex_wide` target's
//! (`Regex<u16>` and `Regex<u32>`), which reuses these checks and adds a
//! cross-width property (#446).
//!
//! An input is a fixed header (option words, newline and `\R` conventions,
//! limits, start offset, ovector size, pattern length), then the pattern,
//! then the subject, which with limits bit 7 ends in the differential
//! driver's replacement trailer that [`Input::decode`] leaves out. [`check`] compiles and matches it through
//! [`cg_pcre2::Regex`] with small limits and panics, which libFuzzer reports
//! as a crash, when a property fails:
//!
//! - nothing panics (overflow checks and debug assertions are on, so the
//!   engine's "every program verifies" assertion fires too);
//! - a compile error is a known code with an in-range offset, never an
//!   internal error (a program that fails the verifier is one);
//! - a match error is a known code, never an internal error;
//! - the ovector is written as the [`cg_pcre2::MatchOutcome`] contract says;
//! - the matcher holds no more memory than the heap limit allows;
//! - limits only ever turn a result into a limit error: a result reached
//!   under the small limits is the same under the default ones (for a
//!   pattern the linear engine takes, but for the inspected text: the
//!   limits can pick the engine, #575, ABI-013);
//! - memoization does not change a result: the default-limits match gives
//!   the same with it on from the first step;
//! - when the match runs on the linear-time engine, the backtracking VM
//!   (the pattern compiled again with `CG_PCRE2_EXTRA_NO_LINEAR`) gives the
//!   same return code, ovector and mark, except where the VM returns a
//!   limit error (ABI-013).
//!   The same holds with one ovector pair, the search the linear engine's
//!   dense DFA takes (verus/theorems/DN1.md).
//! - compile reads only its inputs (verus/theorems/CD1.md): compiling the
//!   pattern again with the same options gives the same error, or the same
//!   `pattern_info` and the same program, its `Linear` id aside.
//!
//! libFuzzer's `-timeout` catches a match that the limits fail to bound.
#![forbid(unsafe_code)]

use cg_pcre2::linear::runs_linear;
use cg_pcre2::options::{
    CG_PCRE2_EXTRA_NO_LINEAR, PUBLIC_COMPILE_EXTRA_OPTIONS, PUBLIC_COMPILE_OPTIONS,
    PUBLIC_MATCH_OPTIONS, UNSET, USE_OFFSET_LIMIT,
};
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::vm::memo::{self, Mode};
use cg_pcre2::{
    CompileError, CompileOptions, MatchLimits, MatchOptions, MatchOutcome, MatchState, MatchStatus,
    Regex, Width, codes, error_message,
};

pub mod consumers;
pub mod grammar;
pub mod seed;
pub mod wide;

/// Bytes before the pattern: compile options (4, LE), extra options (4),
/// match options (4), newline (1), `\R` and ovector size (1), limits (1),
/// start offset (1), pattern length (2).
pub const HEADER_LEN: usize = 18;

/// Where the pattern length sits in the header (two bytes, LE).
pub const PLEN_AT: usize = HEADER_LEN - 2;

/// The input split into header, pattern and subject; `None` when it is
/// shorter than the header. The pattern takes at most what follows the
/// header.
pub fn split_input(data: &[u8]) -> Option<(&[u8], &[u8], &[u8])> {
    let (header, rest) = data.split_at_checked(HEADER_LEN)?;
    let plen = usize::from(u16::from_le_bytes([header[PLEN_AT], header[PLEN_AT + 1]]));
    let (pattern, subject) = rest.split_at(plen.min(rest.len()));
    Some((header, pattern, subject))
}

/// Where the limits byte sits in the header.
pub const LIMITS_AT: usize = 14;

/// The limits byte's bit 7: a replacement trailer ends the subject, for
/// the differential driver's `pcre2_substitute` stage
/// (`fuzz/diff/README.md`, "Input format").
pub const TRAILER: u8 = 0x80;

/// `subject` without the replacement trailer that `limits` bit 7 puts at
/// its end, read as the differential driver reads it: the last unit is R,
/// cut to the number of units before it, and the R units before it are
/// the replacement. An empty subject has no trailer.
pub fn without_trailer<U: CodeUnit>(subject: &[U], limits: u8) -> &[U] {
    if limits & TRAILER == 0 {
        return subject;
    }
    let Some((last, rest)) = subject.split_last() else {
        return subject;
    };
    let r = usize::try_from(last.value()).map_or(rest.len(), |r| r.min(rest.len()));
    &rest[..rest.len() - r]
}

/// The longest input worth running (`-max_len` in `ci/fuzz.sh`).
pub const MAX_LEN: usize = 4096;

/// `match_limit`, `depth_limit` and `heap_limit` (KiB) choices, indexed by
/// two bits each of the limits byte. Index 0, what seeds use, is small but
/// lets ordinary patterns finish.
const MATCH_LIMITS: [u32; 4] = [10_000, 1, 100, 1_000_000];
const DEPTH_LIMITS: [u32; 4] = [10_000, 1, 100, 1_000_000];
const HEAP_LIMITS_KIB: [u32; 4] = [1_024, 0, 16, 65_536];

/// What one match of an input may cost, in matcher calls weighted by the
/// capture groups (a call saves and restores capture slots, as upstream's
/// frames carry the ovector). `match_limit` counts per start position, as
/// upstream's does, so [`budget_limit`] caps it over the start positions:
/// otherwise a long subject, or a pattern with a thousand groups, lets
/// even the small table entries run for seconds under instrumentation and
/// trip libFuzzer's timeout without any engine bug.
const MATCH_BUDGET: u32 = 1_000_000;

/// Prefilled into the ovector so the check can see what was written.
const UNTOUCHED: usize = usize::MAX - 1;

/// A decoded input: the pattern and subject as code units of `U`
/// (`u8` for the `regex` target, `u16` or `u32` for `regex_wide`).
#[derive(Debug)]
pub struct Input<'a, U: CodeUnit = u8> {
    /// Compile options (undefined bits masked off).
    pub compile: CompileOptions,
    /// Match options and limits (undefined bits masked off).
    pub matching: MatchOptions,
    /// Start offset, at most the subject's length.
    pub start: usize,
    /// Ovector pairs; 0 means one per group plus one.
    pub pairs: usize,
    /// The pattern.
    pub pattern: &'a [U],
    /// The subject.
    pub subject: &'a [U],
}

fn word(data: &[u8], at: usize) -> u32 {
    let mut b = [0u8; 4];
    if let Some(s) = data.get(at..at + 4) {
        b.copy_from_slice(s);
    }
    u32::from_le_bytes(b)
}

fn pick(table: &[u32; 4], bits: u8) -> u32 {
    table[usize::from(bits & 3)]
}

impl<'a> Input<'a> {
    /// Decodes `data`; `None` when it is shorter than the header. The
    /// subject leaves out a replacement trailer ([`without_trailer`]).
    pub fn decode(data: &'a [u8]) -> Option<Input<'a>> {
        Self::decode_with(data, true)
    }

    /// As [`Input::decode`], but the subject keeps its trailer: the
    /// `regex_wide` target reads it in units, and cuts it there.
    pub(crate) fn decode_with_trailer(data: &'a [u8]) -> Option<Input<'a>> {
        Self::decode_with(data, false)
    }

    fn decode_with(data: &'a [u8], cut: bool) -> Option<Input<'a>> {
        let (header, pattern, subject) = split_input(data)?;
        let newline = match header[12] {
            0 => cg_pcre2::defaults::NEWLINE,
            n => u32::from((n - 1) % 6) + 1,
        };
        let bsr = 1 + u32::from(header[13] & 1);
        let pairs = usize::from(header[13] >> 1);
        let limits = header[LIMITS_AT];
        let subject = if cut {
            without_trailer(subject, limits)
        } else {
            subject
        };
        let start = usize::from(header[15]).min(subject.len());
        let compile = CompileOptions {
            options: word(header, 0) & PUBLIC_COMPILE_OPTIONS,
            extra_options: word(header, 4) & PUBLIC_COMPILE_EXTRA_OPTIONS,
            newline,
            bsr,
            ..CompileOptions::default()
        };
        let offset_limit = if compile.options & USE_OFFSET_LIMIT != 0 {
            subject.len() / 2
        } else {
            UNSET
        };
        let matching = MatchOptions {
            options: word(header, 8) & PUBLIC_MATCH_OPTIONS,
            limits: MatchLimits {
                match_limit: pick(&MATCH_LIMITS, limits),
                depth_limit: pick(&DEPTH_LIMITS, limits >> 2),
                heap_limit: pick(&HEAP_LIMITS_KIB, limits >> 4),
                offset_limit,
            },
        };
        Some(Input {
            compile,
            matching,
            start,
            pairs,
            pattern,
            subject,
        })
    }
}

/// Encodes a seed: the given option words, default everything else.
pub fn encode(options: u32, extra_options: u32, pattern: &[u8], subject: &[u8]) -> Option<Vec<u8>> {
    let plen = u16::try_from(pattern.len()).ok()?;
    let len = HEADER_LEN
        .checked_add(pattern.len())?
        .checked_add(subject.len())?;
    if len > MAX_LEN {
        return None;
    }
    let mut out = Vec::with_capacity(len);
    out.extend_from_slice(&options.to_le_bytes());
    out.extend_from_slice(&extra_options.to_le_bytes());
    out.extend_from_slice(&[0; 8]);
    out.extend_from_slice(&plen.to_le_bytes());
    out.extend_from_slice(pattern);
    out.extend_from_slice(subject);
    Some(out)
}

/// `limit` capped so that it, over the start positions from `start` in
/// `subject`, weighted by the `groups`, stays within [`MATCH_BUDGET`];
/// never below 1.
pub(crate) fn budget_limit(limit: u32, subject: usize, start: usize, groups: u32) -> u32 {
    let positions =
        u32::try_from(subject.saturating_sub(start).saturating_add(1)).unwrap_or(u32::MAX);
    let weight = positions.saturating_mul(1 + groups / 64);
    limit.min(MATCH_BUDGET / weight).max(1)
}

fn message(code: i32, width: Width) -> Option<String> {
    error_message(code, width).map(|p| p.concat())
}

fn is_internal(code: i32, width: Width) -> bool {
    code == codes::ERROR_INTERNAL
        || message(code, width).is_some_and(|m| m.starts_with("internal error"))
}

/// The error codes an invalid pattern gets at `width`: `PCRE2_ERROR_UTF8_*`,
/// `UTF16_*` or `UTF32_*`.
fn utf_errors(width: Width) -> std::ops::RangeInclusive<i32> {
    match width {
        Width::W8 => codes::ERROR_UTF8_ERR21..=codes::ERROR_UTF8_ERR1,
        Width::W16 => codes::ERROR_UTF16_ERR3..=codes::ERROR_UTF16_ERR1,
        Width::W32 => codes::ERROR_UTF32_ERR2..=codes::ERROR_UTF32_ERR1,
    }
}

/// A compile error is a known code at the pattern's width, with a text and
/// an offset within the pattern, and never an internal error.
fn check_compile_error<U: CodeUnit>(e: &CompileError, input: &Input<'_, U>) {
    // Compile codes and the UTF codes for an invalid pattern.
    let known = (101..=220).contains(&e.code) || utf_errors(U::WIDTH).contains(&e.code);
    assert!(known, "unknown compile error {e:?}");
    assert!(message(e.code, U::WIDTH).is_some(), "no text for {e:?}");
    assert!(
        !is_internal(e.code, U::WIDTH),
        "internal compile error {e:?}"
    );
    assert!(
        e.offset <= input.pattern.len(),
        "offset past the pattern: {e:?}"
    );
}

/// `matching` with the default limits but its offset limit: what the
/// "small limits do not change the result" property reruns with.
fn default_limits(matching: &MatchOptions) -> MatchOptions {
    MatchOptions {
        limits: MatchLimits {
            offset_limit: matching.limits.offset_limit,
            ..MatchLimits::default()
        },
        ..*matching
    }
}

/// Runs one input, panicking when a property fails (see the crate docs).
pub fn check(data: &[u8]) {
    let Some(mut input) = Input::decode(data) else {
        return;
    };
    let first = Regex::new(input.pattern, &input.compile);
    check_compiles_again(&first, &input);
    let re = match first {
        Ok(re) => re,
        Err(e) => {
            check_compile_error(&e, &input);
            return;
        }
    };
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
    if runs_linear(&re, &input.matching) {
        check_linear(&re, &input, &got, &ovector);
    }
    // Group 0 alone (one pair): the linear engine runs such a search on its
    // dense DFA when the pattern has one (DN1), which the VM holds to the
    // same answer.
    if pairs != 1 && runs_linear(&re, &input.matching) {
        let mut one = vec![UNTOUCHED; 2];
        let got_one = re.match_at(
            input.subject,
            input.start,
            &input.matching,
            &mut MatchState::new(),
            &mut one,
        );
        check_linear(&re, &input, &got_one, &one);
    }
    match got {
        Ok(outcome) => check_outcome(&re, &input, &outcome, &ovector, groups),
        Err(e) => {
            check_match_error(e.code, Width::W8);
            return;
        }
    }

    // The same match under the default limits, reusing the state, gives
    // the same result: the small limits did not change it. A pattern the
    // linear engine takes keeps the capped match limit: the engine's worst
    // case answers to it (#371), and under the default one a large
    // automaton on a long subject could run for seconds.
    let mut roomy = default_limits(&input.matching);
    if runs_linear(&re, &roomy) {
        roomy.limits.match_limit = budget_limit(
            roomy.limits.match_limit,
            input.subject.len(),
            input.start,
            re.capture_count(),
        );
    }
    let mut again = vec![UNTOUCHED; ovector.len()];
    let second = re.match_at(input.subject, input.start, &roomy, &mut state, &mut again);
    // A pattern the linear engine takes can run on either engine: since
    // #371 a call whose worst case passes the limits goes to the VM, so the
    // two runs here can take different ones (#575). The match is the same,
    // but the text it inspected (`leftchar`, `rightchar`) is each engine's
    // own: the linear engine reports the match plus the character a look
    // at either end read, the VM what it read (ABI-013), so those two are
    // compared only for a pattern only the VM takes.
    if runs_linear(&re, &input.matching) || runs_linear(&re, &roomy) {
        assert_eq!(
            without_inspected(got),
            without_inspected(second),
            "result depends on the limits"
        );
    } else {
        assert_eq!(got, second, "result depends on the limits");
    }
    assert_eq!(ovector, again, "ovector depends on the limits");

    // The same again with memoization on from the first step (the test
    // switch, `Mode::Always`), which gives the same result. The limits
    // above never memoize (memoization needs upstream's default ones,
    // `vm::memo::UPSTREAM_LIMIT`), and the rerun under the default limits
    // only after a warm-up that the inputs here rarely reach, so this is
    // where the property checks see memoization.
    memo::set_mode(Mode::Always);
    let mut memoized = vec![UNTOUCHED; ovector.len()];
    let third = re.match_at(
        input.subject,
        input.start,
        &roomy,
        &mut state,
        &mut memoized,
    );
    memo::set_mode(Mode::Auto);
    // A pattern the linear engine takes can run on either engine here too:
    // a call whose cache passes the heap limit goes to the VM (#676), and
    // the cache holds what the earlier calls searched. The result, the
    // captures and the return code are the same; the inspected text is
    // each engine's own (ABI-013, #575).
    if runs_linear(&re, &roomy) {
        assert_eq!(
            without_inspected(second),
            without_inspected(third),
            "result depends on memoization"
        );
    } else {
        assert_eq!(second, third, "result depends on memoization");
    }
    assert_eq!(again, memoized, "ovector depends on memoization");
}

/// `r` without the text a match inspected (`leftchar` and `rightchar`).
fn without_inspected(
    r: Result<MatchOutcome, cg_pcre2::MatchError>,
) -> Result<MatchOutcome, cg_pcre2::MatchError> {
    r.map(|m| MatchOutcome {
        leftchar: 0,
        rightchar: 0,
        ..m
    })
}

/// Compile reads only its inputs (verus/theorems/CD1.md): the same pattern
/// and options compile again to the same error, or to a pattern with the
/// same `pattern_info` (`Info`) and the same program (its `Debug` text,
/// the `Linear` id, a fresh one per compile, aside).
pub(crate) fn check_compiles_again<U: CodeUnit>(
    first: &Result<Regex<U>, CompileError>,
    input: &Input<'_, U>,
) {
    let again = Regex::new(input.pattern, &input.compile);
    match (first, &again) {
        (Ok(a), Ok(b)) => {
            assert_eq!(
                a.info(),
                b.info(),
                "pattern_info depends on more than the inputs"
            );
            assert_eq!(
                program_text(a),
                program_text(b),
                "the program depends on more than the inputs"
            );
        }
        (Err(a), Err(b)) => assert_eq!(a, b, "the compile error depends on more than the inputs"),
        _ => panic!("compiling succeeds or fails on more than the inputs"),
    }
}

/// A compiled pattern's `Debug` text with the `Linear` id masked.
fn program_text<U: CodeUnit>(re: &Regex<U>) -> String {
    let text = format!("{re:?}");
    let key = "Linear { id: ";
    let Some(at) = text.find(key) else {
        return text;
    };
    let from = at + key.len();
    let digits = text[from..].bytes().take_while(u8::is_ascii_digit).count();
    format!("{}_{}", &text[..from], &text[from + digits..])
}

/// The limit error codes.
const LIMIT_ERRORS: [i32; 3] = [
    codes::ERROR_MATCHLIMIT,
    codes::ERROR_DEPTHLIMIT,
    codes::ERROR_HEAPLIMIT,
];

#[cfg(test)]
thread_local! {
    /// Test-only: perturb the VM's ovector so the linear property fails.
    static FORCE_LINEAR_DISAGREEMENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// A match result as the linear property compares it: the error code, or
/// the status, capture count, ovector, `startchar` of a match and the mark.
type Compared<'a> = Result<
    (
        MatchStatus,
        u32,
        &'a [usize],
        Option<usize>,
        Option<&'a [u8]>,
    ),
    i32,
>;

fn compared<'a>(
    re: &'a Regex,
    got: &Result<MatchOutcome, cg_pcre2::MatchError>,
    ovector: &'a [usize],
) -> Compared<'a> {
    match got {
        Ok(o) => Ok((
            o.status,
            o.captures,
            ovector,
            (o.status == MatchStatus::Matched).then_some(o.startchar),
            o.mark.and_then(|i| re.mark(i)),
        )),
        Err(e) => Err(e.code),
    }
}

/// The linear-time engine agrees with the backtracking VM (design 4.4):
/// the pattern compiled with `CG_PCRE2_EXTRA_NO_LINEAR` matches the same
/// subject with the same options and limits, and gives the same return
/// code, ovector, `startchar` and mark. Where the VM returns a limit
/// error the linear engine may return the real result (ABI-013). The
/// linear engine's own heap limit error is allowed only for an effective
/// heap limit of 0, which it answers before the search as upstream does
/// whatever the subject; past any other limit it sends the call to the
/// VM (#676).
fn check_linear(
    re: &Regex,
    input: &Input<'_>,
    got: &Result<MatchOutcome, cg_pcre2::MatchError>,
    ovector: &[usize],
) {
    let options = CompileOptions {
        extra_options: input.compile.extra_options | CG_PCRE2_EXTRA_NO_LINEAR,
        ..input.compile.clone()
    };
    let vm = match Regex::new(input.pattern, &options) {
        Ok(vm) => vm,
        Err(e) => panic!("the linear engine took a pattern the VM does not compile: {e:?}"),
    };
    let mut vm_ovector = vec![UNTOUCHED; ovector.len()];
    let want = vm.match_at(
        input.subject,
        input.start,
        &input.matching,
        &mut MatchState::new(),
        &mut vm_ovector,
    );
    #[cfg(test)]
    if FORCE_LINEAR_DISAGREEMENT.get()
        && let Some(v) = vm_ovector.first_mut()
    {
        *v = v.wrapping_add(1);
    }
    if let Err(e) = &want
        && LIMIT_ERRORS.contains(&e.code)
    {
        return;
    }
    if let Err(e) = got
        && e.code == codes::ERROR_HEAPLIMIT
        && heap_limit_kib(re, input) == 0
    {
        return;
    }
    let lin = compared(re, got, ovector);
    let vm_result = compared(&vm, &want, &vm_ovector);
    assert!(
        lin == vm_result,
        "the linear engine and the VM disagree: linear {lin:?}, VM {vm_result:?}"
    );
}

/// The call's effective heap limit in KiB: the lower of the match's and
/// the pattern's own `(*LIMIT_HEAP=)`.
fn heap_limit_kib<U: CodeUnit>(re: &Regex<U>, input: &Input<'_, U>) -> u32 {
    match re.info().heap_limit {
        Some(p) => p.min(input.matching.limits.heap_limit),
        None => input.matching.limits.heap_limit,
    }
}

/// The matcher's memory stays within the heap limit, allowing for vector
/// growth (capacity at most doubles past what is in use) and a fixed slack
/// for the first allocations.
fn check_heap<U: CodeUnit>(re: &Regex<U>, input: &Input<'_, U>, state: &MatchState) {
    let kib = heap_limit_kib(re, input);
    let limit = usize::try_from(kib)
        .unwrap_or(usize::MAX)
        .saturating_mul(1024);
    let allowed = limit.saturating_mul(2).saturating_add(64 * 1024);
    let held = state.heap_size();
    assert!(
        held <= allowed,
        "matcher holds {held} bytes, heap limit {kib} KiB"
    );
}

fn check_outcome<U: CodeUnit>(
    re: &Regex<U>,
    input: &Input<'_, U>,
    o: &MatchOutcome,
    ovector: &[usize],
    groups: usize,
) {
    let len = input.subject.len();
    let in_bounds = |i: usize| -> bool {
        let pair = (ovector[2 * i], ovector[2 * i + 1]);
        pair == (UNSET, UNSET) || (pair.0 <= len && pair.1 <= len)
    };
    let pairs = ovector.len() / 2;
    match o.status {
        MatchStatus::Matched => {
            let captures = usize::try_from(o.captures).unwrap_or(usize::MAX);
            assert!(
                (1..=groups.saturating_add(1)).contains(&captures),
                "captures {captures} with {groups} groups"
            );
            assert!(ovector[0] <= len && ovector[1] <= len, "pair 0 {ovector:?}");
            for i in 0..pairs {
                if i <= groups {
                    assert!(in_bounds(i), "pair {i} out of bounds: {ovector:?}");
                    if i >= captures {
                        assert_eq!(
                            (ovector[2 * i], ovector[2 * i + 1]),
                            (UNSET, UNSET),
                            "pair {i} past the last set group"
                        );
                    }
                } else {
                    assert_eq!(
                        (ovector[2 * i], ovector[2 * i + 1]),
                        (UNTOUCHED, UNTOUCHED),
                        "pair {i} past the groups was written"
                    );
                }
            }
            assert!(o.startchar <= len, "startchar {} > {len}", o.startchar);
        }
        MatchStatus::Partial => {
            assert!(
                ovector[0] <= len && ovector[1] <= len,
                "partial {ovector:?}"
            );
        }
        MatchStatus::NoMatch => {
            assert!(
                ovector.iter().all(|&v| v == UNTOUCHED),
                "no match wrote the ovector: {ovector:?}"
            );
        }
    }
    if let Some(i) = o.mark {
        assert!(re.mark(i).is_some(), "mark {i} is not in the mark table");
    }
}

fn check_match_error(code: i32, width: Width) {
    assert!(code < 0, "match error {code} is not negative");
    assert!(
        message(code, width).is_some(),
        "no text for match error {code}"
    );
    assert!(!is_internal(code, width), "internal match error {code}");
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use cg_pcre2::linear::pikevm_capped;
    use cg_pcre2::options::{ANCHORED, CASELESS, NO_UTF_CHECK, UCP, UTF};

    #[test]
    fn decode_round_trips_a_seed() {
        let data = encode(0, 0, b"a(b)c", b"xabc").unwrap();
        let input = Input::decode(&data).unwrap();
        assert_eq!(input.pattern, b"a(b)c");
        assert_eq!(input.subject, b"xabc");
        assert_eq!(input.start, 0);
        assert_eq!(input.matching.limits.match_limit, MATCH_LIMITS[0]);
        check(&data);
    }

    // Negative: a long subject or many groups lower match_limit so that the
    // limit over every start position stays within the budget.
    #[test]
    fn match_limit_is_capped_by_the_budget() {
        assert_eq!(budget_limit(10_000, 4, 0, 1), 10_000);
        let long = budget_limit(1_000_000, 4000, 0, 1);
        assert!(long >= 1 && long * 4001 <= MATCH_BUDGET, "{long}");
        assert!(budget_limit(1_000_000, 4000, 3900, 1) > long);
        let many = budget_limit(1_000_000, 4000, 0, 1000);
        assert!(many < long && many * 4001 * 16 <= MATCH_BUDGET, "{many}");
        assert_eq!(budget_limit(1, usize::MAX, 0, u32::MAX), 1);
        let subject = vec![b'a'; MAX_LEN - HEADER_LEN - 8];
        let mut data = encode(0, 0, b"(a|aa)+$", &subject).unwrap();
        data[14] = 3; // the 1,000,000 entry
        check(&data);
    }

    #[test]
    fn short_and_odd_inputs_do_not_panic() {
        check(&[]);
        check(&[0xff; HEADER_LEN]);
        check(&[0xff; HEADER_LEN + 8]);
        let mut data = vec![0u8; HEADER_LEN];
        data[PLEN_AT] = 0xff; // pattern length past the end
        data.extend_from_slice(b"(a+)+$");
        check(&data);
    }

    /// Self-test: a forced disagreement between the linear engine and the
    /// VM is reported as a finding (a panic).
    #[test]
    fn linear_disagreement_is_a_finding() {
        let data = encode(0, 0, b"a(b|c)+d", b"xabcbd").unwrap();
        let input = Input::decode(&data).unwrap();
        let re = Regex::new(input.pattern, &input.compile).unwrap();
        assert!(runs_linear(&re, &input.matching));
        check(&data);
        FORCE_LINEAR_DISAGREEMENT.set(true);
        let got = std::panic::catch_unwind(|| check(&data));
        FORCE_LINEAR_DISAGREEMENT.set(false);
        let msg = got.expect_err("no finding");
        let msg = msg.downcast_ref::<String>().cloned().unwrap_or_default();
        assert!(msg.contains("linear engine and the VM disagree"), "{msg}");
    }

    /// The standard base64 alphabet, as `ci/fuzz.sh` prints findings.
    pub(crate) fn base64(text: &str) -> Vec<u8> {
        let value = |c: u8| match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => panic!("not base64: {c}"),
        };
        let digits: Vec<u8> = text
            .bytes()
            .filter(|c| !c.is_ascii_whitespace() && *c != b'=')
            .map(value)
            .collect();
        let mut out = Vec::new();
        for chunk in digits.chunks(4) {
            let n = chunk
                .iter()
                .enumerate()
                .fold(0u32, |n, (i, &d)| n | u32::from(d) << (18 - 6 * i));
            let bytes = n.to_be_bytes();
            out.extend_from_slice(&bytes[1..chunk.len()]);
        }
        out
    }

    // The linear property's findings, compared in full: the two inputs of
    // its first CI run (#298, PCRE2_NO_UTF_CHECK on an invalid subject)
    // and the arm64 one of PR #295 (#314, a later alternative's longer
    // match).
    #[test]
    fn linear_property_findings_agree() {
        for text in [
            "CAAIAAAAAAAAAABHAAAAAAAAsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCw\
             sLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwsLCwXERccHtTfVxwe019XXxEXDBeACQoP1IpKD9bXHB7TH1h\
             Yl17MiwzfStceGZmKSgqRkFJTClbXGRbOmJsKD8FMClhbms6XV0qU3PFvw==",
            "CAAIAFx4ewAAAABAAAAAAAQAMz8uKgAAAAAIAAAAAC8AXig/UDxBPmFcYnwoPygzKVteXEVdKSkoCwB7THV9MSgu\
             KikzYQAAAAAAAAAPAF5CW1s6Z3JhcGgBdig/YVApquIoKkxJTUlUX0RFUGVUSD1mZ2g=",
            "AAAACABbAAAAAAAAAAAAACwAKD94eDpbWzpncmFwaDpdXSspXF18W1s6Z3JhcGg6XV0rW1xwe2JjPUx9Xl1eXFNb\
             Omxvd2VyOl1dfFgxKVsgM1xiNCBdXigo7VxQe1doaXRlX1NwYWNlfUNh7XxYMSkxYSlcZlx4ZmYk2NjY2NjY2NjY\
             2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY2NjY\
             2NjY2NjY2NgkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJGFjZRoAAAAAAAAAXSoAWwAAAAAAAAAAAAAgACjtQ3woACZb\
             XHB7TG93ZXJjYXNlfVxQe0hhbn0oXV5cdCQkJCQkACQkJCQkJCQkJCQkJCQkJCQkJGFjZTpdXHB7THV9XVtcUFBh\
             MCpdKl0qXUY=",
        ] {
            let data = base64(text);
            assert!(Input::decode(&data).is_some());
            check(&data);
        }
    }

    // The minimal forms of the findings run on the linear engine and are
    // compared: a forced difference is reported.
    #[test]
    fn linear_property_findings_are_compared() {
        let unchecked = |options, pattern: &[u8], subject: &[u8]| {
            let mut data = encode(options, 0, pattern, subject).unwrap();
            data[8..12].copy_from_slice(&NO_UTF_CHECK.to_le_bytes());
            data
        };
        let utf = UTF | CASELESS;
        let stray = [&[0xb0u8; 81][..], b"\\D"].concat();
        let truncated = [&b"x".repeat(94)[..], b"\xaa\xe2"].concat();
        for data in [
            unchecked(utf, b"", &stray),
            unchecked(utf, b"\\S*", &truncated),
            encode(0, 0, br"\S+b|\S+c", b"abac").unwrap(),
            encode(0, 0, br"[ab]+b|[ab]+c", b"abac").unwrap(),
            encode(0, 0, br".+\]|.+X", b"a]X1").unwrap(),
        ] {
            let input = Input::decode(&data).unwrap();
            let re = Regex::new(input.pattern, &input.compile).unwrap();
            assert!(runs_linear(&re, &input.matching), "{:?}", input.pattern);
            check(&data);
            FORCE_LINEAR_DISAGREEMENT.set(true);
            let got = std::panic::catch_unwind(|| check(&data));
            FORCE_LINEAR_DISAGREEMENT.set(false);
            assert!(got.is_err(), "{:?} was not compared", input.pattern);
        }
    }

    /// `data` with the limits byte's heap bits at index 3 (64 MiB), the
    /// match and depth bits kept.
    fn big_heap(mut data: Vec<u8>) -> Vec<u8> {
        data[14] |= 0b11_00_00;
        data
    }

    #[test]
    fn small_limits_trip_without_failing_the_check() {
        let mut data = encode(0, 0, b"(a+)+$", b"aaaaaaaaaaaaaaaaaaaaaaaab").unwrap();
        data[14] = 0b01_01_01; // match 1, depth 1, heap 0
        check(&data);
    }

    // #371: the two findings, a timeout (`(?:.{1,100}){100}`-like counted
    // repeats on a 3 KB subject) and an out-of-memory (668 empty groups,
    // whose PikeVM slot table took 2.4 GB), and the minimized timeout.
    // #676: under `(*LIMIT_HEAP=1)` the linear engine's cache, which the
    // earlier calls on the match data fill, passed the limit on the third
    // call only: `NoMatch` twice, then `PCRE2_ERROR_HEAPLIMIT`. A call
    // whose cache bound passes the heap limit now runs on the VM before
    // the search (#954), so the engine depends on the pattern and the
    // limit, not on the earlier calls. Every bound is above 18 MiB
    // (ABI-013), so under the `inspected` seed's `(*LIMIT_HEAP=9)` a call
    // the meta engine would search runs on the VM: `x[^q]{3,40}q|xa`
    // reports `rightchar` 103, the VM's, on each of 12 calls on one match
    // data, with one pair or two (before #954, the ninth call, the first
    // past TIER's window, ran on the linear engine and reported 102).
    // Each engine reports its own inspected text (ABI-013), so the
    // memoization check still compares without it.
    #[test]
    fn heap_limit_findings() {
        let seeds = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds");
        for name in [
            "engine-676-heaplimit-3bc9d18c",
            "engine-676-heaplimit-980e2e96",
            "engine-676-heaplimit-ed916a23",
            "engine-676-heaplimit-f1851124",
            "engine-676-heaplimit-a5aadeb6",
            "engine-676-heaplimit-43fb2a58",
            "engine-676-inspected-130fce8a",
        ] {
            check(&std::fs::read(seeds.join(name)).unwrap());
        }
    }

    // The public CVE reproducers seeded in fuzz/seeds/cve-* (fuzz/README.md,
    // "CVE inputs") pass the check.
    #[test]
    fn cve_seeds_pass() {
        let seeds = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds");
        let mut n = 0;
        for entry in std::fs::read_dir(&seeds).unwrap() {
            let path = entry.unwrap().path();
            let cve = path
                .file_name()
                .and_then(|f| f.to_str())
                .is_some_and(|f| f.starts_with("cve-"));
            if cve {
                let data = std::fs::read(&path).unwrap();
                assert!(Input::decode(&data).is_some(), "{}", path.display());
                check(&data);
                n += 1;
            }
        }
        assert_eq!(n, 18, "cve-* seeds in {}", seeds.display());
    }

    // A linear `PCRE2_ERROR_HEAPLIMIT` is allowed only for an effective
    // heap limit of 0: past any other the linear engine sends the call to
    // the VM (#676), so an error of its own there is a finding.
    #[test]
    fn a_linear_heap_limit_error_above_0_is_a_finding() {
        let heap_error = Err(cg_pcre2::MatchError {
            code: codes::ERROR_HEAPLIMIT,
            offset: 0,
        });
        for (pattern, finding) in [
            (&b"(*LIMIT_HEAP=0)a(b|c)+d"[..], false),
            (b"(*LIMIT_HEAP=1)a(b|c)+d", true),
            (b"a(b|c)+d", true),
        ] {
            let data = encode(0, 0, pattern, b"xabcbd").unwrap();
            let input = Input::decode(&data).unwrap();
            let re = Regex::new(input.pattern, &input.compile).unwrap();
            let ovector = vec![UNTOUCHED; 4];
            let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                check_linear(&re, &input, &heap_error, &ovector)
            }));
            assert_eq!(
                got.is_err(),
                finding,
                "{}",
                String::from_utf8_lossy(pattern)
            );
        }
    }

    // Each took seconds in a release build; now the linear engine's worst
    // case answers to the limits before the search, and each finishes in
    // milliseconds (the bound leaves room for a debug build). The OOM
    // seed's 662 groups put its PikeVM state past the cap, so the VM runs
    // it (#1688). The NFA's copies of the counted repeats count about
    // 1.7 MiB in the lowering estimate (#2406), past the 1 MiB heap limit
    // the limits byte's index 0 picks, which sends the call to the VM; so
    // each input here runs under the 64 MiB one (`big_heap`).
    #[test]
    fn linear_cost_findings() {
        let seeds = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds");
        let minimized = encode(0, 0, b"(?:.{1,100}){100}x", &[b'a'; 3000]).unwrap();
        let input = Input::decode(&minimized).unwrap();
        let re = Regex::new(input.pattern, &input.compile).unwrap();
        assert!(!runs_linear(&re, &input.matching), "1 MiB heap limit");
        let mut inputs = vec![(big_heap(minimized), false)];
        for (name, capped) in [
            ("engine-371-timeout-b7f7abf2", false),
            ("engine-371-oom-abfa0c36", true),
        ] {
            inputs.push((big_heap(std::fs::read(seeds.join(name)).unwrap()), capped));
        }
        for (data, capped) in &inputs {
            let input = Input::decode(data).unwrap();
            let re = Regex::new(input.pattern, &input.compile).unwrap();
            assert_eq!(pikevm_capped(&re), *capped, "{:?}", input.pattern);
            assert_eq!(runs_linear(&re, &input.matching), !capped, "{:?}", input.pattern);
            let t = std::time::Instant::now();
            check(data);
            let took = t.elapsed();
            assert!(took.as_secs_f64() < 2.0, "took {took:?}");
        }
        // The minimized timeout with the `x` it requires: the linear
        // engine finds the match on a subject its worst case covers, and
        // the VM runs the longer one.
        for n in [150, 3000] {
            let subject = [&vec![b'a'; n][..], b"x"].concat();
            let t = std::time::Instant::now();
            check(&big_heap(
                encode(0, 0, b"(?:.{1,100}){100}x", &subject).unwrap(),
            ));
            assert!(t.elapsed().as_secs_f64() < 2.0);
        }
    }

    // #575: the finding and its minimal form. Under the small match limit the
    // VM runs `\w{100}|` (its UCP `\w` makes the worst case large) and
    // reads the `a` before it takes the empty branch (`rightchar` 1); under
    // the default limits the linear engine reports the empty match
    // (`rightchar` 0). The same match with other inspected text is not a
    // finding (ABI-013); another match would be. Since #2406 `\w{100}`
    // under UCP counts more than the small limits' 1 MiB heap limit in
    // the lowering estimate, so those limits send it to the VM before the
    // search; under the 64 MiB heap limit (`big_heap`) the linear engine
    // runs it, and `check` compares the two.
    #[test]
    fn limits_pick_the_engine_and_its_inspected_text() {
        let data = encode(UTF | UCP, 0, br"\w{100}|", b"a").unwrap();
        let input = Input::decode(&data).unwrap();
        let re = Regex::new(input.pattern, &input.compile).unwrap();
        assert!(!runs_linear(&re, &input.matching));
        let wide = big_heap(data.clone());
        assert!(runs_linear(&re, &Input::decode(&wide).unwrap().matching));
        check(&wide);
        let run = |limits: MatchLimits| {
            let matching = MatchOptions {
                limits,
                ..input.matching
            };
            let mut ovector = [UNTOUCHED; 2];
            let m = re
                .match_at(
                    input.subject,
                    0,
                    &matching,
                    &mut MatchState::new(),
                    &mut ovector,
                )
                .unwrap();
            (m.rightchar, ovector)
        };
        assert_eq!(run(input.matching.limits), (1, [0, 0]));
        assert_eq!(run(MatchLimits::default()), (0, [0, 0]));
        check(&data);
        let seeds = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds");
        check(&std::fs::read(seeds.join("limits-575-rightchar-1fc68ab3")).unwrap());
    }

    // #375: the minimized finding (crash-70e3bc3a), an implicitly anchored
    // `\p{Any}*` on an unchecked subject with a stray continuation unit,
    // and its variants. They run on the linear engine (lowered as unit
    // dots), so `check` compares it with the VM (`check_linear`), with and
    // without the stray unit and ANCHORED.
    #[test]
    fn implicit_anchor_unchecked_invalid() {
        let input = |pattern: &[u8], subject: &[u8], matching: u32| {
            let mut data = encode(UTF, 0, pattern, subject).unwrap();
            data[8..12].copy_from_slice(&matching.to_le_bytes());
            data
        };
        for p in [
            &br"\p{Any}*\x{100}"[..],
            br"[\x00-\x{10ffff}]*\x{100}",
            br"\p{Any}*?\x{100}",
            br"\p{Any}{0,3}\x{100}",
        ] {
            for s in [&b"#\x80\xc4\x80"[..], b"\x80\xc4\x80", b"#\xc4\x80"] {
                check(&input(p, s, NO_UTF_CHECK));
                check(&input(p, s, NO_UTF_CHECK | ANCHORED));
            }
        }
    }

    // The memoization check runs: a pattern that memoizes is matched with
    // memoization on (vm_memo's differential is the thorough one).
    #[test]
    fn memoization_is_checked() {
        memo::take_stats();
        check(&encode(0, 0, b"(?:a|a)*+(?=b)c|x", b"aaaab").unwrap());
        assert!(memo::take_stats().activations > 0, "no attempt memoized");
    }
}
