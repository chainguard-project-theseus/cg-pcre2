//! The hardened limits profile (#206, design 7): the `hardened` Cargo
//! feature lowers `cg_pcre2::defaults`' match-time limits, as upstream's
//! `configure --with-match-limit` and `--with-heap-limit` do (the depth
//! limit follows the match limit, as configure's default). Every test runs
//! on both builds and checks the build's own profile; CI runs this file
//! with and without the feature.
//!
//! - The defaults are upstream's without the feature and the hardened
//!   values with it; a fresh match context and `Budget` start from them.
//! - A catastrophic pattern forced onto the VM trips `match_limit` (and a
//!   capture-heavy one `heap_limit`) on the hardened build where upstream's
//!   defaults let it finish.
//! - Negative: `(*LIMIT_MATCH=)` only lowers, a context setter can raise,
//!   and a heap limit of 0 KiB is still `PCRE2_ERROR_HEAPLIMIT`.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::budget::Budget;
use cg_pcre2::defaults;
use cg_pcre2::options::{CG_PCRE2_EXTRA_NO_LINEAR, NO_AUTO_POSSESS, NO_START_OPTIMIZE, UNSET};
use cg_pcre2::{CompileOptions, MatchLimits, MatchOptions, MatchState, MatchStatus, Regex, codes};

const HARDENED: bool = cfg!(feature = "hardened");

/// Upstream 10.49's build defaults.
const UPSTREAM: (u32, u32, u32) = (10_000_000, 10_000_000, 20_000_000);
/// The hardened profile (design 7).
const HARDENED_LIMITS: (u32, u32, u32) = (1_000_000, 1_000_000, 131_072);

/// Compiles for the VM: the linear engine would take a regular pattern and
/// never backtrack (design 4.4, ABI-013).
fn vm(pattern: &[u8], options: u32) -> Regex {
    let co = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::with_options(options)
    };
    Regex::new(pattern, &co).unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"))
}

/// The status, or the error code.
fn run(re: &Regex, subject: &[u8], options: &MatchOptions) -> Result<MatchStatus, i32> {
    let mut st = MatchState::new();
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    re.match_at(subject, 0, options, &mut st, &mut ov)
        .map(|o| o.status)
        .map_err(|e| e.code)
}

/// `(a+)+b` on 20 `a`s and `cb`: about 2^20 match calls before NoMatch, so
/// more than the hardened 1,000,000 and fewer than 5,000,000.
fn catastrophic() -> (Regex, Vec<u8>) {
    let subject = [&[b'a'; 20][..], b"cb"].concat();
    (vm(b"(a+)+b", 0), subject)
}

fn with_match_limit(limit: u32) -> MatchOptions {
    let mut options = MatchOptions::default();
    options.limits.match_limit = limit;
    options
}

#[test]
fn defaults_match_the_profile() {
    let got = (
        defaults::MATCH_LIMIT,
        defaults::DEPTH_LIMIT,
        defaults::HEAP_LIMIT,
    );
    assert_eq!(got, if HARDENED { HARDENED_LIMITS } else { UPSTREAM });
    // The compile-time limits are upstream's in both profiles.
    assert_eq!(defaults::PARENS_NEST_LIMIT, 250);
    assert_eq!(defaults::MAX_VARLOOKBEHIND, 255);
}

#[test]
fn fresh_contexts_start_from_the_defaults() {
    let limits = MatchLimits::default();
    assert_eq!(limits.match_limit, defaults::MATCH_LIMIT);
    assert_eq!(limits.depth_limit, defaults::DEPTH_LIMIT);
    assert_eq!(limits.heap_limit, defaults::HEAP_LIMIT);
    assert_eq!(limits.offset_limit, UNSET);
    assert_eq!(MatchOptions::default().limits, limits);
    // The KiB limit in bytes saturates at usize::MAX: upstream's 20000000
    // KiB does not fit a 32-bit usize.
    let heap_bytes = u64::from(defaults::HEAP_LIMIT) * 1024;
    assert_eq!(
        Budget::default().heap_limit_bytes(),
        usize::try_from(heap_bytes).unwrap_or(usize::MAX)
    );
    let co = CompileOptions::default();
    assert_eq!(co.parens_nest_limit, defaults::PARENS_NEST_LIMIT);
    assert_eq!(co.max_varlookbehind, defaults::MAX_VARLOOKBEHIND);
}

// The hardened build trips match_limit on a catastrophic pattern that
// upstream's default lets run to NoMatch.
#[test]
fn hardened_trips_match_limit_sooner() {
    let (re, subject) = catastrophic();
    let want = if HARDENED {
        Err(codes::ERROR_MATCHLIMIT)
    } else {
        Ok(MatchStatus::NoMatch)
    };
    assert_eq!(run(&re, &subject, &MatchOptions::default()), want);
    assert_eq!(
        run(&re, &subject, &with_match_limit(UPSTREAM.0)),
        Ok(MatchStatus::NoMatch)
    );
}

// The same for heap_limit: each iteration of the group sets 50 captures,
// whose undo trail grows past 128 MiB in 100,000 iterations. Each capture
// group's entry costs a match call (#417), about 5,000,000 in all, past
// the hardened match limit, so the match limit is lifted to upstream's to
// test the heap limit alone. Upstream's 20,000,000 KiB lets it run to
// NoMatch in about 520 MiB, more than this test should allocate, so the
// default build checks the hardened value through the match context.
#[test]
fn hardened_trips_heap_limit_sooner() {
    let mut pattern = b"^(?:".to_vec();
    for _ in 0..50 {
        pattern.extend_from_slice(b"(a)");
    }
    pattern.extend_from_slice(b"|z)*c");
    let re = vm(&pattern, NO_AUTO_POSSESS | NO_START_OPTIMIZE);
    let subject = vec![b'a'; 50 * 100_000];
    let mut options = with_match_limit(UPSTREAM.0);
    if !HARDENED {
        options.limits.heap_limit = HARDENED_LIMITS.2;
    }
    assert_eq!(run(&re, &subject, &options), Err(codes::ERROR_HEAPLIMIT));
    // A tenth of the subject fits.
    assert_eq!(
        run(&re, &subject[..subject.len() / 10], &options),
        Ok(MatchStatus::NoMatch)
    );
}

// Negative: `(*LIMIT_MATCH=)` can only lower the limit, so 5,000,000 does
// not lift the hardened 1,000,000 (on the default build it lowers
// 10,000,000 to 5,000,000, which the pattern does not reach).
#[test]
fn pattern_limit_only_lowers() {
    let (_, subject) = catastrophic();
    let re = vm(b"(*LIMIT_MATCH=5000000)(a+)+b", 0);
    let want = if HARDENED {
        Err(codes::ERROR_MATCHLIMIT)
    } else {
        Ok(MatchStatus::NoMatch)
    };
    assert_eq!(run(&re, &subject, &MatchOptions::default()), want);
    // And lowering it below the pattern's need trips on both builds.
    let re = vm(b"(*LIMIT_MATCH=1000)(a+)+b", 0);
    assert_eq!(
        run(&re, &subject, &with_match_limit(UPSTREAM.0)),
        Err(codes::ERROR_MATCHLIMIT)
    );
}

// A context setter can raise the limit above the build default, as
// `pcre2_set_match_limit` does on upstream.
#[test]
fn context_setter_raises() {
    let (re, subject) = catastrophic();
    assert_eq!(
        run(&re, &subject, &with_match_limit(5_000_000)),
        Ok(MatchStatus::NoMatch)
    );
}

// Negative: a heap limit of 0 KiB is the documented error, never a short
// buffer, on either build.
#[test]
fn zero_heap_limit_is_heaplimit() {
    let re = vm(b"a.*b", 0);
    let mut options = MatchOptions::default();
    options.limits.heap_limit = 0;
    assert_eq!(
        run(&re, b"axxxxxxxxxb", &options),
        Err(codes::ERROR_HEAPLIMIT)
    );
    let (re, subject) = catastrophic();
    assert_eq!(run(&re, &subject, &options), Err(codes::ERROR_HEAPLIMIT));
}
