//! Selective memoization in the backtracking VM (#192, design 4.3
//! "Memoization", `vm/memo.rs`), through the safe API with the per-thread
//! test switch `vm::memo::set_mode`.
//!
//! - Differential: every pattern of upstream's testinput1, 2, 4 and 5,
//!   compiled for the VM (`CG_PCRE2_EXTRA_NO_LINEAR`), gives the same return
//!   code, ovector, `startchar`, mark and inspected bounds with
//!   memoization off and with it on from the first step, at every start
//!   offset of the testdata subjects and of generated subjects.
//! - Step counts: lookaround and atomic patterns that backtrack
//!   catastrophically charge match calls in proportion to the subject's
//!   length with memoization (measured at three lengths), where they grow
//!   exponentially (or quadratically, across start positions) without.
//!   A give-back or lazy count skipped as known to fail is charged, so a
//!   run re-entered at every position trips the limit as libpcre2 does
//!   (#2068).
//! - Negative: the excluded constructs, partial matching and lowered
//!   limits never memoize; `heap_limit=0` still trips; a heap limit too
//!   small for the table gives the result without it; callout sequences
//!   are unchanged; a reused match state never carries a table into
//!   another call.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used, clippy::unwrap_used)]

use cg_pcre2::codes;
use cg_pcre2::options::*;
use cg_pcre2::vm::memo::{self, Mode, Stats};
use cg_pcre2::vm::{CalloutBlock, CalloutHandler};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};
use cg_pcre2_testdata::{CompileExpect, load, vm};

/// Match options with upstream's default limits, under which memoization
/// runs; a hardened build's lower defaults count as lowered limits.
fn upstream() -> MatchOptions {
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = memo::UPSTREAM_LIMIT;
    mo.limits.depth_limit = memo::UPSTREAM_LIMIT;
    mo
}

/// One match: the error code and offset, or the status, the capture count,
/// the ovector, `startchar`, the mark and the inspected bounds
/// (`allusedtext`).
type Res = Result<(MatchStatus, u32, Vec<usize>, usize, Option<usize>, Bounds), (i32, usize)>;

/// `leftchar` and `rightchar` of a match.
type Bounds = Option<(usize, usize)>;

fn run(re: &Regex, subject: &[u8], start: usize, mo: &MatchOptions, pairs: usize) -> Res {
    let mut ov = vec![0xdead_beef; 2 * pairs];
    let mut st = MatchState::new();
    match re.match_at(subject, start, mo, &mut st, &mut ov) {
        Ok(o) if o.status == MatchStatus::NoMatch => {
            Ok((o.status, o.captures, ov, 0, o.mark, None))
        }
        Ok(o) => Ok((
            o.status,
            o.captures,
            ov,
            o.startchar,
            o.mark,
            Some((o.leftchar, o.rightchar)),
        )),
        Err(e) => Err((e.code, e.offset)),
    }
}

/// [`run`] under `mode`, with what memoization did.
fn run_mode(
    mode: Mode,
    re: &Regex,
    subject: &[u8],
    start: usize,
    mo: &MatchOptions,
    pairs: usize,
) -> (Res, Stats) {
    memo::set_mode(mode);
    memo::take_stats();
    let r = run(re, subject, start, mo, pairs);
    let stats = memo::take_stats();
    memo::set_mode(Mode::Auto);
    (r, stats)
}

fn is_limit(r: &Res) -> bool {
    matches!(r, Err((c, _)) if [
        codes::ERROR_MATCHLIMIT,
        codes::ERROR_DEPTHLIMIT,
        codes::ERROR_HEAPLIMIT,
    ]
    .contains(c))
}

fn vm(pattern: &str, options: u32) -> Regex {
    // The full compile: a fast-tier call runs under a match limit too low
    // to memoize (`engine::TIER_MATCH_LIMIT`).
    Regex::new_tiered_up(
        pattern.as_bytes(),
        &CompileOptions {
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::with_options(options)
        },
    )
    .unwrap_or_else(|e| panic!("/{pattern}/: {e:?}"))
}

/// A small deterministic generator (xorshift).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, n: usize) -> usize {
        let n = u64::try_from(n.max(1)).unwrap_or(1);
        usize::try_from(self.next() % n).unwrap_or(0)
    }
}

/// Subjects made of the pattern's own characters (and a few others), so
/// they exercise its alternatives.
fn generated(pattern: &[u8], rng: &mut Rng, count: usize) -> Vec<Vec<u8>> {
    let mut alphabet: Vec<u8> = pattern
        .iter()
        .copied()
        .filter(|c| c.is_ascii_alphanumeric() || b" \n.-_@:;,".contains(c))
        .collect();
    alphabet.extend_from_slice(b"ab \n");
    alphabet.sort_unstable();
    alphabet.dedup();
    (0..count)
        .map(|_| {
            let len = rng.below(14);
            (0..len)
                .map(|_| alphabet[rng.below(alphabet.len())])
                .collect()
        })
        .collect()
}

#[derive(Default, Debug)]
struct Counts {
    patterns: usize,
    memo_patterns: usize,
    matches: usize,
    hits: u64,
}

fn differential(file: u32, counts: &mut Counts, failures: &mut Vec<String>) {
    let tf = load(file).unwrap();
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ u64::from(file));
    for block in &tf.blocks {
        if block.compile != CompileExpect::Compiled {
            continue;
        }
        let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
            continue;
        };
        let Some(co) = vm::compile_options(block, mods) else {
            continue;
        };
        let co = CompileOptions {
            extra_options: co.extra_options | CG_PCRE2_EXTRA_NO_LINEAR,
            ..co
        };
        let Ok(re) = Regex::new(pattern, &co) else {
            continue;
        };
        counts.patterns += 1;
        let utf = re.info().all_options & UTF != 0;
        let pairs = re.capture_count() as usize + 1;
        let mut eligible = false;
        let mut cases: Vec<(Vec<u8>, MatchOptions, Vec<usize>, usize)> = Vec::new();
        for s in &block.subjects {
            let Ok(line) = &s.parsed else { continue };
            let Some((mo, offset)) =
                vm::match_options_from(upstream(), s.defaults.iter().chain(&line.modifiers))
            else {
                continue;
            };
            let Ok(subject) = line.encode(utf) else {
                continue;
            };
            let mut starts = vec![offset];
            if subject.len() <= 64 {
                starts.extend((0..=subject.len()).filter(|&o| o != offset));
            }
            cases.push((subject, mo, starts, s.line));
        }
        let first = cases.first().map_or_else(upstream, |c| c.1);
        if !utf {
            for subject in generated(pattern, &mut rng, 4) {
                let starts = (0..=subject.len()).collect();
                cases.push((subject, first, starts, 0));
            }
        }
        for (subject, mo, starts, line) in &cases {
            for &start in starts {
                if start > subject.len() {
                    continue;
                }
                counts.matches += 1;
                let (want, _) = run_mode(Mode::Off, &re, subject, start, mo, pairs);
                let (got, stats) = run_mode(Mode::Always, &re, subject, start, mo, pairs);
                if stats.attempts > 0 {
                    eligible = true;
                }
                counts.hits += stats.hits;
                if is_limit(&want) {
                    continue;
                }
                if got != want {
                    failures.push(format!(
                        "testinput{file}:{} /{}/ subject line {line} {:?} offset {start} \
                         options {:#x}: memo {got:?}, without {want:?}",
                        block.line,
                        String::from_utf8_lossy(pattern),
                        String::from_utf8_lossy(subject),
                        mo.options,
                    ));
                }
            }
        }
        if eligible {
            counts.memo_patterns += 1;
        }
    }
}

#[test]
fn memoization_matches_the_vm_without_it_on_upstream_tests() {
    let mut failures = Vec::new();
    let mut hits = 0;
    for file in [1, 2, 4, 5] {
        let mut counts = Counts::default();
        differential(file, &mut counts, &mut failures);
        println!("testinput{file}: {counts:?}");
        assert!(counts.memo_patterns > 0, "testinput{file}: {counts:?}");
        hits += counts.hits;
    }
    // The table is used, not only filled.
    assert!(hits > 0);
    for f in failures.iter().take(50) {
        println!("{f}");
    }
    assert!(failures.is_empty(), "{} differences", failures.len());
}

/// The match calls a search charged under `mode`, and its result.
fn calls(mode: Mode, re: &Regex, subject: &[u8]) -> (u64, Res) {
    let (r, stats) = run_mode(mode, re, subject, 0, &upstream(), 1);
    let p = String::from_utf8_lossy(re.pattern());
    assert!(stats.attempts > 0, "/{p}/ is not memoizable");
    (stats.calls, r)
}

// Lookaround and atomic patterns that backtrack catastrophically: with
// memoization the match calls grow linearly with the subject's length
// (equal steps at three lengths, within a margin), and the result is the
// one the VM gives without it; without, they grow exponentially (or
// quadratically across start positions).
#[test]
fn catastrophic_patterns_charge_linear_match_calls() {
    let cases: &[(&str, u8, &[u8])] = &[
        // (A greedy repeat inside a loop, as in `^(?:a+)+(?=b)`, is
        // quadratic: it gives back over the rest of the subject at each
        // iteration, each give-back charged, #2068;
        // `skipped_give_backs_charge_the_match_limit`.)
        ("^(?:a|a)*(?=b)", b'a', b""),
        ("^(?:(?>a|aa)a?)*b", b'a', b"x"),
        ("^(?:a|aa)+(?<!a)c", b'a', b"x"),
        ("(?>a|aa)*b", b'a', b"x"),
        ("(?:(?=a)a|a)*(?=b)c", b'a', b"x"),
    ];
    for &(p, unit, tail) in cases {
        // The subjects lack what the start-of-match optimizations look
        // for; the backtracking is what is measured.
        let p = &format!("(*NO_START_OPT){p}");
        let re = vm(p, 0);
        let subject = |n: usize| [vec![unit; n], tail.to_vec()].concat();
        let mut steps = Vec::new();
        for n in [400, 800, 1200] {
            let (c, r) = calls(Mode::Always, &re, &subject(n));
            assert!(
                matches!(r, Ok((MatchStatus::NoMatch, ..))),
                "/{p}/ at {n}: {r:?}"
            );
            steps.push(c);
        }
        let (d1, d2) = (steps[1] - steps[0], steps[2] - steps[1]);
        assert!(
            d2 <= d1 + d1 / 4 + 64 && d1 <= d2 + d2 / 4 + 64,
            "/{p}/: {steps:?} is not linear"
        );
        assert!(steps[2] < 200 * 1200, "/{p}/: {steps:?}");
        // Without memoization: small lengths already grow faster.
        let without: Vec<u64> = [4, 8, 12]
            .iter()
            .map(|&n| {
                let (c, r) = calls(Mode::Off, &re, &subject(n));
                let (_, m) = calls(Mode::Always, &re, &subject(n));
                assert_eq!(r, m, "/{p}/ at {n}");
                c
            })
            .collect();
        let (e1, e2) = (without[1] - without[0], without[2] - without[1]);
        assert!(e2 > e1 + e1 / 4, "/{p}/ without memoization: {without:?}");
    }
}

// As built (the warm-up, then memoization): the catastrophic patterns
// answer under the default build's limits on long subjects, where libpcre2
// and the VM without memoization stop at the match limit.
#[test]
fn catastrophic_patterns_answer_with_upstream_limits() {
    let d = upstream();
    for (p, subject, want) in [
        (
            "^(?:a|a)*(?=b)",
            [&[b'a'; 5000][..], b"b"].concat(),
            Some(0),
        ),
        ("^(?:a|a)*(?=b)", vec![b'a'; 5000], None),
        ("^(\\w+\\s?)*(?<=x)$", vec![b'a'; 3000], None),
        (
            "^(?:(?>a|aa)a?)*b",
            [&[b'a'; 3000][..], b"x"].concat(),
            None,
        ),
        (
            "(*NO_START_OPT)(?>a|aa)*b",
            [&[b'a'; 3000][..], b"x"].concat(),
            None,
        ),
    ] {
        let re = vm(p, 0);
        let got = run(&re, &subject, 0, &d, 1);
        match want {
            Some(start) => assert!(
                matches!(&got, Ok((MatchStatus::Matched, _, ov, ..)) if ov[0] == start),
                "/{p}/: {got:?}"
            ),
            None => assert!(
                matches!(got, Ok((MatchStatus::NoMatch, ..))),
                "/{p}/: {got:?}"
            ),
        }
    }
    // A possessive loop retried from each start position stays quadratic:
    // its iterations end in the group's cut, so no state inside it is ever
    // known to fail (design 4.3 "Memoization"). Each attempt is linear.
    let re = vm("(*NO_START_OPT)(?>a|aa)*+b", 0);
    let r = run(&re, &[&[b'a'; 3000][..], b"x"].concat(), 0, &d, 1);
    assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))), "{r:?}");
    // An ordinary search never warms up: no table, nothing counted.
    let re = vm("\\b(\\w+|\\d+)(?=@)", 0);
    let text = b"some words and a name@example.com, more words ".repeat(2000);
    memo::take_stats();
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let mut at = 0;
    let mut found = 0;
    while let Ok(o) = re.match_at(&text, at, &d, &mut st, &mut ov) {
        if o.status != MatchStatus::Matched {
            break;
        }
        found += 1;
        at = ov[1].max(ov[0] + 1);
    }
    assert_eq!(found, 2000);
    assert_eq!(memo::take_stats(), Stats::default());
    // Without it, the first one trips the limit.
    let re = vm("^(?:a|a)*(?=b)", 0);
    let (r, _) = run_mode(Mode::Off, &re, &[b'a'; 40], 0, &d, 1);
    assert_eq!(r, Err((codes::ERROR_MATCHLIMIT, 0)));
}

// Negative: a pattern with any of the excluded constructs never memoizes,
// even with the switch on.
#[test]
fn excluded_constructs_never_memoize() {
    let subject = b"aaaabaacaaad";
    for (p, options) in [
        ("(a|b)*\\1(?=c)", 0),
        ("(a|b)*\\k<n>(?<n>c)", 0),
        ("(a|b(?1))*(?=c)", 0),
        ("(?R)?(a|b)*(?=c)", 0),
        ("(a|b)*(?C1)(?=c)", 0),
        ("(a|b)*(?C\"x\")(?=c)", 0),
        ("(a|b)*(?=c)", AUTO_CALLOUT),
        ("(a|b)*(*COMMIT)(?=c)", 0),
        ("(a|b)*(*PRUNE)(?=c)", 0),
        ("(a|b)*(*SKIP)(?=c)", 0),
        ("(a|b)*(*THEN)(?=c)", 0),
        ("(a|b)*(*MARK:m)(?=c)", 0),
        ("(a|b)*(*ACCEPT)(?=c)", 0),
        ("(a)?(?(1)b|c)*(?=d)", 0),
        ("(a|b)*(?(?=c)c|d)", 0),
        ("(a|b)*\\K(?=c)", 0),
        ("(a|b)*(*napla:c)", 0),
        ("((a|b)*)(*scs:(1)a)", 0),
        ("(*sr:(a|b)*)(?=c)", 0),
    ] {
        let re = vm(p, options);
        for start in 0..=subject.len() {
            let (_, stats) = run_mode(Mode::Always, &re, subject, start, &upstream(), 2);
            assert_eq!(stats, Stats::default(), "/{p}/ at {start}");
        }
    }
    // The same shape without them does.
    let re = vm("(a|b)*(?=c)", 0);
    let (_, stats) = run_mode(Mode::Always, &re, b"abab", 0, &upstream(), 2);
    assert!(stats.activations > 0 && stats.records > 0, "{stats:?}");
}

// Negative: partial matching never memoizes, nor a search whose match or
// depth limit was lowered by the caller or the pattern; they keep
// libpcre2's limit behaviour.
#[test]
fn partial_matching_and_lowered_limits_never_memoize() {
    let subject = [&[b'a'; 30][..], b"b"].concat();
    let re = vm("^(?:a|a)*(?=c)", 0);
    for options in [PARTIAL_SOFT, PARTIAL_HARD] {
        let mo = MatchOptions::with_options(options);
        let (r, stats) = run_mode(Mode::Always, &re, b"aaaaaa", 0, &mo, 1);
        assert_eq!(stats, Stats::default(), "{options:#x}: {r:?}");
        let (want, _) = run_mode(Mode::Off, &re, b"aaaaaa", 0, &mo, 1);
        assert_eq!(r, want);
    }
    let mut lowered = upstream();
    lowered.limits.match_limit -= 1;
    let (r, stats) = run_mode(Mode::Always, &re, &subject, 0, &lowered, 1);
    assert_eq!(stats, Stats::default());
    assert_eq!(r, Err((codes::ERROR_MATCHLIMIT, 0)));
    let mut lowered = upstream();
    lowered.limits.depth_limit = 1000;
    let (_, stats) = run_mode(Mode::Always, &re, &subject, 0, &lowered, 1);
    assert_eq!(stats, Stats::default());
    for p in [
        "(*LIMIT_MATCH=9999999)^(?:a|a)*(?=c)",
        "(*LIMIT_DEPTH=1000)^(?:a|a)*(?=c)",
    ] {
        let re = vm(p, 0);
        let (_, stats) = run_mode(Mode::Always, &re, &subject, 0, &upstream(), 1);
        assert_eq!(stats, Stats::default(), "/{p}/");
    }
    // A hardened build's defaults count as lowered limits.
    let d = MatchOptions::default();
    let (_, stats) = run_mode(Mode::Always, &re, &subject, 0, &d, 1);
    assert_eq!(
        stats.activations > 0,
        d.limits.match_limit >= memo::UPSTREAM_LIMIT
    );
    // Upstream's defaults, and a lowered heap limit, keep it.
    let mut heap = upstream();
    heap.limits.heap_limit = 1000;
    let (r, stats) = run_mode(Mode::Always, &re, &subject, 0, &heap, 1);
    assert!(stats.activations > 0, "{stats:?}");
    assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))), "{r:?}");
}

// Negative: heap_limit=0 trips on every VM match, memoizing or not.
#[test]
fn zero_heap_limit_still_trips() {
    let mut mo = upstream();
    mo.limits.heap_limit = 0;
    for p in ["^(?:a|a)*(?=b)", "(?>a|aa)*b", "a(?=b)"] {
        let re = vm(p, 0);
        for mode in [Mode::Auto, Mode::Always, Mode::Off] {
            let (r, _) = run_mode(mode, &re, b"aaab", 0, &mo, 1);
            assert_eq!(r, Err((codes::ERROR_HEAPLIMIT, 0)), "/{p}/ {mode:?}");
        }
    }
}

// Negative: a heap limit too small for the table gives the same result as
// without memoization: the table gives way, it never trips the limit. Each
// alternative's loop fails at every position, filling the table, and the
// next alternative's loop then needs the stack again.
#[test]
fn small_heap_limits_drop_the_table() {
    let alt = vec!["(?:ab|ba)*(?=c)"; 60].join("|");
    let re = vm(&format!("^(?:{alt})"), 0);
    let subject = b"ab".repeat(200);
    let mut dropped = 0;
    let mut kept = 0;
    for kib in 1..=40 {
        let mut mo = upstream();
        mo.limits.heap_limit = kib;
        let (want, _) = run_mode(Mode::Off, &re, &subject, 0, &mo, 1);
        let (got, stats) = run_mode(Mode::Always, &re, &subject, 0, &mo, 1);
        if is_limit(&want) {
            assert!(
                got == want || !is_limit(&got),
                "heap limit {kib} KiB: {got:?}"
            );
            continue;
        }
        assert_eq!(got, want, "heap limit {kib} KiB");
        if stats.dropped > 0 {
            dropped += 1;
        } else if stats.records > 0 {
            kept += 1;
        }
    }
    assert!(dropped > 0 && kept > 0, "{dropped} dropped, {kept} kept");
}

struct Trace(Vec<(u32, usize, usize)>);

impl CalloutHandler for Trace {
    fn callout(&mut self, b: &CalloutBlock<'_>) -> i32 {
        self.0.push((b.number, b.start_match, b.current_position));
        0
    }
}

// Negative: a pattern with callouts runs the same callout sequence with
// the switch on.
#[test]
fn callout_sequences_are_unchanged() {
    let d = upstream();
    for (p, options) in [
        ("(?:a|a)*(?C1)(?=b)", 0),
        ("(?>a|aa)*(?C2)b", 0),
        ("(?:a|a)*(?=b)", AUTO_CALLOUT),
    ] {
        let re = vm(p, options);
        let mut traces = Vec::new();
        for mode in [Mode::Off, Mode::Always] {
            memo::set_mode(mode);
            let mut t = Trace(Vec::new());
            let mut ov = [0usize; 2];
            let r = re.match_with_callout(
                b"aaaaaaacab",
                0,
                &d,
                &mut MatchState::new(),
                &mut ov,
                Some(&mut t),
            );
            memo::set_mode(Mode::Auto);
            traces.push((r.map(|o| o.status).map_err(|e| e.code), t.0));
        }
        assert!(!traces[0].1.is_empty(), "/{p}/");
        assert_eq!(traces[0], traces[1], "/{p}/");
    }
}

// Negative: a match state reused for another call never carries the
// table over, even for the same buffer with other contents.
#[test]
fn a_new_call_starts_a_new_table() {
    let re = vm("(*NO_START_OPT)(?>a|aa)*b", 0);
    let d = upstream();
    let mut st = MatchState::new();
    let mut buf = [&[b'a'; 300][..], b"x"].concat();
    let mut ov = [0usize; 2];
    memo::set_mode(Mode::Always);
    let first = re.match_at(&buf, 0, &d, &mut st, &mut ov).unwrap();
    assert_eq!(first.status, MatchStatus::NoMatch);
    // Same buffer, same length: now it matches at 0.
    *buf.last_mut().unwrap() = b'b';
    let second = re.match_at(&buf, 0, &d, &mut st, &mut ov).unwrap();
    memo::set_mode(Mode::Auto);
    assert_eq!(second.status, MatchStatus::Matched);
    assert_eq!(ov, [0, 301]);
}

// Negative: a match state that a memoizing search used gives a pattern
// that does not memoize the results a new state gives, its heap limit
// included: the table left behind gives way rather than trip it.
#[test]
fn a_used_state_serves_other_patterns_as_a_new_one() {
    let memoizing = vm("(*NO_START_OPT)(?>a|aa)*b", 0);
    let subject = [&[b'a'; 3000][..], b"x"].concat();
    let others = [
        vm("(a+)\\1b", 0),
        vm("(?:a|a)*(?C1)(?=b)", 0),
        vm("(*NO_START_OPT)(a)*+(*SKIP)x", 0),
    ];
    for kib in [1, 2, 4, 8, 20_000] {
        let mut mo = upstream();
        mo.limits.heap_limit = kib;
        for re in &others {
            let mut used = MatchState::new();
            let mut ov = [0usize; 4];
            memo::set_mode(Mode::Always);
            let r = memoizing.match_at(&subject, 0, &upstream(), &mut used, &mut ov[..2]);
            memo::set_mode(Mode::Auto);
            assert!(matches!(r, Ok(o) if o.status == MatchStatus::NoMatch));
            let mut got_ov = [0usize; 4];
            let got = re
                .match_at(&subject, 0, &mo, &mut used, &mut got_ov)
                .map(|o| o.status)
                .map_err(|e| e.code);
            let mut want_ov = [0usize; 4];
            let want = re
                .match_at(&subject, 0, &mo, &mut MatchState::new(), &mut want_ov)
                .map(|o| o.status)
                .map_err(|e| e.code);
            assert_eq!((got, got_ov), (want, want_ov), "heap limit {kib} KiB");
        }
    }
}

// A match after states skipped from earlier attempts reports the inspected
// bounds of the attempt without them (the attempt runs again with an empty
// table): here the earlier attempts inspected text far to the right of the
// match, which the matching attempt skips. The fuzzer's reproducer is
// among them.
#[test]
fn inspected_bounds_after_states_from_earlier_attempts() {
    for (p, subject, options) in [
        (
            "(*LIMIT_HEAP=1000)([^.]*[^.]*)(?>[\\na-f]|.?.*\\o{101}{3,5})(q{0,6}[^:]*(*nla:[\\v\\p{Hebrew}]{ 1 , 2 }))(*FAIL)[t ]+(?>a+[[:>:]])K*?|\\C(?J)[[:>:]]",
            &b"track1.title:TBlah blah blah"[..],
            0,
        ),
        (
            "(*NO_START_OPT)(?:a|ab)*(?=c)|b",
            b"aaaaaaaaaaaaaaaaaaaab",
            0,
        ),
        (
            "(?>a|aa)*(?=x)|(?<=a)a",
            b"aaaaaaaaaaaay",
            NO_START_OPTIMIZE,
        ),
    ] {
        let re = vm(p, options);
        let (want, _) = run_mode(Mode::Off, &re, subject, 0, &upstream(), 2);
        let (got, stats) = run_mode(Mode::Always, &re, subject, 0, &upstream(), 2);
        assert!(
            matches!(want, Ok((MatchStatus::Matched, ..))),
            "/{p}/: {want:?}"
        );
        assert_eq!(got, want, "/{p}/ {stats:?}");
    }
}

// #2067: under `NOTEMPTY` and `NOTEMPTY_ATSTART` each start position's
// attempt has a table of its own, so a call switches memoization on at
// most `CALL_RESTARTS` times, then runs its attempts without it under the
// match limit, as libpcre2 does: `PCRE2_ERROR_MATCHLIMIT`, where without
// the bound the call refilled a table at every start position (quadratic
// time, the limit never reached). A new call counts again.
#[test]
fn notempty_bounds_restarts_per_call() {
    let d = upstream();
    let n = 200;
    let none = vec![b'a'; n];
    let ends_b = [&none[..], b"b"].concat();
    let re = vm("(?>(?:a|a)*[bc])", 0);
    let item = vm("(*NOTEMPTY)(?>(?:a|a)*[bc])", 0);
    for (re, options) in [(&re, NOTEMPTY), (&re, NOTEMPTY_ATSTART), (&item, 0)] {
        let mo = MatchOptions {
            options,
            ..upstream()
        };
        memo::take_stats();
        let mut st = MatchState::new();
        let mut ov = [0usize; 2];
        // A second call on the same state, once (each trips the limit).
        let calls = if options == NOTEMPTY { 2 } else { 1 };
        for call in 0..calls {
            let r = re.match_at(&none, 0, &mo, &mut st, &mut ov);
            let stats = memo::take_stats();
            assert_eq!(
                r.map(|o| o.status).map_err(|e| e.code),
                Err(codes::ERROR_MATCHLIMIT),
                "options {options:#x}, call {call}"
            );
            assert_eq!(
                stats.activations,
                u64::from(memo::CALL_RESTARTS),
                "options {options:#x}, call {call}: {stats:?}"
            );
        }
        // Control: the subject ending in `b` matches at once.
        let r = run(re, &ends_b, 0, &mo, 1);
        assert!(
            matches!(&r, Ok((MatchStatus::Matched, _, ov, ..)) if ov[..] == [0, n + 1]),
            "options {options:#x}: {r:?}"
        );
    }
    // Control: without the option the table is carried across start
    // positions and the call answers, switching on once.
    let (r, stats) = run_mode(Mode::Auto, &re, &none, 0, &d, 1);
    assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))), "{r:?}");
    assert_eq!(stats.activations, 1, "{stats:?}");
    let r = run(&re, &ends_b, 0, &d, 1);
    assert!(
        matches!(&r, Ok((MatchStatus::Matched, _, ov, ..)) if ov[..] == [0, n + 1]),
        "{r:?}"
    );
    // Ordinary `NOTEMPTY` calls keep their answers.
    let ne = MatchOptions {
        options: NOTEMPTY,
        ..upstream()
    };
    for (p, subject, want) in [
        ("a*", &b"baaa"[..], Some([1, 4])),
        ("a*", b"b", None),
        (
            "(a|b)*?c",
            &[&[b'a'; 300][..], b"c"].concat(),
            Some([0, 301]),
        ),
        ("(a|b)*?c", &[b'a'; 300][..], None),
    ] {
        let re = vm(p, 0);
        let r = run(&re, subject, 0, &ne, 1);
        match want {
            Some(w) => assert!(
                matches!(&r, Ok((MatchStatus::Matched, _, ov, ..)) if ov[..2] == w),
                "/{p}/: {r:?}"
            ),
            None => assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))), "/{p}/: {r:?}"),
        }
    }
}

// #2068: a skip is charged once, and a give-back down to a repeat's minimum
// only for a class repeat (#417), so with memoization the calls are the
// VM's without it (at most: the class form's minimum may be skipped by
// the run's one paid call). The limit trips at the count charged.
#[test]
fn skipped_give_backs_charge_what_the_vm_does() {
    let warm = "^(?=(?:a|a|a){12}b|)";
    let nl_x = |n: usize| [vec![b'a'; n], b"\nx".to_vec()].concat();
    for (tail, exact) in [
        ("a*?.?x", true),
        ("a*?.*[xy]", true),
        ("a*?.*?x", true),
        ("a*?[a-z]?x", false),
    ] {
        let p = format!("{warm}{tail}");
        let re = vm(&p, 0);
        let (on, r) = calls(Mode::Always, &re, &nl_x(1000));
        assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))), "/{p}/: {r:?}");
        let (off, _) = calls(Mode::Off, &re, &nl_x(1000));
        if exact {
            assert_eq!(on, off, "/{p}/");
        } else {
            assert!(
                on <= off && off - on <= 1,
                "/{p}/: {on} with, {off} without"
            );
        }
    }
    // The boundary, with memoization on throughout and limits at or past
    // upstream's default: the count read from a run under a larger limit
    // answers at that limit and trips one below it.
    let re = vm(&format!("{warm}a*?.*[xy]"), 0);
    let s = nl_x(4600);
    let mut mo = upstream();
    mo.limits.match_limit = 100_000_000;
    let (r, stats) = run_mode(Mode::Always, &re, &s, 0, &mo, 1);
    assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))), "{r:?}");
    let c = u32::try_from(stats.calls).expect("under the larger limit");
    assert!(c > memo::UPSTREAM_LIMIT, "{c}");
    mo.limits.match_limit = c;
    let (r, _) = run_mode(Mode::Always, &re, &s, 0, &mo, 1);
    assert!(
        matches!(r, Ok((MatchStatus::NoMatch, ..))),
        "limit {c}: {r:?}"
    );
    mo.limits.match_limit = c - 1;
    let (r, _) = run_mode(Mode::Always, &re, &s, 0, &mo, 1);
    assert_eq!(r, Err((codes::ERROR_MATCHLIMIT, 0)), "limit {}", c - 1);
}

// #2068: a give-back or lazy count that memoization skips as known to fail
// is charged as the match call libpcre2 makes for it, as it is skipped. A
// lazy repeat that re-enters a greedy one at each of its N counts
// then charges about N²/2 calls and trips the match limit, as on
// libpcre2 10.49, where before the skips made it quadratic in time and
// never trip.
#[test]
fn skipped_give_backs_charge_the_match_limit() {
    let d = upstream();
    let warm = "^(?=(?:a|a|a){12}b|)";
    let nl_x = |n: usize| [vec![b'a'; n], b"\nx".to_vec()].concat();
    // The greedy give-backs (`.*`) and the lazy counts (`.*?`) skipped.
    for tail in ["a*?.*[xy]", "a*?.*x", "(?:a|b)*?.*[xy]", "a*?.*?x"] {
        let p = format!("{warm}{tail}");
        let re = vm(&p, 0);
        // 5,000²/2 is past the limit; 2,000²/2 is not.
        let r = run(&re, &nl_x(5000), 0, &d, 1);
        assert_eq!(r, Err((codes::ERROR_MATCHLIMIT, 0)), "/{p}/");
        let r = run(&re, &nl_x(2000), 0, &d, 1);
        assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))), "/{p}/: {r:?}");
        // The skips are charged: at least N²/4 calls from the start.
        let n = 1000;
        let (c, r) = calls(Mode::Always, &re, &nl_x(n));
        assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))), "/{p}/: {r:?}");
        assert!(c >= (n * n / 4) as u64, "/{p}/: {c} calls at {n}");
        // Control: a subject that matches answers.
        let subject = [vec![b'a'; 20_000], b"x".to_vec()].concat();
        let r = run(&re, &subject, 0, &d, 1);
        assert!(
            matches!(&r, Ok((MatchStatus::Matched, _, ov, ..)) if ov[..2] == [0, 20_001]),
            "/{p}/: {r:?}"
        );
    }
    // Control: a match limit below upstream's default turns memoization
    // off, and the search trips the limit as libpcre2's does.
    let re = vm(&format!("{warm}a*?.*[xy]"), 0);
    let mut low = upstream();
    low.limits.match_limit = memo::UPSTREAM_LIMIT - 1;
    let r = run(&re, &nl_x(5000), 0, &low, 1);
    assert_eq!(r, Err((codes::ERROR_MATCHLIMIT, 0)));
    // A greedy repeat inside a loop gives back over the rest of the
    // subject at each iteration: quadratic in calls, which trips the
    // limit on the longer subject, as libpcre2's search does.
    for (p, unit, tail) in [
        ("^(\\w+\\s?)*(?<=x)$", b'a', &b""[..]),
        ("^(?:a+)+(?=b)", b'a', b"c"),
        ("^(?:[a-c\\p{N}]+)+(?=b)", b'a', b"c"),
        ("^(?:\\d+|\\w+)*(?=;)", b'1', b"!"),
    ] {
        let p = &format!("(*NO_START_OPT){p}");
        let re = vm(p, 0);
        let subject = |n: usize| [vec![unit; n], tail.to_vec()].concat();
        let r = run(&re, &subject(3000), 0, &d, 1);
        assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))), "/{p}/: {r:?}");
        let r = run(&re, &subject(6000), 0, &d, 1);
        assert_eq!(r, Err((codes::ERROR_MATCHLIMIT, 0)), "/{p}/");
    }
}
