//! Backtracking control verbs and `(*MARK)` (#18): hand-built programs
//! through the verifier and the interpreter. Each pattern in a comment was
//! checked against PCRE2 10.49's `pcre2test`.
//!
//! The tests of verbs inside atomic groups, lookarounds and recursion need
//! #16 and #17. Until those modules are filled in they print a `SKIP` line
//! (the probes below) and check nothing else.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::budget::Budget;
use cg_pcre2::codes;
use cg_pcre2::driver::{self, Pattern, PatternFacts};
use cg_pcre2::vm::{
    self, ExecFlags, Input, Inst, Look, LookKind, MatchState, Outcome, Program, Verb,
    VerifiedProgram,
};
use cg_pcre2::{MatchOptions, MatchStatus};

use Inst::*;

const A: u32 = b'a' as u32;
const B: u32 = b'b' as u32;
const C: u32 = b'c' as u32;
const D: u32 = b'd' as u32;
const Q: u32 = b'q' as u32;
const X: u32 = b'x' as u32;
const Y: u32 = b'y' as u32;
const Z: u32 = b'z' as u32;

fn ok(p: Program<u8>) -> VerifiedProgram<u8> {
    match vm::verify(p) {
        Ok(v) => v,
        Err(e) => panic!("program rejected: {e:?}"),
    }
}

/// A program with verb names (name `i` is `names[i]`).
fn prog(insts: Vec<Inst>, captures: u32, names: &[&str]) -> VerifiedProgram<u8> {
    let mut p = Program::new(insts, captures);
    p.regs = 2;
    p.verb_names = names.iter().map(|n| n.as_bytes().to_vec()).collect();
    ok(p)
}

fn verb(verb: Verb) -> Inst {
    Inst::Verb { verb, name: None }
}

fn named(verb: Verb, name: u32) -> Inst {
    Inst::Verb {
        verb,
        name: Some(name),
    }
}

const THEN_BRANCH: Inst = Inst::Verb {
    verb: Verb::ThenBranch,
    name: None,
};
const THEN_END: Inst = Inst::Verb {
    verb: Verb::ThenGroupEnd,
    name: None,
};

/// One attempt at `at`, with a fresh state.
fn attempt_with(p: &VerifiedProgram<u8>, subject: &[u8], at: usize, flags: ExecFlags) -> Outcome {
    let mut state = MatchState::new();
    let input = Input {
        subject,
        start_offset: 0,
        at,
        flags,
    };
    vm::exec(p, &input, &mut state, &mut Budget::default(), None)
}

fn attempt(p: &VerifiedProgram<u8>, subject: &[u8], at: usize) -> Outcome {
    attempt_with(p, subject, at, ExecFlags::default())
}

/// What a search found.
#[derive(Debug, PartialEq, Eq)]
struct Found {
    /// The match span, or `None` for no match.
    span: Option<(usize, usize)>,
    /// Capture pairs after a match.
    groups: Vec<Option<(usize, usize)>>,
    /// The mark a caller would report: the current mark after a match,
    /// the no-match mark otherwise.
    mark: Option<String>,
}

/// A minimal driver (the real one is #19): attempts from 0, applying the
/// verbs' start-position effects; errors panic.
fn search(p: &VerifiedProgram<u8>, subject: &[u8]) -> Found {
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    let name = |n: Option<u32>| {
        n.map(|n| String::from_utf8(p.verb_names[n as usize].clone()).expect("utf-8 name"))
    };
    let mut at = 0;
    while at <= subject.len() {
        budget.reset();
        let input = Input {
            subject,
            start_offset: 0,
            at,
            flags: ExecFlags::default(),
        };
        match vm::exec(p, &input, &mut state, &mut budget, None) {
            Outcome::Match { start, end } => {
                let groups = state
                    .slots()
                    .chunks(2)
                    .skip(1)
                    .map(|pair| match pair {
                        [Some(s), Some(e)] => Some((*s, *e)),
                        _ => None,
                    })
                    .collect();
                return Found {
                    span: Some((start, end)),
                    groups,
                    mark: name(state.mark()),
                };
            }
            Outcome::NoMatch | Outcome::Prune => at += 1,
            Outcome::Skip { to } => at = if to > at { to } else { at + 1 },
            Outcome::Commit => break,
            other => panic!("unexpected outcome {other:?}"),
        }
    }
    Found {
        span: None,
        groups: Vec::new(),
        mark: name(state.nomatch_mark()),
    }
}

fn span(p: &VerifiedProgram<u8>, subject: &[u8]) -> Option<(usize, usize)> {
    search(p, subject).span
}

fn mark(p: &VerifiedProgram<u8>, subject: &[u8]) -> Option<String> {
    search(p, subject).mark
}

// ---- (*FAIL) and (*ACCEPT) ----

#[test]
fn fail_backtracks() {
    // a(*FAIL)|b
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 4,
            },
            Char(A),
            Fail,
            Jump(5),
            Char(B),
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(span(&p, b"ab"), Some((1, 2)));
    assert_eq!(span(&p, b"a"), None);
}

#[test]
fn accept_ends_the_match() {
    // a(*ACCEPT)b
    let p = prog(vec![Char(A), verb(Verb::Accept), Char(B), Match], 0, &[]);
    assert_eq!(span(&p, b"ac"), Some((0, 1)));
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Match { start: 0, end: 1 });
}

#[test]
fn accept_keeps_the_groups_the_compiler_closes() {
    // (a(*ACCEPT)b)c: the compiler closes group 1 before (*ACCEPT).
    let p = prog(
        vec![
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            verb(Verb::Accept),
            Char(B),
            Capture { group: 1, reg: 0 },
            Char(C),
            Match,
        ],
        1,
        &[],
    );
    let found = search(&p, b"ad");
    assert_eq!(found.span, Some((0, 1)));
    assert_eq!(found.groups, [Some((0, 1))]);
}

/// (?:(*ACCEPT)|a)
fn accept_or_a() -> VerifiedProgram<u8> {
    prog(
        vec![
            Split {
                first: 1,
                second: 2,
            },
            verb(Verb::Accept),
            Char(A),
            Match,
        ],
        0,
        &[],
    )
}

#[test]
fn accept_obeys_notempty() {
    let p = accept_or_a();
    let notempty = ExecFlags {
        notempty: true,
        ..ExecFlags::default()
    };
    // An empty (*ACCEPT) backtracks, as the end of the pattern does.
    assert_eq!(
        attempt_with(&p, b"a", 0, notempty),
        Outcome::Match { start: 0, end: 1 }
    );
    let atstart = ExecFlags {
        notempty_atstart: true,
        ..ExecFlags::default()
    };
    assert_eq!(
        attempt_with(&p, b"a", 0, atstart),
        Outcome::Match { start: 0, end: 1 }
    );
    assert_eq!(attempt(&p, b"a", 0), Outcome::Match { start: 0, end: 0 });
}

#[test]
fn accept_not_at_the_end_fails_the_attempt_when_endanchored() {
    // /(?:(*ACCEPT)|a)/endanchored on "a" matches "" at 1: at 0 the
    // early (*ACCEPT) ends the attempt without trying `a`.
    let p = accept_or_a();
    let end = ExecFlags {
        endanchored: true,
        ..ExecFlags::default()
    };
    assert_eq!(attempt_with(&p, b"a", 0, end), Outcome::NoMatch);
    assert_eq!(
        attempt_with(&p, b"a", 1, end),
        Outcome::Match { start: 1, end: 1 }
    );
    // The end of the pattern backtracks instead.
    let q = prog(
        vec![
            Split {
                first: 1,
                second: 2,
            },
            Match,
            Char(A),
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(
        attempt_with(&q, b"a", 0, end),
        Outcome::Match { start: 0, end: 1 }
    );
}

// ---- (*COMMIT), (*PRUNE), (*SKIP) ----

/// `a(*VERB)b|ac`
fn verb_then_b_or_ac(v: Inst, names: &[&str]) -> VerifiedProgram<u8> {
    prog(
        vec![
            Split {
                first: 1,
                second: 5,
            },
            Char(A),
            v,
            Char(B),
            Jump(7),
            Char(A),
            Char(C),
            Match,
        ],
        0,
        names,
    )
}

#[test]
fn commit_ends_the_search() {
    let p = verb_then_b_or_ac(verb(Verb::Commit), &[]);
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Commit);
    assert_eq!(span(&p, b"ac"), None);
    // A failure before the verb is an ordinary no-match.
    assert_eq!(attempt(&p, b"xac", 0), Outcome::NoMatch);
    assert_eq!(span(&p, b"ab"), Some((0, 2)));
    // a(*COMMIT)b|ac on "aab": no match; a(*PRUNE)b|ac matches at 1.
    assert_eq!(span(&p, b"aab"), None);
}

#[test]
fn prune_ends_this_attempt() {
    let p = verb_then_b_or_ac(verb(Verb::Prune), &[]);
    // The alternative `ac` is not tried.
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Prune);
    assert_eq!(span(&p, b"ac"), None);
    assert_eq!(span(&p, b"aab"), Some((1, 3)));
}

#[test]
fn skip_reports_its_position() {
    // a+(*SKIP)b
    let p = prog(
        vec![
            Char(A),
            Split {
                first: 0,
                second: 2,
            },
            verb(Verb::Skip),
            Char(B),
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(attempt(&p, b"aaac", 0), Outcome::Skip { to: 3 });
    assert_eq!(span(&p, b"aaacaab"), Some((4, 7)));
    // (?:a(*SKIP)b|ac) on "ac": no match.
    let q = verb_then_b_or_ac(verb(Verb::Skip), &[]);
    assert_eq!(attempt(&q, b"ac", 0), Outcome::Skip { to: 1 });
    assert_eq!(span(&q, b"ac"), None);
}

#[test]
fn verbs_not_backtracked_onto_do_nothing() {
    for v in [Verb::Commit, Verb::Prune, Verb::Skip, Verb::Then] {
        let p = verb_then_b_or_ac(verb(v), &[]);
        assert_eq!(span(&p, b"xab"), Some((1, 3)), "{v:?}");
    }
}

#[test]
fn a_later_verb_wins() {
    // a(*PRUNE)b(*COMMIT)c|abd on "abd": backtracking reaches (*COMMIT)
    // first.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 7,
            },
            Char(A),
            verb(Verb::Prune),
            Char(B),
            verb(Verb::Commit),
            Char(C),
            Jump(10),
            Char(A),
            Char(B),
            Char(D),
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(attempt(&p, b"abd", 0), Outcome::Commit);
    assert_eq!(attempt(&p, b"acd", 0), Outcome::Prune);
}

// ---- (*SKIP:NAME) ----

#[test]
fn skip_name_skips_to_the_mark() {
    // a(*MARK:X)b+(*SKIP:X)c on "abbbd"
    let p = prog(
        vec![
            Char(A),
            named(Verb::Mark, 0),
            Char(B),
            Split {
                first: 2,
                second: 4,
            },
            named(Verb::Skip, 0),
            Char(C),
            Match,
        ],
        0,
        &["X"],
    );
    assert_eq!(attempt(&p, b"abbbd", 0), Outcome::Skip { to: 1 });
    assert_eq!(span(&p, b"abbbd"), None);
    assert_eq!(span(&p, b"abbbc"), Some((0, 5)));
}

#[test]
fn skip_name_without_a_mark_is_ignored() {
    // A(*SKIP:A)B|AC on "AC": upstream's own example.
    let p = verb_then_b_or_ac(named(Verb::Skip, 0), &["Y"]);
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Match { start: 0, end: 2 });
}

#[test]
fn skip_name_without_a_mark_ignores_earlier_skips() {
    // (*MARK:X)a(*SKIP:X)b(*SKIP:Y)c|abd on "abd": no mark Y, so both
    // skips are ignored, even though mark X exists.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 8,
            },
            named(Verb::Mark, 0),
            Char(A),
            named(Verb::Skip, 0),
            Char(B),
            named(Verb::Skip, 1),
            Char(C),
            Jump(11),
            Char(A),
            Char(B),
            Char(D),
            Match,
        ],
        0,
        &["X", "Y"],
    );
    assert_eq!(span(&p, b"abd"), Some((0, 3)));
    // Without the (*SKIP:Y) failure, (*SKIP:X) acts.
    assert_eq!(attempt(&p, b"acd", 0), Outcome::Skip { to: 0 });
}

#[test]
fn skip_name_ignores_prune_and_then_names() {
    // (*PRUNE:X)a(*SKIP:X)b|ac on "ac": no match, mark X.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 6,
            },
            named(Verb::Prune, 0),
            Char(A),
            named(Verb::Skip, 0),
            Char(B),
            Jump(8),
            Char(A),
            Char(C),
            Match,
        ],
        0,
        &["X"],
    );
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Prune);
    let found = search(&p, b"ac");
    assert_eq!(found.span, None);
    assert_eq!(found.mark.as_deref(), Some("X"));
}

#[test]
fn skip_name_compares_names_not_indices() {
    // Two table entries with the same text.
    let p = prog(
        vec![
            Char(A),
            named(Verb::Mark, 0),
            Char(B),
            named(Verb::Skip, 1),
            Char(C),
            Match,
        ],
        0,
        &["N", "N"],
    );
    assert_eq!(attempt(&p, b"abd", 0), Outcome::Skip { to: 1 });
}

// ---- (*THEN) ----

#[test]
fn then_goes_to_the_next_alternative() {
    // (?:a(*THEN)b|ac) on "ac"
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 6,
            },
            THEN_BRANCH,
            Char(A),
            verb(Verb::Then),
            Char(B),
            Jump(9),
            THEN_BRANCH,
            Char(A),
            Char(C),
            THEN_END,
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Match { start: 0, end: 2 });
    assert_eq!(span(&p, b"ab"), Some((0, 2)));
}

#[test]
fn then_outside_an_alternation_is_prune() {
    // a(*THEN)b
    let p = prog(vec![Char(A), verb(Verb::Then), Char(B), Match], 0, &[]);
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Prune);
    // a+(*THEN)b on "aac": (*THEN) stops the a+ backtracking too.
    let q = prog(
        vec![
            Char(A),
            Split {
                first: 0,
                second: 2,
            },
            verb(Verb::Then),
            Char(B),
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(attempt(&q, b"aac", 0), Outcome::Prune);
}

#[test]
fn then_in_a_nested_alternation_stays_inside_it() {
    // (?:x(?:a(*THEN)b|ac)|xz) on "xac": the inner group's next
    // alternative. The outer group has no (*THEN) of its own, so no
    // markers.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 13,
            },
            Char(X),
            Split {
                first: 3,
                second: 8,
            },
            THEN_BRANCH,
            Char(A),
            verb(Verb::Then),
            Char(B),
            Jump(11),
            THEN_BRANCH,
            Char(A),
            Char(C),
            THEN_END,
            Jump(15),
            Char(X),
            Char(Z),
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(span(&p, b"xac"), Some((0, 3)));
    assert_eq!(span(&p, b"xz"), Some((0, 2)));
}

#[test]
fn then_after_a_nested_alternation_belongs_to_the_outer_one() {
    // (?:x(?:a(*THEN)q|b|bb)(*THEN)c|xy) on "xbbc": no match. The second
    // (*THEN) skips the inner group's `bb` and goes to `xy`.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 20,
            },
            THEN_BRANCH,
            Char(X),
            Split {
                first: 4,
                second: 9,
            },
            THEN_BRANCH,
            Char(A),
            verb(Verb::Then),
            Char(Q),
            Jump(16),
            Split {
                first: 10,
                second: 13,
            },
            THEN_BRANCH,
            Char(B),
            Jump(16),
            THEN_BRANCH,
            Char(B),
            Char(B),
            THEN_END,
            verb(Verb::Then),
            Char(C),
            Jump(23),
            THEN_BRANCH,
            Char(X),
            Char(Y),
            THEN_END,
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(attempt(&p, b"xbbc", 0), Outcome::NoMatch);
    assert_eq!(span(&p, b"xbbc"), None);
    assert_eq!(span(&p, b"xbc"), Some((0, 3)));
    assert_eq!(span(&p, b"xy"), Some((0, 2)));
}

#[test]
fn then_in_the_last_alternative_backtracks_before_the_group() {
    // (a|ab)(?:x|b(*THEN)c) on "abbc": 0-4, group 1 0-2.
    let p = prog(
        vec![
            RegSavePos { reg: 0 },
            Split {
                first: 2,
                second: 4,
            },
            Char(A),
            Jump(6),
            Char(A),
            Char(B),
            Capture { group: 1, reg: 0 },
            Split {
                first: 8,
                second: 11,
            },
            THEN_BRANCH,
            Char(X),
            Jump(15),
            THEN_BRANCH,
            Char(B),
            verb(Verb::Then),
            Char(C),
            THEN_END,
            Match,
        ],
        1,
        &[],
    );
    let found = search(&p, b"abbc");
    assert_eq!(found.span, Some((0, 4)));
    assert_eq!(found.groups, [Some((0, 2))]);
}

// ---- marks ----

#[test]
fn mark_on_match_is_the_last_on_the_path() {
    // (*MARK:A)x|y on "y": no mark; (?:(*MARK:A)x|(*MARK:B)y) on "y": B.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 4,
            },
            named(Verb::Mark, 0),
            Char(X),
            Jump(5),
            Char(Y),
            Match,
        ],
        0,
        &["A"],
    );
    assert_eq!(search(&p, b"y").span, Some((0, 1)));
    assert_eq!(mark(&p, b"y"), None);
    let q = prog(
        vec![
            Split {
                first: 1,
                second: 4,
            },
            named(Verb::Mark, 0),
            Char(X),
            Jump(6),
            named(Verb::Mark, 1),
            Char(Y),
            Match,
        ],
        0,
        &["A", "B"],
    );
    assert_eq!(mark(&q, b"y").as_deref(), Some("B"));
    assert_eq!(mark(&q, b"x").as_deref(), Some("A"));
    // (*MARK:A)(*MARK:B)a: B.
    let r = prog(
        vec![named(Verb::Mark, 0), named(Verb::Mark, 1), Char(A), Match],
        0,
        &["A", "B"],
    );
    assert_eq!(mark(&r, b"a").as_deref(), Some("B"));
}

#[test]
fn mark_on_no_match_is_the_last_seen() {
    // (*MARK:A)x|y on "z": no match, mark A.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 4,
            },
            named(Verb::Mark, 0),
            Char(X),
            Jump(5),
            Char(Y),
            Match,
        ],
        0,
        &["A"],
    );
    let found = search(&p, b"z");
    assert_eq!(found.span, None);
    assert_eq!(found.mark.as_deref(), Some("A"));
    // Without any mark run, none.
    let q = prog(vec![Char(Y), named(Verb::Mark, 0), Match], 0, &["A"]);
    assert_eq!(mark(&q, b"z"), None);
}

#[test]
fn named_commit_prune_then_set_the_mark() {
    for v in [Verb::Commit, Verb::Prune, Verb::Then] {
        // (*VERB:N)a: on "a" the match reports N.
        let p = prog(vec![named(v, 0), Char(A), Match], 0, &["N"]);
        assert_eq!(mark(&p, b"a").as_deref(), Some("N"), "{v:?}");
        // a(*VERB:N)b|ac on "ac": no match, mark N.
        let q = verb_then_b_or_ac(named(v, 0), &["N"]);
        assert_eq!(mark(&q, b"ac").as_deref(), Some("N"), "{v:?}");
    }
    // (*SKIP:N) does not set a mark.
    let s = prog(vec![named(Verb::Skip, 0), Char(A), Match], 0, &["N"]);
    assert_eq!(mark(&s, b"a"), None);
}

#[test]
fn accept_with_a_name_sets_the_mark() {
    let p = prog(
        vec![Char(A), named(Verb::Accept, 0), Char(B), Match],
        0,
        &["N"],
    );
    let found = search(&p, b"ac");
    assert_eq!(found.span, Some((0, 1)));
    assert_eq!(found.mark.as_deref(), Some("N"));
}

#[test]
fn the_driver_reports_marks_per_call() {
    // (*MARK:A)x|y through the match driver, reusing one match state.
    let program = prog(
        vec![
            Split {
                first: 1,
                second: 4,
            },
            named(Verb::Mark, 0),
            Char(X),
            Jump(5),
            Char(Y),
            Match,
        ],
        0,
        &["A"],
    );
    let pattern = Pattern {
        program: &program,
        facts: PatternFacts::default(),
    };
    let mut state = MatchState::new();
    let mut run = |subject: &[u8]| {
        let mut ovector = [0usize; 2];
        let options = MatchOptions::default();
        match driver::run(
            &pattern,
            subject,
            0,
            &options,
            &mut state,
            &mut ovector,
            None,
        ) {
            Ok(report) => (report.status, report.mark),
            Err(e) => panic!("driver error {e:?}"),
        }
    };
    assert_eq!(run(b"z"), (MatchStatus::NoMatch, Some(0)));
    assert_eq!(run(b"y"), (MatchStatus::Matched, None));
    // The previous call's mark does not leak into this one.
    assert_eq!(run(b""), (MatchStatus::NoMatch, Some(0)));
    let empty = prog(vec![Char(Y), named(Verb::Mark, 0), Match], 0, &["A"]);
    let pattern = Pattern {
        program: &empty,
        facts: PatternFacts::default(),
    };
    let mut ovector = [0usize; 2];
    let report = driver::run(
        &pattern,
        b"z",
        0,
        &MatchOptions::default(),
        &mut state,
        &mut ovector,
        None,
    );
    assert_eq!(report.map(|r| r.mark), Ok(None));
}

// ---- limits and bad programs ----

#[test]
fn verb_frames_are_charged_to_the_budget() {
    // (?:a(*MARK:A))+ over many a's: each iteration pushes frames.
    let p = prog(
        vec![
            Char(A),
            named(Verb::Mark, 0),
            Split {
                first: 0,
                second: 3,
            },
            Match,
        ],
        0,
        &["A"],
    );
    let subject = vec![b'a'; 1000];
    let input = Input::new(&subject[..], 0);
    let mut state = MatchState::new();
    let mut budget = Budget::new(10_000_000, 100, 20_000_000);
    assert_eq!(
        vm::exec(&p, &input, &mut state, &mut budget, None),
        Outcome::Error(codes::ERROR_DEPTHLIMIT)
    );
    let mut budget = Budget::new(100, 10_000_000, 20_000_000);
    assert_eq!(
        vm::exec(&p, &input, &mut state, &mut budget, None),
        Outcome::Error(codes::ERROR_MATCHLIMIT)
    );
    let mut budget = Budget::new(10_000_000, 10_000_000, 1);
    assert_eq!(
        vm::exec(&p, &input, &mut state, &mut budget, None),
        Outcome::Error(codes::ERROR_HEAPLIMIT)
    );
}

#[test]
fn a_mark_without_a_name_hides_marks_and_moves_on() {
    // The compiler's hider for a possessive group repeat (#2079): it
    // consumes nothing and sets no mark.
    let p = prog(vec![verb(Verb::Mark), Match], 0, &[]);
    assert_eq!(attempt(&p, b"a", 0), Outcome::Match { start: 0, end: 0 });
}

#[test]
fn verb_name_indices_are_verified() {
    let mut p: Program<u8> = Program::new(vec![named(Verb::Mark, 1), Match], 0);
    p.verb_names = vec![b"A".to_vec()];
    assert!(vm::verify(p).is_err());
}

// ---- verbs inside atomic groups, lookarounds and recursion (#16, #17) ----

/// True if `prog` runs; prints a SKIP line for `test` if its module is
/// still a stub.
fn supported(test: &str, needs: &str, insts: Vec<Inst>, captures: u32) -> bool {
    let p = prog(insts, captures, &[]);
    match attempt(&p, b"aa", 0) {
        Outcome::Error(codes::ERROR_INTERNAL) => {
            println!("SKIP {test} needs {needs}");
            false
        }
        _ => true,
    }
}

fn atomic_supported(test: &str) -> bool {
    supported(
        test,
        "atomic groups (#16)",
        vec![AtomicStart, Char(A), AtomicEnd, Match],
        0,
    )
}

const AHEAD: Look = Look {
    kind: LookKind::Ahead,
    negated: false,
    atomic: true,
};
const NOT_AHEAD: Look = Look {
    kind: LookKind::Ahead,
    negated: true,
    atomic: true,
};

fn look_supported(test: &str) -> bool {
    supported(
        test,
        "lookarounds (#16)",
        vec![
            LookStart {
                look: AHEAD,
                end: 2,
                cond_no: None,
            },
            Char(A),
            LookEnd,
            Match,
        ],
        0,
    )
}

fn recursion_supported(test: &str) -> bool {
    supported(
        test,
        "recursion (#17)",
        vec![
            Recurse {
                group: 1,
                target: 1,
                returns: None,
            },
            Char(A),
            GroupEnd { group: 1 },
            Match,
        ],
        1,
    )
}

#[test]
fn verbs_in_an_unfinished_atomic_group_act_on_the_pattern() {
    if !atomic_supported("verbs_in_an_unfinished_atomic_group_act_on_the_pattern") {
        return;
    }
    // (?>a(*COMMIT)b|ac)|ac on "ac": no match.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 11,
            },
            AtomicStart,
            Split {
                first: 3,
                second: 7,
            },
            Char(A),
            verb(Verb::Commit),
            Char(B),
            Jump(9),
            Char(A),
            Char(C),
            AtomicEnd,
            Jump(13),
            Char(A),
            Char(C),
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Commit);
}

#[test]
fn then_inside_an_atomic_group_with_alternatives() {
    if !atomic_supported("then_inside_an_atomic_group_with_alternatives") {
        return;
    }
    // (?>a(*THEN)b|ac) on "ac"
    let p = prog(
        vec![
            AtomicStart,
            Split {
                first: 2,
                second: 7,
            },
            THEN_BRANCH,
            Char(A),
            verb(Verb::Then),
            Char(B),
            Jump(10),
            THEN_BRANCH,
            Char(A),
            Char(C),
            THEN_END,
            AtomicEnd,
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Match { start: 0, end: 2 });
}

#[test]
fn a_mark_in_a_finished_atomic_group_is_not_seen_by_skip() {
    if !atomic_supported("a_mark_in_a_finished_atomic_group_is_not_seen_by_skip") {
        return;
    }
    // (?>a(*MARK:X))b(*SKIP:X)c|abd on "abd": 0-3.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 9,
            },
            AtomicStart,
            Char(A),
            named(Verb::Mark, 0),
            AtomicEnd,
            Char(B),
            named(Verb::Skip, 0),
            Char(C),
            Jump(12),
            Char(A),
            Char(B),
            Char(D),
            Match,
        ],
        0,
        &["X"],
    );
    assert_eq!(span(&p, b"abd"), Some((0, 3)));
}

/// `(?=a(*VERB)b)ac|ad` style: an assertion containing `a(*VERB)b`, then
/// `tail`, or `ad`.
fn assertion_with_verb(look: Look, v: Inst, tail: &[Inst]) -> VerifiedProgram<u8> {
    let mut insts = vec![
        Split {
            first: 1,
            second: 0, // patched below
        },
        LookStart {
            look,
            end: 5,
            cond_no: None,
        },
        Char(A),
        v,
        Char(B),
        LookEnd,
    ];
    insts.extend_from_slice(tail);
    let alt = u32::try_from(insts.len() + 1).expect("small program");
    insts.push(Jump(alt + 2));
    insts.extend([Char(A), Char(D), Match]);
    insts[0] = Split {
        first: 1,
        second: alt,
    };
    prog(insts, 0, &[])
}

#[test]
fn verbs_in_a_positive_assertion_escape_it() {
    if !look_supported("verbs_in_a_positive_assertion_escape_it") {
        return;
    }
    // (?=a(*COMMIT)b)ac|ad on "ad": no match.
    let p = assertion_with_verb(AHEAD, verb(Verb::Commit), &[Char(A), Char(C)]);
    assert_eq!(attempt(&p, b"ad", 0), Outcome::Commit);
    let p = assertion_with_verb(AHEAD, verb(Verb::Prune), &[Char(A), Char(C)]);
    assert_eq!(attempt(&p, b"ad", 0), Outcome::Prune);
    let p = assertion_with_verb(AHEAD, verb(Verb::Skip), &[Char(A), Char(C)]);
    assert_eq!(attempt(&p, b"ad", 0), Outcome::Skip { to: 1 });
}

#[test]
fn verbs_in_a_negative_assertion_make_it_true() {
    if !look_supported("verbs_in_a_negative_assertion_make_it_true") {
        return;
    }
    // (?!a(*COMMIT)b)ad|x on "ad": 0-2.
    for v in [Verb::Commit, Verb::Prune, Verb::Skip, Verb::Then] {
        let p = assertion_with_verb(NOT_AHEAD, verb(v), &[Char(A), Char(D)]);
        assert_eq!(
            attempt(&p, b"ad", 0),
            Outcome::Match { start: 0, end: 2 },
            "{v:?}"
        );
    }
}

#[test]
fn commit_in_an_assertion_condition_makes_it_false() {
    if !look_supported("commit_in_an_assertion_condition_makes_it_false") {
        return;
    }
    // (?(?=a(*COMMIT)b)ab|ac) on "ac": 0-2.
    let p = prog(
        vec![
            LookStart {
                look: AHEAD,
                end: 4,
                cond_no: Some(8),
            },
            Char(A),
            verb(Verb::Commit),
            Char(B),
            LookEnd,
            Char(A),
            Char(B),
            Jump(10),
            Char(A),
            Char(C),
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Match { start: 0, end: 2 });
}

#[test]
fn commit_in_a_negative_lookbehind_skips_the_shorter_lengths() {
    if !look_supported("commit_in_a_negative_lookbehind_skips_the_shorter_lengths") {
        return;
    }
    // (?<!a?(*COMMIT)b)c on "xbc": 2-3, where (?<!a?b)c has no match.
    let behind = |v: Inst| {
        prog(
            vec![
                LookStart {
                    look: Look {
                        kind: LookKind::Behind { min: 1, max: 2 },
                        negated: true,
                        atomic: true,
                    },
                    end: 5,
                    cond_no: None,
                },
                Split {
                    first: 2,
                    second: 3,
                },
                Char(A),
                v,
                Char(B),
                LookEnd,
                Char(C),
                Match,
            ],
            0,
            &[],
        )
    };
    assert_eq!(span(&behind(verb(Verb::Commit)), b"xbc"), Some((2, 3)));
    assert_eq!(span(&behind(Jump(4)), b"xbc"), None);
}

#[test]
fn then_does_not_escape_a_positive_assertion() {
    if !look_supported("then_does_not_escape_a_positive_assertion") {
        return;
    }
    // (?=a(*THEN)b)ac|ad on "ad": the assertion is false, `ad` matches.
    let p = assertion_with_verb(AHEAD, verb(Verb::Then), &[Char(A), Char(C)]);
    assert_eq!(attempt(&p, b"ad", 0), Outcome::Match { start: 0, end: 2 });
}

#[test]
fn accept_ends_an_assertion() {
    if !look_supported("accept_ends_an_assertion") {
        return;
    }
    // a(?=b(*ACCEPT)c) on "abd": 0-1; a(?!b(*ACCEPT)c) on "abd": none.
    for (look, want) in [(AHEAD, Some((0, 1))), (NOT_AHEAD, None)] {
        let p = prog(
            vec![
                Char(A),
                LookStart {
                    look,
                    end: 5,
                    cond_no: None,
                },
                Char(B),
                verb(Verb::Accept),
                Char(C),
                LookEnd,
                Match,
            ],
            0,
            &[],
        );
        assert_eq!(span(&p, b"abd"), want, "{look:?}");
    }
}

#[test]
fn accept_in_a_lookbehind_skips_the_end_check() {
    if !look_supported("accept_in_a_lookbehind_skips_the_end_check") {
        return;
    }
    // (?<=a(*ACCEPT)b)c on "axc": 2-3, although the body ends at 1.
    let p = prog(
        vec![
            LookStart {
                look: Look {
                    kind: LookKind::Behind { min: 2, max: 2 },
                    negated: false,
                    atomic: true,
                },
                end: 4,
                cond_no: None,
            },
            Char(A),
            verb(Verb::Accept),
            Char(B),
            LookEnd,
            Char(C),
            Match,
        ],
        0,
        &[],
    );
    assert_eq!(span(&p, b"axc"), Some((2, 3)));
    assert_eq!(span(&p, b"xxc"), None);
}

#[test]
fn skip_name_finds_a_mark_outside_a_negative_assertion() {
    if !look_supported("skip_name_finds_a_mark_outside_a_negative_assertion") {
        return;
    }
    // a(*MARK:X)(?!b(*SKIP:X)c)bd on "abd": the skip passes through the
    // assertion to the mark.
    let p = prog(
        vec![
            Char(A),
            named(Verb::Mark, 0),
            LookStart {
                look: NOT_AHEAD,
                end: 6,
                cond_no: None,
            },
            Char(B),
            named(Verb::Skip, 0),
            Char(C),
            LookEnd,
            Char(B),
            Char(D),
            Match,
        ],
        0,
        &["X"],
    );
    assert_eq!(attempt(&p, b"abd", 0), Outcome::Skip { to: 1 });
    let found = search(&p, b"abd");
    assert_eq!(found.span, None);
    assert_eq!(found.mark.as_deref(), Some("X"));
}

/// `(?:(?1)|a)c` with group 1 = `a(*VERB)b` after the match.
fn subroutine_with_verb(v: Inst) -> VerifiedProgram<u8> {
    prog(
        vec![
            Split {
                first: 1,
                second: 3,
            },
            Recurse {
                group: 1,
                target: 6,
                returns: None,
            },
            Jump(4),
            Char(A),
            Char(C),
            Match,
            Char(A),
            v,
            Char(B),
            GroupEnd { group: 1 },
            Fail,
        ],
        1,
        &[],
    )
}

#[test]
fn verbs_in_a_subroutine_fail_the_call() {
    if !recursion_supported("verbs_in_a_subroutine_fail_the_call") {
        return;
    }
    // (?:(?1)|a)c(?(DEFINE)(a(*COMMIT)b)) on "ac": 0-2.
    for v in [Verb::Commit, Verb::Prune, Verb::Skip, Verb::Then] {
        let p = subroutine_with_verb(verb(v));
        assert_eq!(
            attempt(&p, b"ac", 0),
            Outcome::Match { start: 0, end: 2 },
            "{v:?}"
        );
    }
}

#[test]
fn accept_returns_from_a_subroutine() {
    if !recursion_supported("accept_returns_from_a_subroutine") {
        return;
    }
    // (?1)c(?(DEFINE)(a(*ACCEPT)b)) on "ac": 0-2.
    let p = prog(
        vec![
            Recurse {
                group: 1,
                target: 3,
                returns: None,
            },
            Char(C),
            Match,
            Char(A),
            verb(Verb::Accept),
            Char(B),
            GroupEnd { group: 1 },
            Fail,
        ],
        1,
        &[],
    );
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Match { start: 0, end: 2 });
}

#[test]
fn a_verb_after_a_returned_subroutine_acts_on_the_pattern() {
    if !recursion_supported("a_verb_after_a_returned_subroutine_acts_on_the_pattern") {
        return;
    }
    // (?1)(*COMMIT)x|ab(?(DEFINE)(a)) on "ab": no match.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 5,
            },
            Recurse {
                group: 1,
                target: 8,
                returns: None,
            },
            verb(Verb::Commit),
            Char(X),
            Jump(7),
            Char(A),
            Char(B),
            Match,
            Char(A),
            GroupEnd { group: 1 },
            Fail,
        ],
        1,
        &[],
    );
    assert_eq!(attempt(&p, b"ab", 0), Outcome::Commit);
}

#[test]
fn accept_out_of_a_subroutine_closes_its_then_scopes() {
    if !recursion_supported("accept_out_of_a_subroutine_closes_its_then_scopes") {
        return;
    }
    // (?:a(?1)(*THEN)x|q)(?(DEFINE)((?:b(*ACCEPT)(*THEN)|bc))) on "abcx":
    // no match. The outer (*THEN) must not stop at the branch that
    // (*ACCEPT) left inside the subroutine and retry it with `bc`.
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 7,
            },
            THEN_BRANCH,
            Char(A),
            Recurse {
                group: 1,
                target: 11,
                returns: None,
            },
            verb(Verb::Then),
            Char(X),
            Jump(9),
            THEN_BRANCH,
            Char(Q),
            THEN_END,
            Match,
            Split {
                first: 12,
                second: 17,
            },
            THEN_BRANCH,
            Char(B),
            verb(Verb::Accept),
            verb(Verb::Then),
            Jump(20),
            THEN_BRANCH,
            Char(B),
            Char(C),
            THEN_END,
            GroupEnd { group: 1 },
            Fail,
        ],
        1,
        &[],
    );
    assert_eq!(attempt(&p, b"abcx", 0), Outcome::NoMatch);
    assert_eq!(span(&p, b"abcx"), None);
    assert_eq!(span(&p, b"abx"), Some((0, 3)));
}

/// The capture pairs and the mark of a match.
type Matched = (Vec<Option<(usize, usize)>>, Option<String>);

/// Compiles `pattern` and matches `subject` from offset 0: the capture
/// pairs and the mark of a match, `None` for no match, or the error code.
fn regex_match(pattern: &str, subject: &str) -> Result<Option<Matched>, i32> {
    use cg_pcre2::{CompileOptions, Regex};
    let re = Regex::new(pattern.as_bytes(), &CompileOptions::default()).expect("compiles");
    let pairs_len = usize::try_from(re.capture_count()).expect("fits") + 1;
    let mut ov = vec![0usize; 2 * pairs_len];
    let mut st = cg_pcre2::MatchState::new();
    let out = re
        .match_at(
            subject.as_bytes(),
            0,
            &MatchOptions::default(),
            &mut st,
            &mut ov,
        )
        .map_err(|e| e.code)?;
    if out.status != MatchStatus::Matched {
        return Ok(None);
    }
    let n = usize::try_from(out.captures).expect("fits");
    let caps = ov
        .chunks(2)
        .take(n)
        .map(|p| match p {
            [s, e] if *s != cg_pcre2::options::UNSET => Some((*s, *e)),
            _ => None,
        })
        .collect();
    let mark = out
        .mark
        .and_then(|m| re.mark(m))
        .map(|m| String::from_utf8_lossy(m).into_owned());
    Ok(Some((caps, mark)))
}

// #111: (*ACCEPT) in a subroutine call drops the choices made inside the
// call (testinput2 5453), but the call still returns, with the mark and
// the \K set inside it.
#[test]
fn accept_in_a_recursion_discards_its_choices() {
    assert_eq!(
        regex_match("^(?(DEFINE)(..(*ACCEPT)|...))(?1)$", "abc"),
        Ok(None)
    );
    assert_eq!(
        regex_match("^(?(DEFINE)(..(*ACCEPT)|...))(?1)$", "ab"),
        Ok(Some((vec![Some((0, 2))], None)))
    );
    assert_eq!(
        regex_match("^(?(DEFINE)(a(*ACCEPT)b|ac))(?1)c", "acc"),
        Ok(Some((vec![Some((0, 2))], None)))
    );
    assert_eq!(
        regex_match("(?1)(?(DEFINE)(a(*:M)\\K(*ACCEPT)))b", "ab"),
        Ok(Some((vec![Some((1, 2))], Some("M".into()))))
    );
}

// #111: (*ACCEPT) ends a non-atomic assertion without its choices
// (testinput2 6196).
#[test]
fn accept_in_a_non_atomic_assertion_discards_its_choices() {
    assert_eq!(
        regex_match("(*napla:a(*ACCEPT)zz|(.))\\1..", "abcd"),
        Ok(Some((vec![Some((1, 4)), Some((1, 2))], None)))
    );
    // Without (*ACCEPT) the body's choices stay.
    assert_eq!(
        regex_match("(*napla:a|(.))\\1..", "abcd"),
        Ok(Some((vec![Some((0, 3)), Some((0, 1))], None)))
    );
}

// ABI-036 (#1075): in a group that calls itself, (*PRUNE), (*SKIP) and
// (*COMMIT) fail the call they ran in, not a later call of the same
// group, as libpcre2 10.49's JIT gives them (its interpreter fails call
// L+1 in place of call L). The last pattern numbers the nested calls
// apart, where the interpreter agrees too.
#[test]
fn verbs_in_a_self_recursion_fail_only_their_own_call() {
    for (pattern, subject, want) in [
        ("a(?0)(*:n)(*PRUNE:m)(*SKIP:m)m|a+", "aaaaaa", Some((1, 6))),
        ("a(?0)(*:n)(*PRUNE:m)(*SKIP:m)m|a+", "aaa", Some((0, 3))),
        ("a(?0)(*PRUNE)m|a+", "aaaaaa", Some((1, 6))),
        ("a(?0)(*COMMIT)m|a+", "aaa", Some((0, 3))),
        ("a(?0)(*SKIP)m|a+", "aaa", Some((0, 3))),
        ("(?<g>a(?&g)(*PRUNE)m|a+)", "aaaaaa", Some((1, 6))),
        (
            "a(?1)(*PRUNE)m|a+(?(DEFINE)(a(?1)(*PRUNE)m|a+))",
            "aaaaaa",
            Some((1, 6)),
        ),
        (
            "a(?1)(*PRUNE)m|a+(?(DEFINE)(a(?2)(*PRUNE)m|a+)(a(?1)(*PRUNE)m|a+))",
            "aaaaaa",
            Some((1, 6)),
        ),
    ] {
        assert_eq!(
            spans_with(pattern, 0, &[(subject, 0)]),
            [want],
            "{pattern} on {subject}"
        );
    }
}

// ---- the (*SKIP:NAME) ignore count across attempts (#88) ----

/// `a(*SKIP)b(*SKIP:Y)c|(*MARK:Y)b(*SKIP:Y)z|bd` (the issue's repro).
const SKIP_CARRY: &str = "a(*SKIP)b(*SKIP:Y)c|(*MARK:Y)b(*SKIP:Y)z|bd";

/// Compiles `pattern` with the compile option bits `copts` and matches
/// each `(subject, match option bits)` in turn from offset 0, reusing one
/// match state: the match spans.
fn spans_with(pattern: &str, copts: u32, calls: &[(&str, u32)]) -> Vec<Option<(usize, usize)>> {
    use cg_pcre2::{CompileOptions, Regex};
    let options = CompileOptions {
        options: copts,
        ..CompileOptions::default()
    };
    let re = Regex::new(pattern.as_bytes(), &options).expect("compiles");
    let mut st = cg_pcre2::MatchState::new();
    calls
        .iter()
        .map(|&(subject, mopts)| {
            let mut ov = [0usize; 2];
            let out = re
                .match_at(
                    subject.as_bytes(),
                    0,
                    &MatchOptions::with_options(mopts),
                    &mut st,
                    &mut ov,
                )
                .expect("no error");
            (out.status == MatchStatus::Matched).then_some((ov[0], ov[1]))
        })
        .collect()
}

#[test]
fn skip_name_ignore_count_carries_over_a_forward_skip() {
    // Hand-built SKIP_CARRY: at offset 0 (*SKIP:Y) finds no mark, so the
    // re-run ignores one (*SKIP:Y) and ends at (*SKIP), forward to 1.
    // Upstream keeps the count, so at 1 the first (*SKIP:Y) is ignored
    // too and "bd" matches (pcre2test: " 0: bd").
    let p = prog(
        vec![
            Split {
                first: 1,
                second: 7,
            },
            Char(A),
            verb(Verb::Skip),
            Char(B),
            named(Verb::Skip, 0),
            Char(C),
            Jump(15),
            Split {
                first: 8,
                second: 13,
            },
            named(Verb::Mark, 0),
            Char(B),
            named(Verb::Skip, 0),
            Char(Z),
            Jump(15),
            Char(B),
            Char(D),
            Match,
        ],
        0,
        &["Y"],
    );
    assert_eq!(attempt(&p, b"abd", 0), Outcome::Skip { to: 1 });
    // A fresh attempt at 1 carries nothing: (*SKIP:Y) finds mark Y.
    assert_eq!(attempt(&p, b"abd", 1), Outcome::Skip { to: 1 });
    assert_eq!(span(&p, b"abd"), Some((1, 3)));
}

/// #1949: the VM's own entry points re-run an attempt whose
/// `(*SKIP:NAME)` found no mark after an earlier one's skip was confined
/// (here by a negative lookahead), as the driver's attempts do: the re-run
/// ignores both and takes the outer `|ac` (libpcre2-8 10.49: `0: ac`).
#[test]
fn skip_name_rerun_through_exec_with() {
    use cg_pcre2::compile::{self, Settings};
    use cg_pcre2_syntax::ir::{LowerOptions, lower};
    use cg_pcre2_syntax::parse::{ParseOptions, parse};
    let vm_prog = |pattern: &[u8]| -> VerifiedProgram<u8> {
        let ast = parse(pattern, &ParseOptions::default()).expect("parses");
        let ir = lower(&ast, &LowerOptions::new(pattern)).expect("lowers");
        ok(compile::compile::<u8>(&ir, &Settings::default()).expect("compiles"))
    };
    let p = vm_prog(br"(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)|ac");
    let mut state = MatchState::new();
    let input = Input {
        subject: b"ac",
        start_offset: 0,
        at: 0,
        flags: ExecFlags::default(),
    };
    let (out, _) = vm::exec_with(
        &p,
        &input,
        &vm::Bounds::default(),
        &mut state,
        &mut Budget::default(),
        None,
    );
    assert_eq!(out, Outcome::Match { start: 0, end: 2 });
    assert_eq!(attempt(&p, b"ac", 0), Outcome::Match { start: 0, end: 2 });
    // Without the outer branch the re-run fails too: no match at 0.
    let q = vm_prog(br"(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)");
    assert_eq!(attempt(&q, b"ac", 0), Outcome::NoMatch);
}

#[test]
fn skip_name_ignore_count_through_the_driver() {
    use cg_pcre2::options::NO_START_OPTIMIZE;
    // pcre2test: abd -> " 0: bd" with and without no_start_optimize.
    for copts in [0, NO_START_OPTIMIZE] {
        assert_eq!(spans_with(SKIP_CARRY, copts, &[("abd", 0)]), [Some((1, 3))]);
    }
    // Without the failed (*SKIP:Y) at 0 nothing is ignored: (*SKIP:Y)
    // finds mark Y and the match fails.
    assert_eq!(spans_with(SKIP_CARRY, 0, &[("bd", 0)]), [None]);
}

#[test]
fn skip_name_ignore_count_is_cleared_by_other_outcomes() {
    use cg_pcre2::options::{ANCHORED, NO_START_OPTIMIZE};
    // abxbd: the count carries to offset 1, whose attempt ends in no
    // match and clears it, so at 3 (*SKIP:Y) acts again (pcre2test: "No
    // match"). With "|x" the attempt at 2 matches instead.
    assert_eq!(
        spans_with(SKIP_CARRY, NO_START_OPTIMIZE, &[("abxbd", 0)]),
        [None]
    );
    let with_x = format!("{SKIP_CARRY}|x");
    assert_eq!(
        spans_with(&with_x, NO_START_OPTIMIZE, &[("abxbd", 0), ("abdbd", 0)]),
        [Some((2, 3)), Some((1, 3))]
    );
    // An anchored call ends after the forward (*SKIP) with the count
    // still set; the next call on the same match state starts from 0, so
    // "bd" does not match (pcre2test: "No match" for both).
    assert_eq!(
        spans_with(
            SKIP_CARRY,
            NO_START_OPTIMIZE,
            &[("abd", ANCHORED), ("bd", 0)]
        ),
        [None, None]
    );
}
