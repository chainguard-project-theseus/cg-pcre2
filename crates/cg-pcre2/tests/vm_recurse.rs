//! VM recursion, subroutine calls and conditionals (#17): hand-built
//! programs through the verifier and the interpreter.
//!
//! Each program is written as the compiler (#28) lays it out: a recursion
//! target starts at the group's first instruction, and its `GroupEnd`
//! comes just before its `Capture`. `(?(DEFINE)...)` and
//! `(?(VERSION...)...)` are resolved by the compiler (a `DEFINE` block is
//! jumped over); assertion conditions are `LookStart` with `cond_no`, in
//! the assertion module (#16).
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::budget::Budget;
use cg_pcre2::codes;
use cg_pcre2::vm::{
    self, Anchor, Class, Condition, ExecFlags, Input, Inst, MatchState, Outcome, Program,
    VerifiedProgram,
};

use Inst::*;

const A: u32 = b'a' as u32;
const B: u32 = b'b' as u32;
const C: u32 = b'c' as u32;
const P: u32 = b'p' as u32;
const Q: u32 = b'q' as u32;
const X: u32 = b'x' as u32;
const Y: u32 = b'y' as u32;
const Z: u32 = b'z' as u32;

type Caps = Vec<Option<(usize, usize)>>;

fn ok(insts: Vec<Inst>, captures: u32, regs: u32, lists: Vec<Vec<u32>>) -> VerifiedProgram<u8> {
    let mut p = Program::new(insts, captures);
    p.regs = regs;
    p.lists = lists;
    match vm::verify(p) {
        Ok(v) => v,
        Err(e) => panic!("program rejected: {e:?}"),
    }
}

/// A minimal start-position loop (the real one is #19): the first attempt
/// that does not end in `NoMatch`, with the state it left.
fn search_in(
    p: &VerifiedProgram<u8>,
    subject: &[u8],
    flags: ExecFlags,
    budget: &mut Budget,
    state: &mut MatchState,
) -> Outcome {
    for at in 0..=subject.len() {
        budget.reset();
        let input = Input {
            subject,
            start_offset: 0,
            at,
            flags,
        };
        let out = vm::exec(p, &input, state, budget, None);
        if out != Outcome::NoMatch {
            return out;
        }
    }
    Outcome::NoMatch
}

fn outcome(p: &VerifiedProgram<u8>, subject: &[u8], flags: ExecFlags, budget: Budget) -> Outcome {
    let mut budget = budget;
    search_in(p, subject, flags, &mut budget, &mut MatchState::new())
}

fn pairs(state: &MatchState) -> Caps {
    state
        .slots()
        .chunks(2)
        .map(|pair| match pair {
            [Some(s), Some(e)] => Some((*s, *e)),
            _ => None,
        })
        .collect()
}

/// The capture pairs of the first match, or `None`.
fn find(p: &VerifiedProgram<u8>, subject: &[u8]) -> Option<Caps> {
    let mut state = MatchState::new();
    let out = search_in(
        p,
        subject,
        ExecFlags::default(),
        &mut Budget::default(),
        &mut state,
    );
    match out {
        Outcome::Match { .. } => Some(pairs(&state)),
        Outcome::NoMatch => None,
        other => panic!("unexpected outcome {other:?} for {subject:?}"),
    }
}

fn span(p: &VerifiedProgram<u8>, subject: &[u8]) -> Option<(usize, usize)> {
    find(p, subject).and_then(|caps| caps.first().copied().flatten())
}

const DISABLE: ExecFlags = ExecFlags {
    notbol: false,
    noteol: false,
    notempty: false,
    notempty_atstart: false,
    endanchored: false,
    disable_recurseloop_check: true,
};

// ---- recursion ----

/// `(\((?:[^()]|(?1))*\))`
fn balanced() -> VerifiedProgram<u8> {
    let mut parens = Class::new();
    parens.add_range(u32::from(b'('), u32::from(b')'));
    parens.negated = true;
    let mut p = Program::new(
        vec![
            RegSavePos { reg: 0 },
            Char(u32::from(b'(')),
            Split {
                first: 3,
                second: 8,
            },
            Split {
                first: 4,
                second: 6,
            },
            Class(0),
            Jump(2),
            Recurse {
                group: 1,
                target: 0,
                returns: None,
            },
            Jump(2),
            Char(u32::from(b')')),
            GroupEnd { group: 1 },
            Capture { group: 1, reg: 0 },
            Match,
        ],
        1,
    );
    p.regs = 1;
    p.classes = vec![parens];
    vm::verify(p).expect("balanced program")
}

#[test]
fn balanced_parentheses() {
    let p = balanced();
    assert_eq!(
        find(&p, b"x(a(b)c)y"),
        Some(vec![Some((1, 8)), Some((1, 8))])
    );
    assert_eq!(span(&p, b"((()())())"), Some((0, 10)));
    assert_eq!(span(&p, b"((a)"), Some((1, 4)));
    assert_eq!(span(&p, b"(()"), Some((1, 3)));
    assert_eq!(span(&p, b")("), None);
    assert_eq!(span(&p, b"((("), None);
}

#[test]
fn deep_recursion_uses_no_native_stack() {
    let p = balanced();
    let n = 100_000;
    let mut s = vec![b'('; n];
    s.extend(std::iter::repeat_n(b')', n));
    // Upstream's default limits: the hardened profile's depth limit
    // (design 7) is below this nesting.
    let mut budget = Budget::new(10_000_000, 10_000_000, 20_000_000);
    let mut state = MatchState::new();
    let out = search_in(&p, &s, ExecFlags::default(), &mut budget, &mut state);
    assert!(matches!(out, Outcome::Match { .. }), "{out:?}");
    assert_eq!(pairs(&state).first().copied().flatten(), Some((0, 2 * n)));
}

/// `^(a(?1)a|b(?1)b|a|b|)$`
fn palindrome() -> VerifiedProgram<u8> {
    let rec = Recurse {
        group: 1,
        target: 1,
        returns: None,
    };
    ok(
        vec![
            Assert(Anchor::SubjectStart),
            RegSavePos { reg: 0 },
            Split {
                first: 3,
                second: 7,
            },
            Char(A),
            rec,
            Char(A),
            Jump(17),
            Split {
                first: 8,
                second: 12,
            },
            Char(B),
            rec,
            Char(B),
            Jump(17),
            Split {
                first: 13,
                second: 15,
            },
            Char(A),
            Jump(17),
            Split {
                first: 16,
                second: 17,
            },
            Char(B),
            GroupEnd { group: 1 },
            Capture { group: 1, reg: 0 },
            Assert(Anchor::SubjectEnd),
            Match,
        ],
        1,
        1,
        vec![],
    )
}

/// Recursion is not atomic: every palindrome needs backtracking into
/// recursions that have already returned.
#[test]
fn palindromes() {
    let p = palindrome();
    for len in 0..=8u32 {
        for bits in 0..(1u32 << len) {
            let s: Vec<u8> = (0..len)
                .map(|i| if bits & (1 << i) != 0 { b'b' } else { b'a' })
                .collect();
            let is_palindrome = s.iter().eq(s.iter().rev());
            let want = is_palindrome.then(|| vec![Some((0, s.len())), Some((0, s.len()))]);
            assert_eq!(find(&p, &s), want, "{:?}", String::from_utf8_lossy(&s));
        }
    }
}

/// `^(?1)c` with `(?(DEFINE)(a|ab))`: the call first matches `a`, then
/// backtracking into it finds `ab`.
#[test]
fn backtracking_into_a_returned_call() {
    let p = ok(
        vec![
            Jump(9),
            RegSavePos { reg: 0 },
            Split {
                first: 3,
                second: 5,
            },
            Char(A),
            Jump(7),
            Char(A),
            Char(B),
            GroupEnd { group: 1 },
            Capture { group: 1, reg: 0 },
            Assert(Anchor::SubjectStart),
            Recurse {
                group: 1,
                target: 1,
                returns: None,
            },
            Char(C),
            Match,
        ],
        1,
        1,
        vec![],
    );
    assert_eq!(find(&p, b"abc"), Some(vec![Some((0, 3)), None]));
    assert_eq!(find(&p, b"ac"), Some(vec![Some((0, 2)), None]));
    assert_eq!(find(&p, b"abd"), None);
}

/// `(a(?1)?b)`: the caller's registers (here the group's start) come back
/// on return.
#[test]
fn registers_restored_on_return() {
    let p = ok(
        vec![
            RegSavePos { reg: 0 },
            Char(A),
            Split {
                first: 3,
                second: 4,
            },
            Recurse {
                group: 1,
                target: 0,
                returns: None,
            },
            Char(B),
            GroupEnd { group: 1 },
            Capture { group: 1, reg: 0 },
            Match,
        ],
        1,
        1,
        vec![],
    );
    assert_eq!(find(&p, b"aabb"), Some(vec![Some((0, 4)), Some((0, 4))]));
    assert_eq!(find(&p, b"xaaabbb"), Some(vec![Some((1, 7)), Some((1, 7))]));
    assert_eq!(find(&p, b"aab"), Some(vec![Some((1, 3)), Some((1, 3))]));
}

/// `(?1)z(a(b)?)`, optionally with the 10.47 return list `(?1(2))`.
fn call_then_group(returns: Option<u32>, lists: Vec<Vec<u32>>) -> VerifiedProgram<u8> {
    ok(
        vec![
            Recurse {
                group: 1,
                target: 2,
                returns,
            },
            Char(Z),
            RegSavePos { reg: 0 },
            Char(A),
            Split {
                first: 5,
                second: 8,
            },
            RegSavePos { reg: 1 },
            Char(B),
            Capture { group: 2, reg: 1 },
            GroupEnd { group: 1 },
            Capture { group: 1, reg: 0 },
            Match,
        ],
        2,
        2,
        lists,
    )
}

#[test]
fn captures_restored_on_return() {
    // Group 2 is set inside the call and reset when it returns.
    let p = call_then_group(None, vec![]);
    assert_eq!(
        find(&p, b"abza"),
        Some(vec![Some((0, 4)), Some((3, 4)), None])
    );
    assert_eq!(
        find(&p, b"azab"),
        Some(vec![Some((0, 4)), Some((2, 4)), Some((3, 4))])
    );
}

#[test]
fn return_list_keeps_listed_groups() {
    let p = call_then_group(Some(0), vec![vec![2]]);
    assert_eq!(
        find(&p, b"abza"),
        Some(vec![Some((0, 4)), Some((3, 4)), Some((1, 2))])
    );
    // A listed group the call did not set keeps the caller's value.
    assert_eq!(
        find(&p, b"azab"),
        Some(vec![Some((0, 4)), Some((2, 4)), Some((3, 4))])
    );
    // Listing the called group itself: it is not captured by a return.
    let p = call_then_group(Some(0), vec![vec![1, 2]]);
    assert_eq!(
        find(&p, b"abza"),
        Some(vec![Some((0, 4)), Some((3, 4)), Some((1, 2))])
    );
}

/// `(?(DEFINE)((b)))(a)(?2)`, optionally `(?2(3))`: `capture_last` is the
/// caller's after a return, as upstream, even with a return list.
fn define_block(returns: Option<u32>, lists: Vec<Vec<u32>>) -> VerifiedProgram<u8> {
    ok(
        vec![
            Jump(7),
            RegSavePos { reg: 1 },
            RegSavePos { reg: 2 },
            Char(B),
            Capture { group: 3, reg: 2 },
            GroupEnd { group: 2 },
            Capture { group: 2, reg: 1 },
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            Recurse {
                group: 2,
                target: 1,
                returns,
            },
            Match,
        ],
        3,
        3,
        lists,
    )
}

#[test]
fn define_and_capture_last() {
    for (p, g3) in [
        (define_block(None, vec![]), None),
        (define_block(Some(0), vec![vec![3]]), Some((1, 2))),
    ] {
        let mut state = MatchState::new();
        let out = search_in(
            &p,
            b"ab",
            ExecFlags::default(),
            &mut Budget::default(),
            &mut state,
        );
        assert_eq!(out, Outcome::Match { start: 0, end: 2 });
        assert_eq!(
            pairs(&state),
            vec![Some((0, 2)), Some((0, 1)), None, g3],
            "{p:?}"
        );
        assert_eq!(state.capture_last(), 1);
    }
}

// ---- conditions ----

#[test]
fn condition_group_set() {
    // (a)?(?(1)b|c)
    let p = ok(
        vec![
            Split {
                first: 1,
                second: 4,
            },
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            Cond {
                cond: Condition::Group(1),
                no: 7,
            },
            Char(B),
            Jump(8),
            Char(C),
            Match,
        ],
        1,
        1,
        vec![],
    );
    assert_eq!(span(&p, b"ab"), Some((0, 2)));
    assert_eq!(span(&p, b"c"), Some((0, 1)));
    assert_eq!(span(&p, b"ac"), Some((1, 2)));
    assert_eq!(span(&p, b"b"), None);
}

#[test]
fn condition_group_list() {
    // (?|...) style duplicate name: (?:(?<n>a)|(?<n>b))?(?(<n>)x|y)
    let p = ok(
        vec![
            Split {
                first: 1,
                second: 9,
            },
            Split {
                first: 2,
                second: 6,
            },
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            Jump(9),
            RegSavePos { reg: 1 },
            Char(B),
            Capture { group: 2, reg: 1 },
            Cond {
                cond: Condition::GroupList(0),
                no: 12,
            },
            Char(X),
            Jump(13),
            Char(Y),
            Match,
        ],
        2,
        2,
        vec![vec![1, 2]],
    );
    assert_eq!(span(&p, b"ax"), Some((0, 2)));
    assert_eq!(span(&p, b"bx"), Some((0, 2)));
    assert_eq!(span(&p, b"y"), Some((0, 1)));
    assert_eq!(span(&p, b"ay"), Some((1, 2)));
    assert_eq!(span(&p, b"x"), None);
}

#[test]
fn condition_any_recursion() {
    // (?(R)a|b(?R))
    let p = ok(
        vec![
            Cond {
                cond: Condition::Recursion,
                no: 3,
            },
            Char(A),
            Jump(5),
            Char(B),
            Recurse {
                group: 0,
                target: 0,
                returns: None,
            },
            GroupEnd { group: 0 },
            Match,
        ],
        0,
        0,
        vec![],
    );
    assert_eq!(span(&p, b"ba"), Some((0, 2)));
    assert_eq!(span(&p, b"xba"), Some((1, 3)));
    assert_eq!(span(&p, b"bb"), None);
    assert_eq!(span(&p, b"a"), None);
}

/// `(x(?(Rn)a|b))(?1)` with the condition given.
fn recursion_cond(cond: Condition, lists: Vec<Vec<u32>>) -> VerifiedProgram<u8> {
    ok(
        vec![
            RegSavePos { reg: 0 },
            Char(X),
            Cond { cond, no: 5 },
            Char(A),
            Jump(6),
            Char(B),
            GroupEnd { group: 1 },
            Capture { group: 1, reg: 0 },
            Recurse {
                group: 1,
                target: 0,
                returns: None,
            },
            Match,
        ],
        2,
        1,
        lists,
    )
}

#[test]
fn condition_recursion_into_group() {
    let r1 = recursion_cond(Condition::RecursionGroup(1), vec![]);
    assert_eq!(
        find(&r1, b"xbxa"),
        Some(vec![Some((0, 4)), Some((0, 2)), None])
    );
    assert_eq!(span(&r1, b"xbxb"), None);
    let r2 = recursion_cond(Condition::RecursionGroup(2), vec![]);
    assert_eq!(span(&r2, b"xbxb"), Some((0, 4)));
    assert_eq!(span(&r2, b"xbxa"), None);
}

#[test]
fn condition_recursion_into_name_list() {
    let hit = recursion_cond(Condition::RecursionList(0), vec![vec![2, 1]]);
    assert_eq!(span(&hit, b"xbxa"), Some((0, 4)));
    assert_eq!(span(&hit, b"xbxb"), None);
    let miss = recursion_cond(Condition::RecursionList(0), vec![vec![2]]);
    assert_eq!(span(&miss, b"xbxb"), Some((0, 4)));
}

/// `(?(DEFINE)(a)((?1)(?(R2)x|y)))(?2)(?(R)p|q)`: after the inner call
/// returns, the condition sees the outer recursion; after the outer one,
/// none.
#[test]
fn condition_after_nested_returns() {
    let p = ok(
        vec![
            Jump(13),
            RegSavePos { reg: 0 },
            Char(A),
            GroupEnd { group: 1 },
            Capture { group: 1, reg: 0 },
            RegSavePos { reg: 1 },
            Recurse {
                group: 1,
                target: 1,
                returns: None,
            },
            Cond {
                cond: Condition::RecursionGroup(2),
                no: 10,
            },
            Char(X),
            Jump(11),
            Char(Y),
            GroupEnd { group: 2 },
            Capture { group: 2, reg: 1 },
            Recurse {
                group: 2,
                target: 5,
                returns: None,
            },
            Cond {
                cond: Condition::Recursion,
                no: 17,
            },
            Char(P),
            Jump(18),
            Char(Q),
            Match,
        ],
        2,
        2,
        vec![],
    );
    assert_eq!(find(&p, b"axq"), Some(vec![Some((0, 3)), None, None]));
    assert_eq!(span(&p, b"ayq"), None);
    assert_eq!(span(&p, b"axp"), None);
}

// ---- loops and limits ----

/// `(?R)`
fn whole_recursion() -> VerifiedProgram<u8> {
    ok(
        vec![
            Recurse {
                group: 0,
                target: 0,
                returns: None,
            },
            GroupEnd { group: 0 },
            Match,
        ],
        0,
        0,
        vec![],
    )
}

#[test]
fn left_recursion_is_a_recursion_loop() {
    let p = whole_recursion();
    assert_eq!(
        outcome(&p, b"abcd", ExecFlags::default(), Budget::default()),
        Outcome::Error(codes::ERROR_RECURSELOOP)
    );
    assert_eq!(
        outcome(&p, b"", ExecFlags::default(), Budget::default()),
        Outcome::Error(codes::ERROR_RECURSELOOP)
    );
}

#[test]
fn recursion_loop_after_a_failed_branch() {
    // (a|(?R))
    let p = ok(
        vec![
            RegSavePos { reg: 0 },
            Split {
                first: 2,
                second: 4,
            },
            Char(A),
            Jump(5),
            Recurse {
                group: 0,
                target: 0,
                returns: None,
            },
            Capture { group: 1, reg: 0 },
            GroupEnd { group: 0 },
            Match,
        ],
        1,
        1,
        vec![],
    );
    assert_eq!(find(&p, b"abcd"), Some(vec![Some((0, 1)), Some((0, 1))]));
    assert_eq!(
        outcome(&p, b"defg", ExecFlags::default(), Budget::default()),
        Outcome::Error(codes::ERROR_RECURSELOOP)
    );
}

/// `(?(DEFINE)((?2))((?1)))(?1)`: the loop goes through another group.
fn mutual_recursion() -> VerifiedProgram<u8> {
    ok(
        vec![
            Jump(9),
            RegSavePos { reg: 0 },
            Recurse {
                group: 2,
                target: 5,
                returns: None,
            },
            GroupEnd { group: 1 },
            Capture { group: 1, reg: 0 },
            RegSavePos { reg: 1 },
            Recurse {
                group: 1,
                target: 1,
                returns: None,
            },
            GroupEnd { group: 2 },
            Capture { group: 2, reg: 1 },
            Recurse {
                group: 1,
                target: 1,
                returns: None,
            },
            Match,
        ],
        2,
        2,
        vec![],
    )
}

#[test]
fn mutual_recursion_loop() {
    assert_eq!(
        outcome(
            &mutual_recursion(),
            b"x",
            ExecFlags::default(),
            Budget::default()
        ),
        Outcome::Error(codes::ERROR_RECURSELOOP)
    );
}

/// With the check disabled, a recursion loop runs into a limit instead
/// (upstream's `/(?0)/` with `disable_recurseloop_check,match_limit=100`).
#[test]
fn disabled_loop_check_hits_limits() {
    let p = whole_recursion();
    assert_eq!(
        outcome(
            &p,
            b"abc",
            DISABLE,
            Budget::new(100, 10_000_000, 20_000_000)
        ),
        Outcome::Error(codes::ERROR_MATCHLIMIT)
    );
    assert_eq!(
        outcome(
            &p,
            b"abc",
            DISABLE,
            Budget::new(10_000_000, 1000, 20_000_000)
        ),
        Outcome::Error(codes::ERROR_DEPTHLIMIT)
    );
    assert_eq!(
        outcome(&p, b"abc", DISABLE, Budget::new(10_000_000, 10_000_000, 1)),
        Outcome::Error(codes::ERROR_HEAPLIMIT)
    );
    assert_eq!(
        outcome(
            &mutual_recursion(),
            b"x",
            DISABLE,
            Budget::new(1000, 10_000_000, 20_000_000)
        ),
        Outcome::Error(codes::ERROR_MATCHLIMIT)
    );
}

#[test]
fn depth_limit_trips_in_deep_recursion() {
    let p = balanced();
    let mut s = vec![b'('; 1000];
    s.extend(std::iter::repeat_n(b')', 1000));
    assert_eq!(
        outcome(
            &p,
            &s,
            ExecFlags::default(),
            Budget::new(10_000_000, 100, 20_000_000)
        ),
        Outcome::Error(codes::ERROR_DEPTHLIMIT)
    );
    assert_eq!(
        outcome(&p, &s, ExecFlags::default(), Budget::default()),
        Outcome::Match {
            start: 0,
            end: 2000
        }
    );
}

/// An attempt that stopped inside a recursion leaves nothing behind for
/// the next one on the same state.
#[test]
fn state_reuse_after_an_error_inside_a_recursion() {
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    let looping = whole_recursion();
    assert_eq!(
        search_in(
            &looping,
            b"ab",
            ExecFlags::default(),
            &mut budget,
            &mut state
        ),
        Outcome::Error(codes::ERROR_RECURSELOOP)
    );
    // `(?(R)a|b(?R))` at top level must not think it is still recursing.
    let p = ok(
        vec![
            Cond {
                cond: Condition::Recursion,
                no: 3,
            },
            Char(A),
            Jump(5),
            Char(B),
            Recurse {
                group: 0,
                target: 0,
                returns: None,
            },
            GroupEnd { group: 0 },
            Match,
        ],
        0,
        0,
        vec![],
    );
    assert_eq!(
        search_in(&p, b"ba", ExecFlags::default(), &mut budget, &mut state),
        Outcome::Match { start: 0, end: 2 }
    );
}

// The loop check also compares upstream's "last used" position: after
// a failure further on, the same call at the same position is not a loop
// (testinput2's `/|(?0)./endanchored`), but a call that can make no
// progress still is.
#[test]
fn recursion_loop_check_compares_the_last_used_position() {
    use cg_pcre2::{CompileOptions, MatchOptions, MatchStatus, Regex};
    let run = |pattern: &str, opts: u32, subject: &str| {
        let re = Regex::new(pattern.as_bytes(), &CompileOptions::default()).expect("compiles");
        let mut ov = [0usize; 4];
        let mut st = cg_pcre2::MatchState::new();
        re.match_at(
            subject.as_bytes(),
            0,
            &MatchOptions::with_options(opts),
            &mut st,
            &mut ov,
        )
        .map(|o| (o.status == MatchStatus::Matched).then_some((ov[0], ov[1])))
        .map_err(|e| e.code)
    };
    let endanchored = cg_pcre2::options::ENDANCHORED;
    assert_eq!(run("|(?0).", endanchored, "abcd"), Ok(Some((0, 4))));
    assert_eq!(run("(a|(?R))", 0, "defg"), Err(codes::ERROR_RECURSELOOP));
    // A character repeat that fails on its first unit (#1879's early
    // fail) uses that unit, as its run would (#1899): the first call of
    // group 1 at 0 fails `b+` on `a`, which moves the last used position
    // to 1, so the second call at 0, made once group 2 is set, is no
    // loop and matches empty, as in libpcre2 10.49. With nothing tested
    // between the calls the second is a loop there too.
    for b in ["b+", "b{2,5}", "b+?", "b++"] {
        let p = format!("^(?:(?1)|z)({b}|(?(2)|()(?1)))");
        assert_eq!(run(&p, 0, "a"), Ok(Some((0, 0))), "{p}");
    }
    assert_eq!(
        run("^(?:(?1)|z)((?(2)|()(?1)))", 0, "a"),
        Err(codes::ERROR_RECURSELOOP)
    );
}

/// Counts the callouts it is passed.
struct CountCallouts(usize);

impl vm::CalloutHandler for CountCallouts {
    fn callout(&mut self, _: &vm::CalloutBlock<'_, u8>) -> i32 {
        self.0 += 1;
        0
    }
}

// A lazy repeat's count that its following unit rules out, and that is
// not tried, still moves "last used" as the failing unit would: in the
// group, the count ending at 2 fails on `y` (or `yz`) at the newline and
// makes 3 used, so the inner `(?1)` at 0 is no loop until a second level
// of the group, and callout 1 runs twice, as in libpcre2 10.49. The
// callout turns memoization off, so the count is not tried.
#[test]
fn recursion_loop_check_sees_a_lazy_repeats_ruled_out_counts() {
    use cg_pcre2::{CompileOptions, MatchOptions, Regex};
    for pattern in [
        r"^(?=ab)(?1)(.+?y|(?C1)(?1))",
        r"^(?=ab)(?1)(.+?yz|(?C1)(?1))",
        r"^(?=ab)(?1)((.+?)y|(?C1)(?1))",
    ] {
        let re = Regex::new(pattern.as_bytes(), &CompileOptions::default()).expect("compiles");
        let mut ov = [0usize; 6];
        let mut calls = CountCallouts(0);
        let got = re
            .match_with_callout(
                b"ab\n",
                0,
                &MatchOptions::default(),
                &mut cg_pcre2::MatchState::new(),
                &mut ov,
                Some(&mut calls),
            )
            .map(|o| o.status)
            .map_err(|e| e.code);
        assert_eq!(
            got,
            Err(codes::ERROR_RECURSELOOP),
            "{pattern}: got = {got:?}, wanted = RECURSELOOP"
        );
        assert_eq!(
            calls.0, 2,
            "{pattern} callouts: got = {}, wanted = 2",
            calls.0
        );
    }
}
