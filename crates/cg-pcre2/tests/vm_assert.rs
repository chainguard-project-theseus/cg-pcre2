//! Backreferences, atomic groups and lookaround (#16): hand-built programs
//! through the verifier and the interpreter.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::budget::Budget;
use cg_pcre2::codes;
use cg_pcre2::options;
use cg_pcre2::vm::{
    self, ExecFlags, Input, Inst, Look, LookKind, MatchState, Outcome, Program, VerifiedProgram,
};

use Inst::*;

const A: u32 = b'a' as u32;
const B: u32 = b'b' as u32;
const C: u32 = b'c' as u32;
const D: u32 = b'd' as u32;
const X: u32 = b'x' as u32;

type Caps = Vec<Option<(usize, usize)>>;

fn ok(p: Program<u8>) -> VerifiedProgram<u8> {
    match vm::verify(p) {
        Ok(v) => v,
        Err(e) => panic!("program rejected: {e:?}"),
    }
}

fn prog(insts: Vec<Inst>, captures: u32) -> Program<u8> {
    Program::new(insts, captures)
}

/// A program with `regs` registers.
fn prog_regs(insts: Vec<Inst>, captures: u32, regs: u32) -> Program<u8> {
    let mut p = Program::new(insts, captures);
    p.regs = regs;
    p
}

/// The first attempt, from the left, that does not end in `NoMatch`.
fn search_with(
    p: &VerifiedProgram<u8>,
    subject: &[u8],
    flags: ExecFlags,
    budget: &mut Budget,
) -> (Outcome, Vec<Option<usize>>) {
    let mut state = MatchState::new();
    for at in 0..=subject.len() {
        budget.reset();
        let input = Input {
            subject,
            start_offset: 0,
            at,
            flags,
        };
        let out = vm::exec(p, &input, &mut state, budget, None);
        if out != Outcome::NoMatch {
            return (out, state.slots().to_vec());
        }
    }
    (Outcome::NoMatch, Vec::new())
}

fn search(p: &VerifiedProgram<u8>, subject: &[u8]) -> (Outcome, Vec<Option<usize>>) {
    search_with(p, subject, ExecFlags::default(), &mut Budget::default())
}

fn pairs(slots: &[Option<usize>]) -> Caps {
    slots
        .chunks(2)
        .map(|pair| match pair {
            [Some(s), Some(e)] => Some((*s, *e)),
            _ => None,
        })
        .collect()
}

/// Capture pairs of the first match, or `None`.
fn find_with(p: &VerifiedProgram<u8>, subject: &[u8], flags: ExecFlags) -> Option<Caps> {
    match search_with(p, subject, flags, &mut Budget::default()) {
        (Outcome::Match { .. }, slots) => Some(pairs(&slots)),
        (Outcome::NoMatch, _) => None,
        (other, _) => panic!("unexpected outcome {other:?}"),
    }
}

fn find(p: &VerifiedProgram<u8>, subject: &[u8]) -> Option<Caps> {
    find_with(p, subject, ExecFlags::default())
}

fn span(p: &VerifiedProgram<u8>, subject: &[u8]) -> Option<(usize, usize)> {
    find(p, subject).and_then(|caps| caps.first().copied().flatten())
}

/// The outcome of one attempt at `at`.
fn attempt(p: &VerifiedProgram<u8>, subject: &[u8], at: usize, budget: &mut Budget) -> Outcome {
    let mut state = MatchState::new();
    budget.reset();
    let input = Input {
        subject,
        start_offset: 0,
        at,
        flags: ExecFlags::default(),
    };
    vm::exec(p, &input, &mut state, budget, None)
}

fn look(kind: LookKind, negated: bool, end: u32) -> Inst {
    LookStart {
        look: Look {
            kind,
            negated,
            atomic: true,
        },
        end,
        cond_no: None,
    }
}

fn ahead(negated: bool, end: u32) -> Inst {
    look(LookKind::Ahead, negated, end)
}

fn behind(min: u32, max: u32, negated: bool, end: u32) -> Inst {
    look(LookKind::Behind { min, max }, negated, end)
}

/// `(` .. `)` around `body`, for group `group` with start register `reg`.
fn group(group: u32, reg: u32, body: Vec<Inst>) -> Vec<Inst> {
    let mut v = vec![RegSavePos { reg }];
    v.extend(body);
    v.push(Capture { group, reg });
    v
}

/// A UTF-mode program with literals `"a"` and `"b"` as `Literal(0)` and
/// `Literal(1)`: in UTF mode `Char` decodes multi-unit characters, which is
/// #27's, so these tests match code units instead.
fn utf_prog(insts: Vec<Inst>) -> Program<u8> {
    let mut p = prog(insts, 0);
    p.utf = true;
    p.literals.push(b"a".to_vec());
    p.literals.push(b"b".to_vec());
    p
}

const LIT_A: Inst = Literal(0);
const LIT_B: Inst = Literal(1);

// ---- backreferences ----

/// `(a|b)\1`
fn alt_backref(caseless: bool) -> Program<u8> {
    prog_regs(
        vec![
            RegSavePos { reg: 0 },
            Split {
                first: 2,
                second: 4,
            },
            Char(A),
            Jump(5),
            Char(B),
            Capture { group: 1, reg: 0 },
            Backref { group: 1, caseless },
            Match,
        ],
        1,
        1,
    )
}

#[test]
fn backref_by_number() {
    let p = ok(alt_backref(false));
    assert_eq!(find(&p, b"xbb"), Some(vec![Some((1, 3)), Some((1, 2))]));
    assert_eq!(span(&p, b"abab"), None);
    assert_eq!(span(&p, b"xaa"), Some((1, 3)));
    // The reference runs past the end of the subject.
    assert_eq!(span(&p, b"a"), None);
    // Case matters without the caseless flag.
    assert_eq!(span(&p, b"aA"), None);
}

#[test]
fn backref_caseless_uses_the_tables() {
    let p = ok(alt_backref(true));
    assert_eq!(span(&p, b"aA"), Some((0, 2)));
    assert_eq!(span(&p, b"bB"), Some((0, 2)));
    assert_eq!(span(&p, b"ab"), None);

    // (.)\1 caseless: only letters fold, and only through the tables.
    let any = ok(prog_regs(
        group(1, 0, vec![Any])
            .into_iter()
            .chain([
                Backref {
                    group: 1,
                    caseless: true,
                },
                Match,
            ])
            .collect(),
        1,
        1,
    ));
    assert_eq!(span(&any, b"Zz"), Some((0, 2)));
    assert_eq!(span(&any, b"1!"), None);
    // The default C tables do not fold Latin-1.
    assert_eq!(span(&any, b"\xc9\xe9"), None);
    assert_eq!(span(&any, b"\xe9\xe9"), Some((0, 2)));

    // In UTF mode the reference folds per character through the Unicode
    // caseless sets.
    let mut utf = prog_regs(
        group(1, 0, vec![Any])
            .into_iter()
            .chain([
                Backref {
                    group: 1,
                    caseless: true,
                },
                Match,
            ])
            .collect(),
        1,
        1,
    );
    utf.utf = true;
    let utf = ok(utf);
    assert_eq!(span(&utf, b"\xc3\xa9aA"), Some((2, 4)));
    assert_eq!(span(&utf, b"x\xc3\xa9\xc3\xa9"), Some((1, 5)));
    // U+00C9 then U+00E9.
    assert_eq!(span(&utf, b"\xc3\x89\xc3\xa9"), Some((0, 4)));
    // K, then the Kelvin sign U+212A (one byte against three).
    assert_eq!(span(&utf, b"K\xe2\x84\xaa"), Some((0, 4)));
}

#[test]
fn backref_unset_group() {
    // (?:(a)|b)\1
    let mut p = prog_regs(
        vec![
            Split {
                first: 1,
                second: 5,
            },
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            Jump(6),
            Char(B),
            Backref {
                group: 1,
                caseless: false,
            },
            Match,
        ],
        1,
        1,
    );
    let plain = ok(p.clone());
    assert_eq!(span(&plain, b"b"), None);
    assert_eq!(span(&plain, b"aa"), Some((0, 2)));
    // PCRE2_MATCH_UNSET_BACKREF: an unset group matches the empty string.
    p.compile_options = options::MATCH_UNSET_BACKREF;
    let unset = ok(p);
    assert_eq!(find(&unset, b"b"), Some(vec![Some((0, 1)), None]));
    assert_eq!(span(&unset, b"aa"), Some((0, 2)));
}

#[test]
fn backref_inside_its_group_sees_the_previous_iteration() {
    // (a|b\1)(a|b\1), both copies capturing group 1: ^(a|b\1)+ unrolled.
    let one = |base: u32| {
        vec![
            RegSavePos { reg: 0 },
            Split {
                first: base + 2,
                second: base + 4,
            },
            Char(A),
            Jump(base + 6),
            Char(B),
            Backref {
                group: 1,
                caseless: false,
            },
            Capture { group: 1, reg: 0 },
        ]
    };
    let mut insts = one(0);
    insts.extend(one(7));
    insts.extend([Assert(vm::Anchor::SubjectEnd), Match]);
    let p = ok(prog_regs(insts, 1, 1));
    assert_eq!(find(&p, b"aba"), Some(vec![Some((0, 3)), Some((1, 3))]));
    assert_eq!(span(&p, b"abb"), None);
}

/// `(?:(a)|(b)c)\k<n>` with group list `[1, 2]`.
fn dup_name_backref() -> Program<u8> {
    let mut p = prog_regs(
        vec![
            Split {
                first: 1,
                second: 5,
            },
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            Jump(9),
            RegSavePos { reg: 0 },
            Char(B),
            Capture { group: 2, reg: 0 },
            Char(C),
            BackrefList {
                list: 0,
                caseless: false,
            },
            Match,
        ],
        2,
        1,
    );
    p.lists.push(vec![1, 2]);
    p
}

#[test]
fn backref_to_a_duplicate_name_uses_the_first_set_group() {
    let p = ok(dup_name_backref());
    assert_eq!(
        find(&p, b"aa"),
        Some(vec![Some((0, 2)), Some((0, 1)), None])
    );
    assert_eq!(
        find(&p, b"bcb"),
        Some(vec![Some((0, 3)), None, Some((0, 1))])
    );
    assert_eq!(span(&p, b"bca"), None);

    // Both set: the first in the list wins. (a)(b)\k<n> with list [2, 1]
    // refers to group 2.
    let mut both = prog_regs(
        group(1, 0, vec![Char(A)])
            .into_iter()
            .chain(group(2, 0, vec![Char(B)]))
            .chain([
                BackrefList {
                    list: 0,
                    caseless: false,
                },
                Match,
            ])
            .collect(),
        2,
        1,
    );
    both.lists.push(vec![2, 1]);
    let both = ok(both);
    assert_eq!(span(&both, b"abb"), Some((0, 3)));
    assert_eq!(span(&both, b"aba"), None);

    // None set: like an unset group.
    let mut none = prog(
        vec![
            BackrefList {
                list: 0,
                caseless: false,
            },
            Char(A),
            Match,
        ],
        2,
    );
    none.lists.push(vec![1, 2]);
    assert_eq!(span(&ok(none.clone()), b"a"), None);
    none.compile_options = options::MATCH_UNSET_BACKREF;
    assert_eq!(span(&ok(none), b"a"), Some((0, 1)));
}

// ---- atomic groups ----

/// `(?>ab|a)b` (atomic) or `(?:ab|a)b`.
fn ab_or_a_then_b(atomic: bool) -> VerifiedProgram<u8> {
    let (open, close) = if atomic {
        (AtomicStart, AtomicEnd)
    } else {
        (Jump(1), Jump(7))
    };
    ok(prog(
        vec![
            open,
            Split {
                first: 2,
                second: 5,
            },
            Char(A),
            Char(B),
            Jump(6),
            Char(A),
            close,
            Char(B),
            Match,
        ],
        0,
    ))
}

#[test]
fn atomic_group_discards_its_choices() {
    let plain = ab_or_a_then_b(false);
    assert_eq!(span(&plain, b"ab"), Some((0, 2)));
    let atomic = ab_or_a_then_b(true);
    assert_eq!(span(&atomic, b"ab"), None);
    assert_eq!(span(&atomic, b"abb"), Some((0, 3)));
}

#[test]
fn possessive_star() {
    // a*+a: the loop gives nothing back.
    let p = ok(prog(
        vec![
            AtomicStart,
            Split {
                first: 2,
                second: 4,
            },
            Char(A),
            Jump(1),
            AtomicEnd,
            Char(A),
            Match,
        ],
        0,
    ));
    assert_eq!(span(&p, b"aaa"), None);
    assert_eq!(span(&p, b"aab"), None);
    // b?+ followed by something else still matches.
    let q = ok(prog(
        vec![
            AtomicStart,
            Split {
                first: 2,
                second: 3,
            },
            Char(B),
            AtomicEnd,
            Char(A),
            Match,
        ],
        0,
    ));
    assert_eq!(span(&q, b"ba"), Some((0, 2)));
    assert_eq!(span(&q, b"a"), Some((0, 1)));
}

#[test]
fn captures_set_inside_an_atomic_group_survive() {
    // (?>(a)|(b))c
    let p = ok(prog_regs(
        vec![
            AtomicStart,
            Split {
                first: 2,
                second: 6,
            },
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            Jump(9),
            RegSavePos { reg: 0 },
            Char(B),
            Capture { group: 2, reg: 0 },
            AtomicEnd,
            Char(C),
            Match,
        ],
        2,
        1,
    ));
    assert_eq!(
        find(&p, b"xbc"),
        Some(vec![Some((1, 3)), None, Some((1, 2))])
    );
    // Backtracking past the group still undoes its captures: (?>(a))b|ac
    let q = ok(prog_regs(
        vec![
            Split {
                first: 1,
                second: 8,
            },
            AtomicStart,
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            AtomicEnd,
            Char(B),
            Match,
            Char(A),
            Char(C),
            Match,
        ],
        1,
        1,
    ));
    assert_eq!(find(&q, b"ac"), Some(vec![Some((0, 2)), None]));
}

#[test]
fn nested_atomic_groups() {
    // (?>a(?>b|bc)d|abce): the inner group commits to "b", so "abcd" can
    // only match through the second branch, which needs "e".
    let p = ok(prog(
        vec![
            AtomicStart,
            Split {
                first: 2,
                second: 12,
            },
            Char(A),
            AtomicStart,
            Split {
                first: 5,
                second: 7,
            },
            Char(B),
            Jump(9),
            Char(B),
            Char(C),
            AtomicEnd,
            Char(D),
            Jump(16),
            Char(A),
            Char(B),
            Char(C),
            Char(u32::from(b'e')),
            AtomicEnd,
            Match,
        ],
        0,
    ));
    assert_eq!(span(&p, b"abcd"), None);
    assert_eq!(span(&p, b"abce"), Some((0, 4)));
    assert_eq!(span(&p, b"abd"), Some((0, 3)));
}

// ---- lookahead ----

#[test]
fn positive_lookahead() {
    // a(?=b)
    let p = ok(prog(
        vec![Char(A), ahead(false, 3), Char(B), LookEnd, Match],
        0,
    ));
    assert_eq!(span(&p, b"acab"), Some((2, 3)));
    assert_eq!(span(&p, b"a"), None);
    // (?=(a))a: the capture survives the assertion.
    let mut insts = vec![ahead(false, 4)];
    insts.extend(group(1, 0, vec![Char(A)]));
    insts.extend([LookEnd, Char(A), Match]);
    let q = ok(prog_regs(insts, 1, 1));
    assert_eq!(find(&q, b"a"), Some(vec![Some((0, 1)), Some((0, 1))]));
}

#[test]
fn negative_lookahead() {
    // a(?!b)
    let p = ok(prog(
        vec![Char(A), ahead(true, 3), Char(B), LookEnd, Match],
        0,
    ));
    assert_eq!(span(&p, b"abac"), Some((2, 3)));
    assert_eq!(span(&p, b"a"), Some((0, 1)));
    assert_eq!(span(&p, b"ab"), None);
}

#[test]
fn captures_inside_a_negative_assertion_are_discarded() {
    // (?:(?!(a)\Kb)|a) on "ab": the body matches (setting group 1 and the
    // start), the assertion is false, and the other branch matches with
    // neither change visible.
    let p = ok(prog_regs(
        vec![
            Split {
                first: 1,
                second: 9,
            },
            ahead(true, 7),
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            SetStart,
            Char(B),
            LookEnd,
            Match,
            Char(A),
            Match,
        ],
        1,
        1,
    ));
    let (out, slots) = search(&p, b"ab");
    assert_eq!(out, Outcome::Match { start: 0, end: 1 });
    assert_eq!(pairs(&slots), vec![Some((0, 1)), None]);
    // When the body fails, the assertion holds and nothing it did shows.
    let (out, slots) = search(&p, b"ac");
    assert_eq!(out, Outcome::Match { start: 0, end: 0 });
    assert_eq!(pairs(&slots), vec![Some((0, 0)), None]);
}

#[test]
fn backk_in_a_positive_assertion_is_kept() {
    // (?=ab\K) with PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK: the reported start
    // ends up after the end.
    let mut p = prog(
        vec![ahead(false, 4), Char(A), Char(B), SetStart, LookEnd, Match],
        0,
    );
    p.extra_options = options::EXTRA_ALLOW_LOOKAROUND_BSK;
    let p = ok(p);
    assert_eq!(search(&p, b"ab").0, Outcome::Match { start: 2, end: 0 });
}

#[test]
fn lookahead_body_backtracks_inside_until_it_matches() {
    // (?=a*b)
    let p = ok(prog(
        vec![
            ahead(false, 5),
            Split {
                first: 2,
                second: 4,
            },
            Char(A),
            Jump(1),
            Char(B),
            LookEnd,
            Match,
        ],
        0,
    ));
    assert_eq!(span(&p, b"aab"), Some((0, 0)));
    assert_eq!(span(&p, b"aac"), None);
}

// ---- lookbehind ----

#[test]
fn fixed_lookbehind() {
    // (?<=ab)c
    let p = ok(prog(
        vec![
            behind(2, 2, false, 3),
            Char(A),
            Char(B),
            LookEnd,
            Char(C),
            Match,
        ],
        0,
    ));
    assert_eq!(span(&p, b"abc"), Some((2, 3)));
    assert_eq!(span(&p, b"xbc"), None);
    // At the start of the subject there is nothing to look at.
    assert_eq!(span(&p, b"c"), None);
    assert_eq!(span(&p, b"bc"), None);

    // (?<!ab)c
    let n = ok(prog(
        vec![
            behind(2, 2, true, 3),
            Char(A),
            Char(B),
            LookEnd,
            Char(C),
            Match,
        ],
        0,
    ));
    assert_eq!(span(&n, b"c"), Some((0, 1)));
    assert_eq!(span(&n, b"bc"), Some((1, 2)));
    assert_eq!(span(&n, b"abc"), None);
    assert_eq!(span(&n, b"abcxc"), Some((4, 5)));
}

#[test]
fn lookbehind_looks_before_the_start_offset() {
    let p = ok(prog(
        vec![behind(1, 1, false, 2), Char(A), LookEnd, Char(B), Match],
        0,
    ));
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    let input = Input::new(&b"ab"[..], 1);
    assert_eq!(
        vm::exec(&p, &input, &mut state, &mut budget, None),
        Outcome::Match { start: 1, end: 2 }
    );
}

#[test]
fn lookbehind_in_utf_mode_steps_back_whole_characters() {
    // (?<=\x{e9})b: one character, two units.
    let p = ok(utf_prog(vec![
        behind(1, 1, false, 2),
        Any,
        LookEnd,
        LIT_B,
        Match,
    ]));
    assert_eq!(span(&p, b"\xc3\xa9b"), Some((2, 3)));
    assert_eq!(span(&p, b"\xe2\x82\xacb"), Some((3, 4)));
    assert_eq!(span(&p, b"b"), None);
    // Two characters back from "b" is before the start.
    let two = ok(utf_prog(vec![
        behind(2, 2, false, 3),
        Any,
        Any,
        LookEnd,
        LIT_B,
        Match,
    ]));
    assert_eq!(span(&two, b"\xc3\xa9b"), None);
    assert_eq!(span(&two, b"a\xc3\xa9b"), Some((3, 4)));
}

/// `(?<=(x?a))b` with lengths 1..=2.
fn var_lookbehind() -> VerifiedProgram<u8> {
    ok(prog_regs(
        vec![
            behind(1, 2, false, 7),
            RegSavePos { reg: 0 },
            Split {
                first: 3,
                second: 4,
            },
            Char(X),
            Char(A),
            Capture { group: 1, reg: 0 },
            Jump(7),
            LookEnd,
            Char(B),
            Match,
        ],
        1,
        1,
    ))
}

#[test]
fn variable_lookbehind_tries_longest_first() {
    let p = var_lookbehind();
    assert_eq!(find(&p, b"xab"), Some(vec![Some((2, 3)), Some((0, 2))]));
    assert_eq!(find(&p, b"yab"), Some(vec![Some((2, 3)), Some((1, 2))]));
    // Only one character before "b": the longest length is skipped.
    assert_eq!(find(&p, b"ab"), Some(vec![Some((1, 2)), Some((0, 1))]));
    assert_eq!(span(&p, b"b"), None);
    assert_eq!(span(&p, b"xb"), None);
}

#[test]
fn variable_lookbehind_body_must_end_at_the_current_position() {
    // (?<=a) written with lengths 1..=3: a longer start would match "a"
    // and stop short of the current position, which does not count.
    let p = ok(prog(
        vec![behind(1, 3, false, 2), Char(A), LookEnd, Char(B), Match],
        0,
    ));
    assert_eq!(span(&p, b"aacb"), None);
    assert_eq!(span(&p, b"aaab"), Some((3, 4)));
    // Negative, lengths 0..=2, body a?: the empty length always matches,
    // so the assertion never holds.
    let n = ok(prog(
        vec![
            behind(0, 2, true, 4),
            Split {
                first: 2,
                second: 3,
            },
            Char(A),
            Jump(4),
            LookEnd,
            Char(B),
            Match,
        ],
        0,
    ));
    assert_eq!(span(&n, b"b"), None);
    assert_eq!(span(&n, b"cb"), None);
}

#[test]
fn variable_lookbehind_in_utf_mode() {
    // (?<=\x{e9}|a\x{e9}) as lengths 1..=2 over Any: two characters back
    // over a two-unit and a one-unit character.
    let mut p = utf_prog(vec![
        behind(1, 2, false, 5),
        Split {
            first: 2,
            second: 3,
        },
        LIT_A,
        Literal(2),
        Jump(5),
        LookEnd,
        LIT_B,
        Match,
    ]);
    p.literals.push(b"\xc3\xa9".to_vec());
    let p = ok(p);
    assert_eq!(span(&p, b"a\xc3\xa9b"), Some((3, 4)));
    assert_eq!(span(&p, b"x\xc3\xa9b"), Some((3, 4)));
    assert_eq!(span(&p, b"\xc3\xa9b"), Some((2, 3)));
    assert_eq!(span(&p, b"xab"), None);
}

// ---- non-atomic assertions ----

/// `(*napla:(ab|a))\1bc` (or the atomic `(?=(ab|a))\1bc`).
fn napla(atomic: bool) -> VerifiedProgram<u8> {
    ok(prog_regs(
        vec![
            LookStart {
                look: Look {
                    kind: LookKind::Ahead,
                    negated: false,
                    atomic,
                },
                end: 8,
                cond_no: None,
            },
            RegSavePos { reg: 0 },
            Split {
                first: 3,
                second: 6,
            },
            Char(A),
            Char(B),
            Jump(7),
            Char(A),
            Capture { group: 1, reg: 0 },
            LookEnd,
            Backref {
                group: 1,
                caseless: false,
            },
            Char(B),
            Char(C),
            Match,
        ],
        1,
        1,
    ))
}

#[test]
fn non_atomic_assertion_can_be_backtracked_into() {
    assert_eq!(
        find(&napla(false), b"abc"),
        Some(vec![Some((0, 3)), Some((0, 1))])
    );
    assert_eq!(find(&napla(true), b"abc"), None);
    assert_eq!(
        find(&napla(true), b"abbc"),
        Some(vec![Some((0, 4)), Some((0, 2))])
    );
}

#[test]
fn non_atomic_lookbehind_retries_shorter_lengths() {
    // (*naplb:(x?a))b\1\z: the longest body is tried first; when what
    // follows fails, matching backtracks into the assertion.
    let p = ok(prog_regs(
        vec![
            LookStart {
                look: Look {
                    kind: LookKind::Behind { min: 1, max: 2 },
                    negated: false,
                    atomic: false,
                },
                end: 7,
                cond_no: None,
            },
            RegSavePos { reg: 0 },
            Split {
                first: 3,
                second: 4,
            },
            Char(X),
            Char(A),
            Capture { group: 1, reg: 0 },
            Jump(7),
            LookEnd,
            Char(B),
            Backref {
                group: 1,
                caseless: false,
            },
            Assert(vm::Anchor::SubjectEnd),
            Match,
        ],
        1,
        1,
    ));
    assert_eq!(find(&p, b"xabxa"), Some(vec![Some((2, 5)), Some((0, 2))]));
    // "xa" is tried first, \1 fails, then the shorter "a" succeeds.
    assert_eq!(find(&p, b"xaba"), Some(vec![Some((2, 4)), Some((1, 2))]));
}

#[test]
fn nested_non_atomic_assertions() {
    // (?=(*napla:(a|ab))\1c)..: the outer atomic lookahead ends while the
    // inner one still holds choices; the scan skips the closed one.
    let p = ok(prog_regs(
        vec![
            ahead(false, 13),
            LookStart {
                look: Look {
                    kind: LookKind::Ahead,
                    negated: false,
                    atomic: false,
                },
                end: 9,
                cond_no: None,
            },
            RegSavePos { reg: 0 },
            Split {
                first: 4,
                second: 6,
            },
            Char(A),
            Jump(8),
            Char(A),
            Char(B),
            Capture { group: 1, reg: 0 },
            LookEnd,
            Backref {
                group: 1,
                caseless: false,
            },
            Char(C),
            Jump(13),
            LookEnd,
            AnyUnit,
            Match,
        ],
        1,
        1,
    ));
    assert_eq!(find(&p, b"abc"), Some(vec![Some((0, 1)), Some((0, 2))]));
    assert_eq!(find(&p, b"ac"), Some(vec![Some((0, 1)), Some((0, 1))]));
}

// ---- assertion conditions ----

/// `(?(?=a)ab|cd)`, or `(?(?!a)cd|ab)` when `negated`.
fn condition(negated: bool) -> VerifiedProgram<u8> {
    let (yes, no) = if negated {
        ([C, D], [A, B])
    } else {
        ([A, B], [C, D])
    };
    ok(prog(
        vec![
            LookStart {
                look: Look {
                    kind: LookKind::Ahead,
                    negated,
                    atomic: true,
                },
                end: 2,
                cond_no: Some(6),
            },
            Char(A),
            LookEnd,
            Char(yes[0]),
            Char(yes[1]),
            Jump(8),
            Char(no[0]),
            Char(no[1]),
            Match,
        ],
        0,
    ))
}

#[test]
fn assertion_conditions() {
    for negated in [false, true] {
        let p = condition(negated);
        assert_eq!(span(&p, b"ab"), Some((0, 2)), "negated={negated}");
        assert_eq!(span(&p, b"cd"), Some((0, 2)), "negated={negated}");
        assert_eq!(span(&p, b"ad"), None, "negated={negated}");
        assert_eq!(span(&p, b"cb"), None, "negated={negated}");
    }
}

#[test]
fn false_negative_condition_keeps_its_captures_but_not_backk() {
    // (?(?!(a)\K)x|ab): the body matches, so the condition is false. As
    // upstream, the "no" branch sees group 1 but not the moved start.
    let p = ok(prog_regs(
        vec![
            LookStart {
                look: Look {
                    kind: LookKind::Ahead,
                    negated: true,
                    atomic: true,
                },
                end: 5,
                cond_no: Some(8),
            },
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            SetStart,
            LookEnd,
            Char(X),
            Jump(10),
            Char(A),
            Char(B),
            Match,
        ],
        1,
        1,
    ));
    let (out, slots) = search(&p, b"ab");
    assert_eq!(out, Outcome::Match { start: 0, end: 2 });
    assert_eq!(pairs(&slots), vec![Some((0, 2)), Some((0, 1))]);
}

#[test]
fn lookbehind_condition_at_subject_start_takes_the_no_branch() {
    // (?(?<=a)b|c)
    let p = ok(prog(
        vec![
            LookStart {
                look: Look {
                    kind: LookKind::Behind { min: 1, max: 1 },
                    negated: false,
                    atomic: true,
                },
                end: 2,
                cond_no: Some(5),
            },
            Char(A),
            LookEnd,
            Char(B),
            Jump(6),
            Char(C),
            Match,
        ],
        0,
    ));
    assert_eq!(span(&p, b"c"), Some((0, 1)));
    assert_eq!(span(&p, b"b"), None);
    assert_eq!(span(&p, b"ab"), Some((1, 2)));
}

// ---- (*scan_substring:) ----

/// `(ab)` then `(*scs:(1)` body `)` then `tail`.
fn scs(body: Vec<Inst>, tail: Vec<Inst>) -> VerifiedProgram<u8> {
    let mut insts = group(1, 0, vec![Char(A), Char(B)]);
    let start = u32::try_from(insts.len()).expect("small");
    let end = start + 1 + u32::try_from(body.len()).expect("small");
    insts.push(look(LookKind::ScanSubstring { list: 0 }, false, end));
    insts.extend(body);
    insts.push(LookEnd);
    insts.extend(tail);
    insts.push(Match);
    let mut p = prog_regs(insts, 1, 1);
    p.lists.push(vec![1]);
    ok(p)
}

#[test]
fn scan_substring_narrows_the_subject() {
    // (ab)(*scs:(1)ab\z)c: \z holds at the end of the group, and "c" after
    // the assertion sees the whole subject again.
    let p = scs(
        vec![Char(A), Char(B), Assert(vm::Anchor::SubjectEnd)],
        vec![Char(C)],
    );
    assert_eq!(span(&p, b"abc"), Some((0, 3)));
    // The body cannot read past the end of the group.
    let q = scs(vec![Char(A), Char(B), Char(C)], vec![]);
    assert_eq!(span(&q, b"abc"), None);
    // The body starts at the start of the group, not the current position.
    let r = scs(vec![Char(A)], vec![Char(C)]);
    assert_eq!(span(&r, b"abc"), Some((0, 3)));
}

#[test]
fn scan_substring_clears_noteol() {
    let p = scs(
        vec![
            Char(A),
            Char(B),
            Assert(vm::Anchor::Dollar { endonly: false }),
        ],
        vec![],
    );
    let flags = ExecFlags {
        noteol: true,
        ..ExecFlags::default()
    };
    assert_eq!(
        find_with(&p, b"abc", flags).and_then(|c| c[0]),
        Some((0, 2))
    );
    // ... and, as upstream's `OP_KET`, leaves it cleared after a body that
    // ended normally: $ after the assertion holds at the end (#153).
    let q = scs(
        vec![],
        vec![Any, Assert(vm::Anchor::Dollar { endonly: false })],
    );
    assert_eq!(
        find_with(&q, b"abc", flags).and_then(|c| c[0]),
        Some((0, 3))
    );
    assert_eq!(
        find_with(&q, b"abc", ExecFlags::default()).and_then(|c| c[0]),
        Some((0, 3))
    );
}

/// The matched span of `pattern` (compiled with `options`) in `subject`
/// under match options `opts`.
fn regex_span(pattern: &str, options: u32, opts: u32, subject: &[u8]) -> Option<(usize, usize)> {
    use cg_pcre2::{CompileOptions, MatchOptions, MatchStatus, Regex};
    let re =
        Regex::new(pattern.as_bytes(), &CompileOptions::with_options(options)).expect("compiles");
    let pairs = usize::try_from(re.capture_count()).expect("fits") + 1;
    let mut ov = vec![0usize; 2 * pairs];
    let out = re
        .match_at(
            subject,
            0,
            &MatchOptions::with_options(opts),
            &mut cg_pcre2::MatchState::new(),
            &mut ov,
        )
        .expect("no error");
    (out.status == MatchStatus::Matched).then(|| (ov[0], ov[1]))
}

// #153: PCRE2 10.49 clears NOTEOL when a (*scan_substring:) body starts
// and puts it back only when the body fails or ends with (*ACCEPT), so it
// stays cleared after a body that matched until backtracking passes back
// over the assertion.
#[test]
fn noteol_stays_cleared_after_scan_substring() {
    let noteol = options::NOTEOL;
    // The issue's example: upstream matches "abc".
    assert_eq!(
        regex_span("^(ab)(*scs:(1)ab)c$", 0, noteol, b"abc"),
        Some((0, 3))
    );
    assert_eq!(
        regex_span("^(ab)(*scs:(1)ab)c$", 0, 0, b"abc"),
        Some((0, 3))
    );
    // Backtracking back over the assertion puts NOTEOL back: the second
    // alternative's $ fails.
    let p = "^(ab)(?:(*scs:(1)ab)d|c)$";
    assert_eq!(regex_span(p, 0, noteol, b"abc"), None);
    assert_eq!(regex_span(p, 0, 0, b"abc"), Some((0, 3)));
    // (*ACCEPT) puts it back when the body ends.
    let p = "^(ab)(*scs:(1)a(*ACCEPT))c$";
    assert_eq!(regex_span(p, 0, noteol, b"abc"), None);
    assert_eq!(regex_span(p, 0, 0, b"abc"), Some((0, 3)));
    // A body that failed restores it too.
    assert_eq!(
        regex_span("^(ab)(?:(*scs:(1)x)|c)$", 0, noteol, b"abc"),
        None
    );
}

// #153: in a PCRE2_MATCH_INVALID_UTF fragment that ends before the true
// end, \z and $ still look at the true end after a scan-substring
// assertion cleared NOTEOL.
#[test]
fn scan_substring_keeps_the_true_end_of_a_fragment() {
    let invalid = options::MATCH_INVALID_UTF;
    for p in [
        "(ab)(*scs:(1)ab)c\\z",
        "(ab)(*scs:(1)ab)c$",
        "(ab)(*scs:(1)ab)c\\Z",
    ] {
        assert_eq!(regex_span(p, invalid, 0, b"abc\xff"), None, "{p}");
        assert_eq!(regex_span(p, invalid, 0, b"abc"), Some((0, 3)), "{p}");
    }
}

#[test]
fn scan_substring_restores_the_subject_when_the_body_fails() {
    // (ab)(?:(*scs:(1)x)|c)
    let mut insts = group(1, 0, vec![Char(A), Char(B)]);
    insts.extend([
        Split {
            first: 5,
            second: 9,
        },
        look(LookKind::ScanSubstring { list: 0 }, false, 7),
        Char(X),
        LookEnd,
        Match,
        Char(C),
        Match,
    ]);
    let mut p = prog_regs(insts, 1, 1);
    p.lists.push(vec![1]);
    let p = ok(p);
    assert_eq!(span(&p, b"abc"), Some((0, 3)));
}

#[test]
fn scan_substring_of_an_unset_group_is_false() {
    // (?:(a)|b)(*scs:(1))c
    let mut p = prog_regs(
        vec![
            Split {
                first: 1,
                second: 5,
            },
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            Jump(6),
            Char(B),
            look(LookKind::ScanSubstring { list: 0 }, false, 7),
            LookEnd,
            Char(C),
            Match,
        ],
        1,
        1,
    );
    p.lists.push(vec![1]);
    let p = ok(p);
    assert_eq!(span(&p, b"bc"), None);
    assert_eq!(span(&p, b"ac"), Some((0, 2)));
}

#[test]
fn lookbehind_inside_scan_substring_sees_before_the_group() {
    // x(ab)(*scs:(1)(?<=x)a)
    let mut insts = vec![Char(X)];
    insts.extend(group(1, 0, vec![Char(A), Char(B)]));
    insts.extend([
        look(LookKind::ScanSubstring { list: 0 }, false, 10),
        behind(1, 1, false, 8),
        Char(X),
        LookEnd,
        Char(A),
        LookEnd,
        Match,
    ]);
    let mut p = prog_regs(insts, 1, 1);
    p.lists.push(vec![1]);
    let p = ok(p);
    assert_eq!(span(&p, b"xab"), Some((0, 3)));
}

// ---- boundaries, invalid UTF and limits ----

#[test]
fn lookbehind_never_reads_outside_the_subject() {
    // Every lookbehind shape over every short subject of interesting
    // units, in UTF mode, at every position: a result, never an error.
    let units = [0x80u8, 0xbf, 0xc3, 0xe2, b'a'];
    let mut subjects: Vec<Vec<u8>> = vec![Vec::new()];
    for len in 1..=3 {
        let mut next = Vec::new();
        for s in subjects.iter().filter(|s| s.len() == len - 1) {
            for &u in &units {
                let mut t = s.clone();
                t.push(u);
                next.push(t);
            }
        }
        subjects.extend(next);
    }
    let bodies: Vec<Vec<Inst>> = vec![
        vec![Any],
        vec![Any, Any],
        vec![AnyUnit, AnyUnit, AnyUnit],
        vec![LIT_A],
        // A miscompiled body, longer than the lengths claim.
        vec![Any, Any, Any, Any],
        vec![],
    ];
    for (min, max) in [
        (0, 0),
        (1, 1),
        (2, 2),
        (0, 3),
        (1, 4),
        (3, 3),
        (0, u32::MAX),
    ] {
        for body in &bodies {
            for negated in [false, true] {
                let end = 1 + u32::try_from(body.len()).expect("small");
                let mut insts = vec![behind(min, max, negated, end)];
                insts.extend(body.iter().copied());
                insts.extend([LookEnd, Match]);
                let p = ok(utf_prog(insts));
                for s in &subjects {
                    for at in 0..=s.len() {
                        let out = attempt(&p, s, at, &mut Budget::default());
                        assert!(
                            matches!(out, Outcome::Match { .. } | Outcome::NoMatch),
                            "{min}..={max} {body:?} {negated} {s:x?} @{at}: {out:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn lookbehind_at_both_ends_with_invalid_utf() {
    // Leading continuation units: one step back stops at offset 0.
    let p = ok(utf_prog(vec![
        behind(1, 1, false, 2),
        Any,
        LookEnd,
        LIT_B,
        Match,
    ]));
    assert_eq!(span(&p, b"\x80\x80b"), Some((2, 3)));
    // Two characters back do not exist there.
    let two = ok(utf_prog(vec![
        behind(2, 2, true, 3),
        Any,
        Any,
        LookEnd,
        LIT_B,
        Match,
    ]));
    assert_eq!(span(&two, b"\x80\x80b"), Some((2, 3)));
    // A truncated character at the end of the subject.
    let end = ok(utf_prog(vec![
        behind(1, 1, false, 2),
        Any,
        LookEnd,
        Assert(vm::Anchor::SubjectEnd),
        Match,
    ]));
    assert_eq!(span(&end, b"a\xe2\x82"), Some((3, 3)));
    // A lookbehind body that would run past the end of the subject. A
    // fixed-length body is not checked to end where it started (#408), so
    // from offset 1 it steps back to 0 and runs to the end; from later
    // offsets it runs out of subject.
    let long = ok(utf_prog(vec![
        behind(1, 1, false, 4),
        Any,
        Any,
        Any,
        LookEnd,
        Match,
    ]));
    assert_eq!(span(&long, b"ab\xc3"), Some((1, 1)));
}

#[test]
fn variable_lookbehind_retries_are_charged() {
    // (?<=(*FAIL)) with lengths 0..=u32::MAX: one charge per length.
    let p = ok(prog(
        vec![behind(0, u32::MAX, false, 2), Fail, LookEnd, Match],
        0,
    ));
    let subject = vec![b'a'; 1000];
    let mut tight = Budget::new(500, 10_000, 10_000);
    assert_eq!(
        attempt(&p, &subject, 1000, &mut tight),
        Outcome::Error(codes::ERROR_MATCHLIMIT)
    );
    assert_eq!(
        attempt(&p, &subject, 1000, &mut Budget::default()),
        Outcome::NoMatch
    );
}

#[test]
fn ending_a_non_atomic_body_does_not_rescan_it() {
    // (*napla:a*)b over many a's: every backtrack into the body ends at
    // LookEnd again, which finds the open frame without walking the
    // body's frames (#288), so each iteration costs a constant number of
    // match calls, as upstream's `OP_ASSERT_NA` does.
    let make = |atomic: bool| {
        ok(prog(
            vec![
                LookStart {
                    look: Look {
                        kind: LookKind::Ahead,
                        negated: false,
                        atomic,
                    },
                    end: 4,
                    cond_no: None,
                },
                Split {
                    first: 2,
                    second: 4,
                },
                Char(A),
                Jump(1),
                LookEnd,
                Char(B),
                Match,
            ],
            0,
        ))
    };
    let subject = vec![b'a'; 2000];
    let mut budget = Budget::new(100_000, 1_000_000, 1_000_000);
    assert_eq!(
        attempt(&make(true), &subject, 0, &mut budget),
        Outcome::NoMatch
    );
    let mut budget = Budget::new(100_000, 1_000_000, 1_000_000);
    assert_eq!(
        attempt(&make(false), &subject, 0, &mut budget),
        Outcome::NoMatch
    );
    let calls = budget.match_calls();
    assert!((2000..=3 * 2000 + 10).contains(&calls), "{calls}");
    // Negative: the limit still trips, at one call per iteration.
    let mut budget = Budget::new(1000, 1_000_000, 1_000_000);
    assert_eq!(
        attempt(&make(false), &subject, 0, &mut budget),
        Outcome::Error(codes::ERROR_MATCHLIMIT)
    );
}

#[test]
fn malformed_programs_are_internal_errors() {
    // A jump into an assertion body reaches LookEnd with nothing open.
    let p = ok(prog(
        vec![Jump(2), ahead(false, 3), Char(A), LookEnd, Match],
        0,
    ));
    assert_eq!(
        attempt(&p, b"a", 0, &mut Budget::default()),
        Outcome::Error(codes::ERROR_INTERNAL)
    );
    // The same for an atomic group.
    let q = ok(prog(vec![Jump(2), AtomicStart, AtomicEnd, Match], 0));
    assert_eq!(
        attempt(&q, b"", 0, &mut Budget::default()),
        Outcome::Error(codes::ERROR_INTERNAL)
    );
}

#[test]
fn deep_assertion_nesting_uses_the_heap_stack() {
    // 10,000 nested lookaheads: frames on the budgeted stack, no native
    // recursion.
    let n = 10_000u32;
    let mut insts = Vec::new();
    for i in 0..n {
        insts.push(ahead(false, 2 * n - i));
    }
    insts.push(Char(A));
    for _ in 0..n {
        insts.push(LookEnd);
    }
    insts.push(Match);
    let p = ok(prog(insts, 0));
    assert_eq!(span(&p, b"a"), Some((0, 0)));
    let mut shallow = Budget::new(10_000_000, 100, 10_000_000);
    assert_eq!(
        attempt(&p, b"a", 0, &mut shallow),
        Outcome::Error(codes::ERROR_DEPTHLIMIT)
    );
}

// #114: a caseless backreference under an inline (?r) uses caseless
// restrict even when the pattern does not (testinput5 2311), and the
// compiler only emits the `Caseless` forms when the options differ.
#[test]
fn inline_caseless_restrict_reaches_the_backreference() {
    use cg_pcre2::{CompileOptions, MatchOptions, MatchStatus, Regex};
    let matches = |pattern: &str, extra: u32, subject: &str| {
        let mut co = CompileOptions::with_options(options::UTF | options::CASELESS);
        co.extra_options = extra;
        let re = Regex::new(pattern.as_bytes(), &co).expect("compiles");
        let mut ov = [0usize; 6];
        let mut st = cg_pcre2::MatchState::new();
        let out = re
            .match_at(
                subject.as_bytes(),
                0,
                &MatchOptions::default(),
                &mut st,
                &mut ov,
            )
            .expect("matches");
        out.status == MatchStatus::Matched
    };
    for p in [
        "(.) (?r:\\1)",
        "(.) (?r)\\1",
        "(?J:(?<n>.)|(?<n>x)) (?r:\\k<n>)",
    ] {
        assert!(matches(p, 0, "s S"), "{p}");
        assert!(matches(p, 0, "k K"), "{p}");
        assert!(!matches(p, 0, "s \u{17f}"), "{p}");
        assert!(!matches(p, 0, "k \u{212a}"), "{p}");
    }
    // Without (?r), and with (?-r) under the pattern-level option.
    assert!(matches("(.) \\1", 0, "s \u{17f}"));
    let restrict = options::EXTRA_CASELESS_RESTRICT;
    assert!(!matches("(.) \\1", restrict, "s \u{17f}"));
    assert!(matches("(.) (?-r:\\1)", restrict, "s \u{17f}"));
}

// Negative: the verifier checks the new forms' group and list.
#[test]
fn caseless_backref_forms_are_verified() {
    let bad = prog(vec![BackrefCaseless { group: 2, extra: 0 }, Match], 1);
    assert!(vm::verify(bad).is_err());
    let bad = prog(vec![BackrefListCaseless { list: 0, extra: 0 }, Match], 1);
    assert!(vm::verify(bad).is_err());
    ok(prog(vec![BackrefCaseless { group: 1, extra: 0 }, Match], 1));
}

/// What [`regex_match`] found: the capture pairs and the mark.
type Found = (Caps, Option<String>);

/// Compiles `pattern` with the extra options `extra` and matches `subject`
/// with the match options `opts`: the capture pairs and the mark of a
/// match, `None` for no match, or the error code.
fn regex_match(pattern: &str, extra: u32, opts: u32, subject: &str) -> Result<Option<Found>, i32> {
    use cg_pcre2::{CompileOptions, MatchOptions, MatchStatus, Regex};
    let mut co = CompileOptions::with_options(0);
    co.extra_options = extra;
    let re = Regex::new(pattern.as_bytes(), &co).expect("compiles");
    let pairs_len = usize::try_from(re.capture_count()).expect("fits") + 1;
    let mut ov = vec![0usize; 2 * pairs_len];
    let mut st = cg_pcre2::MatchState::new();
    let out = re
        .match_at(
            subject.as_bytes(),
            0,
            &MatchOptions::with_options(opts),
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
            [s, e] if *s != options::UNSET => Some((*s, *e)),
            _ => None,
        })
        .collect();
    let mark = out
        .mark
        .and_then(|m| re.mark(m))
        .map(|m| String::from_utf8_lossy(m).into_owned());
    Ok(Some((caps, mark)))
}

// #110: a negative condition whose body matched keeps the captures and
// the mark its body set (testinput1 5953, 5990, 6463).
#[test]
fn negative_condition_keeps_captures_and_mark() {
    let caps = |p: &str, s: &str| regex_match(p, 0, 0, s).expect("no error").map(|f| f.0);
    assert_eq!(
        caps("(?(?!(a))b|(a))", "a"),
        Some(vec![Some((0, 1)), Some((0, 1)), Some((0, 1))])
    );
    assert_eq!(
        caps("^(?(?!(a))def|abc)", "abc"),
        Some(vec![Some((0, 3)), Some((0, 1))])
    );
    assert_eq!(
        caps("(?(?!(b))a|b)+k", "ababbalbbadabak"),
        Some(vec![Some((11, 15)), Some((12, 13))])
    );
    let p = "a(?(?!(*:2)b).)";
    assert_eq!(
        regex_match(p, 0, 0, "acb"),
        Ok(Some((vec![Some((0, 2))], None)))
    );
    assert_eq!(
        regex_match(p, 0, 0, "abc"),
        Ok(Some((vec![Some((0, 1))], Some("2".into()))))
    );
    // A standalone negative assertion still discards what its body set.
    assert_eq!(
        caps("(?:(?!(a)b)|x)(a)", "ac"),
        Some(vec![Some((0, 1)), None, Some((0, 1))])
    );
}

// #110: a condition ended by (*ACCEPT) keeps its captures but not its
// mark, and no assertion or condition passes a \K out unless it is a
// standalone assertion that ended normally (upstream copies only the
// captures and, outside conditions, the mark).
#[test]
fn accept_and_backk_out_of_assertions_and_conditions() {
    let bsk = options::EXTRA_ALLOW_LOOKAROUND_BSK;
    let run = |p: &str, extra: u32, s: &str| regex_match(p, extra, 0, s).expect("no error");
    assert_eq!(
        run("^(?(?!(a)(*ACCEPT))def|abc)", 0, "abc"),
        Some((vec![Some((0, 3)), Some((0, 1))], None))
    );
    assert_eq!(
        run("(?(?!(*:X)(a)(*ACCEPT))b|a)", 0, "a"),
        Some((vec![Some((0, 1)), Some((0, 1))], None))
    );
    assert_eq!(
        run("(?(?=(*:X)a(*ACCEPT))a|b)", 0, "a"),
        Some((vec![Some((0, 1))], None))
    );
    assert_eq!(
        run("(?=(*:X)a(*ACCEPT))a", 0, "a"),
        Some((vec![Some((0, 1))], Some("X".into())))
    );
    assert_eq!(
        run("(?(?=a\\K)a|b)", bsk, "a"),
        Some((vec![Some((0, 1))], None))
    );
    assert_eq!(
        run("(?(?!a\\K)b|a)", bsk, "a"),
        Some((vec![Some((0, 1))], None))
    );
    assert_eq!(
        run("(?=a\\K(*ACCEPT))a", bsk, "ab"),
        Some((vec![Some((0, 1))], None))
    );
    assert_eq!(
        run("(?=a\\K)a", bsk, "ab"),
        Some((vec![Some((1, 1))], None))
    );
    assert_eq!(
        run("(*napla:a\\K)a", bsk, "ab"),
        Some((vec![Some((1, 1))], None))
    );
}

// #112: (*scan_substring:) is not atomic (testinput2 6784, 6866).
#[test]
fn scan_substring_backtracks_into_its_body() {
    let caps =
        |p: &str, opts: u32, s: &str| regex_match(p, 0, opts, s).expect("no error").map(|f| f.0);
    assert_eq!(
        caps("([a-z]{2})[a-z](*scs:(1)(.*?))\\2$", 0, "abcab"),
        Some(vec![Some((0, 5)), Some((0, 2)), Some((0, 2))])
    );
    assert_eq!(
        caps(
            "^([a-z]++)#(*scs:(1)a|ab|abc|abcd|abcde|abcdef|(abcdefg))\\2",
            0,
            "abcdefg#abcdefg"
        ),
        Some(vec![Some((0, 15)), Some((0, 7)), Some((0, 7))])
    );
    // Backtracking in scans the group again ($ holds at its end, even
    // under NOTEOL), and leaving again restores the subject's end.
    let p = "^(ab)(*scs:(1)(a|ab$))\\2c$";
    let want = Some(vec![Some((0, 5)), Some((0, 2)), Some((0, 2))]);
    assert_eq!(caps(p, 0, "ababc"), want);
    assert_eq!(
        caps("^(ab)(*scs:(1)(a|ab$))\\2c", options::NOTEOL, "ababc"),
        want
    );
    assert_eq!(caps(p, 0, "ababcd"), None);
}

// #113: a \K reached inside a lookaround through a subroutine call, which
// leaves the start after the end or before the start offset, is
// PCRE2_ERROR_BAD_BACKSLASH_K unless PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK
// (testinput2 6422-6481).
#[test]
fn backk_through_a_call_in_a_lookaround() {
    let bsk = options::EXTRA_ALLOW_LOOKAROUND_BSK;
    let p = "(?(DEFINE)(?<sneaky>b\\K))a(?=(?&sneaky))";
    assert_eq!(
        regex_match(p, 0, 0, "ab"),
        Err(codes::ERROR_BAD_BACKSLASH_K)
    );
    assert_eq!(regex_match(p, 0, 0, "zz"), Ok(None));
    assert_eq!(
        regex_match(p, bsk, 0, "ab"),
        Ok(Some((vec![Some((2, 1))], None)))
    );
    // Reachable but harmless: the start stays within the match.
    let p = "(?=.{5}(?1))\\d*(\\K){0}";
    assert_eq!(
        regex_match(p, 0, 0, "1234567890"),
        Ok(Some((vec![Some((5, 10))], None)))
    );
    assert_eq!(
        regex_match(p, 0, 0, "abcdefgh"),
        Err(codes::ERROR_BAD_BACKSLASH_K)
    );
    assert_eq!(
        regex_match("(?(DEFINE)(?<s>\\K))a(?=(?&s))", 0, 0, "ab"),
        Ok(Some((vec![Some((1, 1))], None)))
    );
}
