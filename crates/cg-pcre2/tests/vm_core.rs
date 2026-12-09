//! Backtracking VM core (#8): hand-built programs through the verifier and
//! the interpreter, the budget's limits, and the default character tables.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::budget::Budget;
use cg_pcre2::codes;
use cg_pcre2::tables::{self, DEFAULT_TABLES, TABLES_LENGTH};
use cg_pcre2::vm::{
    self, Anchor, Class, ExecFlags, Input, Inst, Look, LookKind, MatchState, Newline, Outcome,
    Program, RepeatMode, VerifiedProgram, VerifyReason,
};

use Inst::*;

const A: u32 = b'a' as u32;
const B: u32 = b'b' as u32;
const C: u32 = b'c' as u32;
const D: u32 = b'd' as u32;

fn ok(p: Program<u8>) -> VerifiedProgram<u8> {
    match vm::verify(p) {
        Ok(v) => v,
        Err(e) => panic!("program rejected: {e:?}"),
    }
}

fn prog(insts: Vec<Inst>, captures: u32) -> Program<u8> {
    Program::new(insts, captures)
}

/// A minimal start-position loop (the real one is #19): the first attempt
/// that does not end in `NoMatch`, with its capture slots.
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

/// Capture pairs of the first match, or `None`.
fn find(p: &VerifiedProgram<u8>, subject: &[u8]) -> Option<Vec<Option<(usize, usize)>>> {
    match search(p, subject) {
        (Outcome::Match { .. }, slots) => Some(
            slots
                .chunks(2)
                .map(|pair| match pair {
                    [Some(s), Some(e)] => Some((*s, *e)),
                    _ => None,
                })
                .collect(),
        ),
        (Outcome::NoMatch, _) => None,
        (other, _) => panic!("unexpected outcome {other:?}"),
    }
}

fn span(p: &VerifiedProgram<u8>, subject: &[u8]) -> Option<(usize, usize)> {
    find(p, subject).and_then(|caps| caps.first().copied().flatten())
}

/// Every start position at which the program matches.
fn positions(p: &VerifiedProgram<u8>, subject: &[u8], flags: ExecFlags) -> Vec<usize> {
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    (0..=subject.len())
        .filter(|&at| {
            budget.reset();
            let input = Input {
                subject,
                start_offset: 0,
                at,
                flags,
            };
            match vm::exec(p, &input, &mut state, &mut budget, None) {
                Outcome::Match { .. } => true,
                Outcome::NoMatch => false,
                other => panic!("unexpected outcome {other:?}"),
            }
        })
        .collect()
}

// ---- characters and literals ----

#[test]
fn chars_and_literals() {
    let p = ok(prog(vec![Char(A), Char(B), Match], 0));
    assert_eq!(span(&p, b"xxabx"), Some((2, 4)));
    assert_eq!(span(&p, b"xxa"), None);

    let mut lit = prog(vec![Literal(0), Match], 0);
    lit.literals.push(b"abc".to_vec());
    let lit = ok(lit);
    assert_eq!(span(&lit, b"xxabcxx"), Some((2, 5)));
    assert_eq!(span(&lit, b"xxab"), None);

    let p = ok(prog(vec![CharCaseless(A, u32::from(b'A')), Match], 0));
    assert_eq!(span(&p, b"xA"), Some((1, 2)));

    let p = ok(prog(vec![NotChar(A), Match], 0));
    assert_eq!(span(&p, b"aab"), Some((2, 3)));
    let p = ok(prog(vec![NotCharCaseless(A, u32::from(b'A')), Match], 0));
    assert_eq!(span(&p, b"aAb"), Some((2, 3)));

    // A value no 8-bit unit can hold never matches.
    let p = ok(prog(vec![Char(0x100), Match], 0));
    assert_eq!(span(&p, b"\x00\xff"), None);
}

#[test]
fn any_and_any_unit() {
    let p = ok(prog(vec![Char(A), Any, Char(C), Match], 0));
    assert_eq!(span(&p, b"a\nc"), Some((0, 3)));
    let p = ok(prog(vec![Char(A), AnyNotNewline, Char(C), Match], 0));
    assert_eq!(span(&p, b"a\nc"), None);
    assert_eq!(span(&p, b"abc"), Some((0, 3)));
    let p = ok(prog(vec![AnyUnit, Match], 0));
    assert_eq!(span(&p, b""), None);
    assert_eq!(span(&p, b"\xff"), Some((0, 1)));
}

#[test]
fn utf_any_skips_whole_characters() {
    // In UTF mode `.` consumes a lead unit and its continuation units
    // without decoding; `\C` consumes one unit.
    let mut p = prog(vec![Any, Char(B), Match], 0);
    p.utf = true;
    let p = ok(p);
    assert_eq!(span(&p, "\u{e9}b".as_bytes()), Some((0, 3)));
    assert_eq!(span(&p, "\u{1f600}b".as_bytes()), Some((0, 5)));
    // A literal compares units, so it needs no decoding.
    let mut q = prog(vec![AnyUnit, Literal(0), Match], 0);
    q.literals.push(b"b".to_vec());
    q.utf = true;
    let q = ok(q);
    assert_eq!(span(&q, "\u{e9}b".as_bytes()), Some((1, 3)));
}

// ---- classes ----

fn class_prog(class: Class) -> VerifiedProgram<u8> {
    // [class]+
    let mut p = prog(
        vec![
            Class(0),
            Split {
                first: 0,
                second: 2,
            },
            Match,
        ],
        0,
    );
    p.classes.push(class);
    ok(p)
}

#[test]
fn classes_from_bitmaps() {
    let mut abc = Class::new();
    abc.add_range(A, C);
    assert_eq!(span(&class_prog(abc.clone()), b"xxbcay"), Some((2, 5)));

    let mut not_abc = abc;
    not_abc.negated = true;
    assert_eq!(span(&class_prog(not_abc), b"abcdd"), Some((3, 5)));

    let digits = Class {
        bits: *tables::Tables::default().cbits(tables::Cbit::Digit),
        ..Class::new()
    };
    assert_eq!(span(&class_prog(digits), b"ab12c"), Some((2, 4)));

    let mut high = Class::new();
    high.add_range(0xf0, 0xff);
    assert_eq!(span(&class_prog(high), b"a\xef\xf0\xffb"), Some((2, 4)));

    // Ranges above 255 never match an 8-bit non-UTF unit; a negated class
    // with only such ranges matches every unit.
    let mut wide = Class::new();
    wide.add_range(0x100, 0x200);
    assert_eq!(span(&class_prog(wide.clone()), b"\xff"), None);
    wide.negated = true;
    assert_eq!(span(&class_prog(wide), b"\xff"), Some((0, 1)));
}

// ---- alternation, loops, captures ----

/// (a|ab)(c|bcd)(d*)
fn alternation_prog() -> VerifiedProgram<u8> {
    ok(prog(
        vec![
            Save(2),
            Split {
                first: 2,
                second: 4,
            },
            Char(A),
            Jump(6),
            Char(A),
            Char(B),
            Save(3),
            Save(4),
            Split {
                first: 9,
                second: 11,
            },
            Char(C),
            Jump(14),
            Char(B),
            Char(C),
            Char(D),
            Save(5),
            Save(6),
            Split {
                first: 17,
                second: 19,
            },
            Char(D),
            Jump(16),
            Save(7),
            Match,
        ],
        3,
    ))
}

#[test]
fn alternation_priority() {
    let p = alternation_prog();
    assert_eq!(
        find(&p, b"abcd"),
        Some(vec![Some((0, 4)), Some((0, 1)), Some((1, 4)), Some((4, 4))])
    );
}

#[test]
fn captures_are_undone_on_backtracking() {
    let p = alternation_prog();
    // "a" then neither "c" nor "bcd" fits, so group 1 backtracks to "ab".
    assert_eq!(
        find(&p, b"abc"),
        Some(vec![Some((0, 3)), Some((0, 2)), Some((2, 3)), Some((3, 3))])
    );
}

/// x*y with a greedy or lazy star.
fn star(x: u32, greedy: bool, y: u32) -> VerifiedProgram<u8> {
    let split = if greedy {
        Split {
            first: 1,
            second: 3,
        }
    } else {
        Split {
            first: 3,
            second: 1,
        }
    };
    ok(prog(vec![split, Char(x), Jump(0), Char(y), Match], 0))
}

#[test]
fn greedy_and_lazy_loops() {
    let greedy = star(A, true, A);
    let lazy = star(A, false, A);
    assert_eq!(span(&greedy, b"aaaa"), Some((0, 4)));
    assert_eq!(span(&lazy, b"aaaa"), Some((0, 1)));

    // (a*)a: the group gives back one "a".
    let p = ok(prog(
        vec![
            Save(2),
            Split {
                first: 2,
                second: 4,
            },
            Char(A),
            Jump(1),
            Save(3),
            Char(A),
            Match,
        ],
        1,
    ));
    assert_eq!(find(&p, b"aaa"), Some(vec![Some((0, 3)), Some((0, 2))]));

    // a*?b
    let lazy_b = star(A, false, B);
    assert_eq!(span(&lazy_b, b"xaaab"), Some((1, 5)));
}

/// a{min,max}y with a counted loop.
fn counted(min: u32, max: u32, greedy: bool, tail: &[Inst]) -> VerifiedProgram<u8> {
    let mut insts = vec![
        RegSet { reg: 0, value: 0 },
        Repeat {
            reg: 0,
            min,
            max,
            greedy,
            exit: 5,
        },
        RegIncr { reg: 0 },
        Char(A),
        Jump(1),
    ];
    insts.extend_from_slice(tail);
    insts.push(Match);
    let mut p = prog(insts, 0);
    p.regs = 1;
    ok(p)
}

#[test]
fn counted_repeats() {
    assert_eq!(span(&counted(2, 3, true, &[]), b"aaaa"), Some((0, 3)));
    assert_eq!(span(&counted(2, 3, false, &[]), b"aaaa"), Some((0, 2)));
    assert_eq!(span(&counted(2, 3, true, &[]), b"a"), None);
    assert_eq!(span(&counted(0, 0, true, &[]), b"aaa"), Some((0, 0)));
    assert_eq!(
        span(&counted(3, u32::MAX, true, &[]), b"aaaaaa"),
        Some((0, 6))
    );
    // a{1,3}a backtracks the counter: three, then two.
    assert_eq!(span(&counted(1, 3, true, &[Char(A)]), b"aaa"), Some((0, 3)));
    // a{2,3}?b: the lazy loop grows until "b" fits.
    assert_eq!(
        span(&counted(2, 3, false, &[Char(B)]), b"aaab"),
        Some((0, 4))
    );
    assert_eq!(
        span(&counted(2, 3, false, &[Char(B)]), b"aaaab"),
        Some((1, 5))
    );
}

#[test]
fn counted_group_with_capture_and_backtracking() {
    // (a|ab){2}c on "abac": the first iteration backtracks from "a" to
    // "ab"; Capture closes the group from the start kept in r1.
    let mut p = prog(
        vec![
            RegSet { reg: 0, value: 0 },
            Repeat {
                reg: 0,
                min: 2,
                max: 2,
                greedy: true,
                exit: 11,
            },
            RegIncr { reg: 0 },
            RegSavePos { reg: 1 },
            Split {
                first: 5,
                second: 7,
            },
            Char(A),
            Jump(9),
            Char(A),
            Char(B),
            Capture { group: 1, reg: 1 },
            Jump(1),
            Char(C),
            Match,
        ],
        1,
    );
    p.regs = 2;
    let p = ok(p);
    assert_eq!(find(&p, b"abac"), Some(vec![Some((0, 4)), Some((2, 3))]));
    assert_eq!(find(&p, b"abab"), None);
}

/// (a*)*b, with an empty-iteration check on the outer loop.
fn nested_star() -> VerifiedProgram<u8> {
    let mut p = prog(
        vec![
            Split {
                first: 1,
                second: 9,
            },
            RegSavePos { reg: 0 },
            Save(2),
            Split {
                first: 4,
                second: 6,
            },
            Char(A),
            Jump(3),
            Save(3),
            NullCheck { reg: 0, exit: 9 },
            Jump(0),
            Char(B),
            Match,
        ],
        1,
    );
    p.regs = 1;
    ok(p)
}

#[test]
fn empty_iterations_stop_a_loop() {
    let p = nested_star();
    assert_eq!(find(&p, b"aaab"), Some(vec![Some((0, 4)), Some((3, 3))]));
    assert_eq!(find(&p, b"b"), Some(vec![Some((0, 1)), Some((0, 0))]));
}

#[test]
fn set_start() {
    // ab\Kc
    let p = ok(prog(vec![Char(A), Char(B), SetStart, Char(C), Match], 0));
    let (out, slots) = search(&p, b"xabc");
    assert_eq!(out, Outcome::Match { start: 3, end: 4 });
    assert_eq!(slots, [Some(3), Some(4)]);

    // (?:a\Kb|ac): the \K on the failed branch is undone.
    let p = ok(prog(
        vec![
            Split {
                first: 1,
                second: 5,
            },
            Char(A),
            SetStart,
            Char(B),
            Jump(7),
            Char(A),
            Char(C),
            Match,
        ],
        0,
    ));
    assert_eq!(search(&p, b"ac").0, Outcome::Match { start: 0, end: 2 });
    assert_eq!(search(&p, b"ab").0, Outcome::Match { start: 1, end: 2 });
}

// ---- anchors under each newline convention ----

fn anchor_prog(anchor: Anchor, newline: Newline, utf: bool) -> VerifiedProgram<u8> {
    let mut p = prog(vec![Assert(anchor), Match], 0);
    p.newline = newline;
    p.utf = utf;
    ok(p)
}

const NOTBOL: ExecFlags = ExecFlags {
    notbol: true,
    noteol: false,
    notempty: false,
    notempty_atstart: false,
    endanchored: false,
    disable_recurseloop_check: false,
};
const NOTEOL: ExecFlags = ExecFlags {
    notbol: false,
    noteol: true,
    notempty: false,
    notempty_atstart: false,
    endanchored: false,
    disable_recurseloop_check: false,
};
const NONE: ExecFlags = ExecFlags {
    notbol: false,
    noteol: false,
    notempty: false,
    notempty_atstart: false,
    endanchored: false,
    disable_recurseloop_check: false,
};

#[test]
fn anchors_per_newline_convention() {
    let conventions: [(Newline, &[u8]); 6] = [
        (Newline::Lf, b"\n"),
        (Newline::Cr, b"\r"),
        (Newline::CrLf, b"\r\n"),
        (Newline::Any, b"\n"),
        (Newline::AnyCrLf, b"\r"),
        (Newline::Nul, b"\0"),
    ];
    for (nl, sep) in conventions {
        // "ab<NL>cd<NL>"
        let mut s = b"ab".to_vec();
        s.extend_from_slice(sep);
        s.extend_from_slice(b"cd");
        s.extend_from_slice(sep);
        let n = sep.len();
        let len = s.len();
        let line2 = 2 + n;
        let last_nl = len - n;
        let at = |a: Anchor, flags: ExecFlags| positions(&anchor_prog(a, nl, false), &s, flags);
        let ctx = format!("{nl:?}");

        assert_eq!(at(Anchor::SubjectStart, NONE), [0], "{ctx} \\A");
        assert_eq!(at(Anchor::SubjectStart, NOTBOL), [0], "{ctx} \\A NOTBOL");
        assert_eq!(at(Anchor::SubjectEnd, NONE), [len], "{ctx} \\z");
        assert_eq!(
            at(Anchor::SubjectEndOrNewline, NONE),
            [last_nl, len],
            "{ctx} \\Z"
        );
        assert_eq!(
            at(Anchor::SubjectEndOrNewline, NOTEOL),
            [last_nl, len],
            "{ctx} \\Z NOTEOL"
        );
        assert_eq!(at(Anchor::Circ, NONE), [0], "{ctx} ^");
        assert!(at(Anchor::Circ, NOTBOL).is_empty(), "{ctx} ^ NOTBOL");
        let circ_m = Anchor::CircMultiline {
            alt_circumflex: false,
        };
        assert_eq!(at(circ_m, NONE), [0, line2], "{ctx} ^ multiline");
        assert_eq!(at(circ_m, NOTBOL), [line2], "{ctx} ^ multiline NOTBOL");
        let circ_alt = Anchor::CircMultiline {
            alt_circumflex: true,
        };
        assert_eq!(
            at(circ_alt, NONE),
            [0, line2, len],
            "{ctx} ^ ALT_CIRCUMFLEX"
        );
        let dollar = Anchor::Dollar { endonly: false };
        assert_eq!(at(dollar, NONE), [last_nl, len], "{ctx} $");
        assert!(at(dollar, NOTEOL).is_empty(), "{ctx} $ NOTEOL");
        let endonly = Anchor::Dollar { endonly: true };
        assert_eq!(at(endonly, NONE), [len], "{ctx} $ DOLLAR_ENDONLY");
        assert_eq!(
            at(Anchor::DollarMultiline, NONE),
            [2, last_nl, len],
            "{ctx} $ multiline"
        );
        assert_eq!(
            at(Anchor::DollarMultiline, NOTEOL),
            [2, last_nl],
            "{ctx} $ multiline NOTEOL"
        );
    }
}

#[test]
fn newline_conventions_differ() {
    // Which positions start a newline, seen through `$` with multiline.
    let s = b"a\rb\nc\r\nd\x0be\x85f\0g";
    let cases: [(Newline, &[usize]); 6] = [
        (Newline::Lf, &[3, 6, 14]),
        (Newline::Cr, &[1, 5, 14]),
        (Newline::CrLf, &[5, 14]),
        (Newline::AnyCrLf, &[1, 3, 5, 6, 14]),
        (Newline::Any, &[1, 3, 5, 6, 8, 10, 14]),
        (Newline::Nul, &[12, 14]),
    ];
    for (nl, expect) in cases {
        let p = anchor_prog(Anchor::DollarMultiline, nl, false);
        assert_eq!(positions(&p, s, NONE), expect, "{nl:?}");
    }

    // `^` with multiline can match between CR and LF under ANY and
    // ANYCRLF (upstream's WAS_NEWLINE), but not under CRLF.
    let s = b"a\r\nb";
    let circ_m = Anchor::CircMultiline {
        alt_circumflex: false,
    };
    let at = |nl| positions(&anchor_prog(circ_m, nl, false), s, NONE);
    assert_eq!(at(Newline::CrLf), [0, 3]);
    assert_eq!(at(Newline::Any), [0, 2, 3]);
    assert_eq!(at(Newline::AnyCrLf), [0, 2, 3]);
    assert_eq!(at(Newline::Cr), [0, 2]);
    assert_eq!(at(Newline::Lf), [0, 3]);
}

#[test]
fn dot_per_newline_convention() {
    let s = b"a\r\n\rb";
    let dot = |nl| {
        let mut p = prog(vec![AnyNotNewline, Match], 0);
        p.newline = nl;
        positions(&ok(p), s, NONE)
    };
    assert_eq!(dot(Newline::CrLf), [0, 2, 3, 4]);
    assert_eq!(dot(Newline::Lf), [0, 1, 3, 4]);
    assert_eq!(dot(Newline::Cr), [0, 2, 4]);
    assert_eq!(dot(Newline::AnyCrLf), [0, 4]);
}

#[test]
fn utf_unicode_newlines() {
    // NEL, LS and PS are newlines under ANY in UTF mode (as multi-unit
    // sequences), and the raw 0x85 byte is not.
    let s = "a\u{85}b\u{2028}c\u{2029}d".as_bytes();
    let p = anchor_prog(Anchor::DollarMultiline, Newline::Any, true);
    assert_eq!(positions(&p, s, NONE), [1, 4, 8, 12]);
    let circ_m = Anchor::CircMultiline {
        alt_circumflex: false,
    };
    // Inside a character too (after `\C`), as upstream's `was_newline`
    // reads the character it steps back to (#259).
    let p = anchor_prog(circ_m, Newline::Any, true);
    assert_eq!(positions(&p, s, NONE), [0, 2, 3, 5, 6, 7, 9, 10, 11]);
    let p = anchor_prog(Anchor::DollarMultiline, Newline::Any, false);
    assert_eq!(positions(&p, s, NONE), [2, 12]);
}

#[test]
fn match_start_anchor() {
    let p = anchor_prog(Anchor::MatchStart, Newline::Lf, false);
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    let s = b"abc";
    for at in 0..=s.len() {
        let input = Input {
            subject: &s[..],
            start_offset: 1,
            at,
            flags: NONE,
        };
        let out = vm::exec(&p, &input, &mut state, &mut budget, None);
        let expect = if at == 1 {
            Outcome::Match { start: 1, end: 1 }
        } else {
            Outcome::NoMatch
        };
        assert_eq!(out, expect, "at {at}");
    }
}

#[test]
fn word_boundaries() {
    let b = ok(prog(vec![WordBoundary { negated: false }, Match], 0));
    let nb = ok(prog(vec![WordBoundary { negated: true }, Match], 0));
    assert_eq!(positions(&b, b"ab cd_", NONE), [0, 2, 3, 6]);
    assert_eq!(positions(&nb, b"ab cd_", NONE), [1, 4, 5]);
    assert!(positions(&b, b"", NONE).is_empty());
    // Bytes above 127 are not word characters in the C tables.
    assert_eq!(positions(&b, b"\xe9a\xe9", NONE), [1, 2]);
}

// ---- match options applied by the interpreter ----

#[test]
fn notempty_and_endanchored() {
    // a*
    let p = ok(prog(
        vec![
            Split {
                first: 1,
                second: 3,
            },
            Char(A),
            Jump(0),
            Match,
        ],
        0,
    ));
    let mut budget = Budget::default();
    let notempty = ExecFlags {
        notempty: true,
        ..NONE
    };
    assert_eq!(
        search_with(&p, b"bbb", notempty, &mut budget).0,
        Outcome::NoMatch
    );
    assert_eq!(
        search_with(&p, b"baa", notempty, &mut budget).0,
        Outcome::Match { start: 1, end: 3 }
    );
    let atstart = ExecFlags {
        notempty_atstart: true,
        ..NONE
    };
    // Empty at the start offset (0) is refused; empty at 1 is fine.
    assert_eq!(
        search_with(&p, b"bbb", atstart, &mut budget).0,
        Outcome::Match { start: 1, end: 1 }
    );
    let endanchored = ExecFlags {
        endanchored: true,
        ..NONE
    };
    assert_eq!(
        search_with(&p, b"aab", endanchored, &mut budget).0,
        Outcome::Match { start: 3, end: 3 }
    );
    assert_eq!(
        search_with(&p, b"baa", endanchored, &mut budget).0,
        Outcome::Match { start: 1, end: 3 }
    );
}

#[test]
fn state_is_reusable() {
    let big = alternation_prog();
    let small = ok(prog(vec![Char(B), Match], 0));
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    let input = Input::new(&b"abcd"[..], 0);
    assert!(matches!(
        vm::exec(&big, &input, &mut state, &mut budget, None),
        Outcome::Match { .. }
    ));
    assert_eq!(state.slots().len(), 8);
    let input = Input::new(&b"abcd"[..], 1);
    budget.reset();
    assert_eq!(
        vm::exec(&small, &input, &mut state, &mut budget, None),
        Outcome::Match { start: 1, end: 2 }
    );
    assert_eq!(state.slots(), [Some(1), Some(2)]);
    assert!(state.heap_size() > 0);
}

/// `[class]*+!`: a class `RepeatOne`, which records its runs in the state
/// (#316).
fn class_run_prog(class: Class) -> VerifiedProgram<u8> {
    let mut p = prog(
        vec![
            RepeatOne {
                min: 0,
                max: u32::MAX,
                mode: RepeatMode::Possessive,
            },
            Class(0),
            Char(u32::from(b'!')),
            Match,
        ],
        0,
    );
    p.classes.push(class);
    ok(p)
}

/// A state reused for another program over the same subject does not
/// reuse the first program's class runs: `[a-z]*+!` matches `abc!`, and
/// `[0-9]*+!` then does not, though its repeat has the same number
/// (#316).
#[test]
fn class_runs_do_not_cross_programs() {
    let mut lower = Class::new();
    lower.add_range(A, u32::from(b'z'));
    let mut digits = Class::new();
    digits.add_range(u32::from(b'0'), u32::from(b'9'));
    let (lower, digits) = (class_run_prog(lower), class_run_prog(digits));
    let subject = &b"abc!"[..];
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    let input = Input::new(subject, 0);
    assert_eq!(
        vm::exec(&lower, &input, &mut state, &mut budget, None),
        Outcome::Match { start: 0, end: 4 }
    );
    budget.reset();
    assert_eq!(
        vm::exec(&digits, &input, &mut state, &mut budget, None),
        Outcome::NoMatch
    );
    budget.reset();
    assert_eq!(
        vm::exec(&lower, &input, &mut state, &mut budget, None),
        Outcome::Match { start: 0, end: 4 }
    );
    // Nor a later call over the same buffer, rewritten in place: each
    // `exec` is a match call of its own.
    let mut buf = *b"abc!";
    budget.reset();
    let out = vm::exec(
        &lower,
        &Input::new(&buf[..], 0),
        &mut state,
        &mut budget,
        None,
    );
    assert_eq!(out, Outcome::Match { start: 0, end: 4 });
    buf[1] = b'1';
    budget.reset();
    let out = vm::exec(
        &lower,
        &Input::new(&buf[..], 1),
        &mut state,
        &mut budget,
        None,
    );
    assert_eq!(out, Outcome::NoMatch);
}

#[test]
fn capture_last_follows_closes() {
    let p = alternation_prog();
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    let input = Input::new(&b"abcd"[..], 0);
    assert!(matches!(
        vm::exec(&p, &input, &mut state, &mut budget, None),
        Outcome::Match { .. }
    ));
    assert_eq!(state.capture_last(), 3);
}

// ---- verifier (negative) ----

fn reject(p: Program<u8>) -> VerifyReason {
    match vm::verify(p) {
        Ok(_) => panic!("program accepted"),
        Err(e) => {
            assert_eq!(e.code, codes::ERROR_INTERNAL);
            e.reason
        }
    }
}

#[test]
fn verifier_rejects_out_of_range_jump() {
    assert_eq!(
        reject(prog(vec![Jump(2), Match], 0)),
        VerifyReason::JumpOutOfRange
    );
    assert_eq!(
        reject(prog(
            vec![
                Split {
                    first: 1,
                    second: 9
                },
                Match
            ],
            0
        )),
        VerifyReason::JumpOutOfRange
    );
    let mut p = prog(
        vec![
            Repeat {
                reg: 0,
                min: 0,
                max: 1,
                greedy: true,
                exit: u32::MAX,
            },
            Match,
        ],
        0,
    );
    p.regs = 1;
    assert_eq!(reject(p), VerifyReason::JumpOutOfRange);
}

#[test]
fn verifier_rejects_out_of_range_save_slot() {
    // One group: slots 0..=3.
    assert!(vm::verify(prog(vec![Save(3), Match], 1)).is_ok());
    assert_eq!(
        reject(prog(vec![Save(4), Match], 1)),
        VerifyReason::SlotOutOfRange
    );
    assert_eq!(
        reject(prog(vec![Save(u32::MAX), Match], 0)),
        VerifyReason::SlotOutOfRange
    );
    let mut p = prog(vec![Capture { group: 2, reg: 0 }, Match], 1);
    p.regs = 1;
    assert_eq!(reject(p), VerifyReason::GroupOutOfRange);
}

#[test]
fn verifier_rejects_unbalanced_pairs() {
    assert_eq!(
        reject(prog(vec![AtomicStart, Char(A), Match], 0)),
        VerifyReason::Unbalanced
    );
    assert_eq!(
        reject(prog(vec![Char(A), AtomicEnd, Match], 0)),
        VerifyReason::Unbalanced
    );
    let look = Look {
        kind: LookKind::Ahead,
        negated: false,
        atomic: true,
    };
    // An atomic end closing a lookahead.
    assert_eq!(
        reject(prog(
            vec![
                LookStart {
                    look,
                    end: 2,
                    cond_no: None
                },
                Char(A),
                AtomicEnd,
                Match
            ],
            0
        )),
        VerifyReason::Unbalanced
    );
    // A LookStart that names the wrong end.
    assert_eq!(
        reject(prog(
            vec![
                LookStart {
                    look,
                    end: 3,
                    cond_no: None
                },
                Char(A),
                LookEnd,
                Match
            ],
            0
        )),
        VerifyReason::Unbalanced
    );
    // Properly nested pairs verify.
    assert!(
        vm::verify(prog(
            vec![
                AtomicStart,
                LookStart {
                    look,
                    end: 3,
                    cond_no: None
                },
                Char(A),
                LookEnd,
                AtomicEnd,
                Match
            ],
            0
        ))
        .is_ok()
    );
}

#[test]
fn verifier_rejects_other_bad_programs() {
    assert_eq!(reject(prog(vec![], 0)), VerifyReason::Empty);
    assert_eq!(reject(prog(vec![Char(A)], 0)), VerifyReason::FallsOffEnd);
    assert_eq!(
        reject(prog(vec![Class(0), Match], 0)),
        VerifyReason::TableIndexOutOfRange
    );
    assert_eq!(
        reject(prog(vec![Literal(0), Match], 0)),
        VerifyReason::TableIndexOutOfRange
    );
    let mut empty_lit = prog(vec![Literal(0), Match], 0);
    empty_lit.literals.push(Vec::new());
    assert_eq!(reject(empty_lit), VerifyReason::BadOperand);
    // The native view's item (#1825): refused in a VM program even with
    // its literal in range and nonempty.
    let mut lit_alt = prog(vec![LiteralAlt { first: 0, count: 1 }, Match], 0);
    lit_alt.literals.push(vec![b'a']);
    assert_eq!(reject(lit_alt), VerifyReason::BadOperand);
    // And the view's wide caseless backreference (BT-refu-wide, #1825).
    assert_eq!(
        reject(prog(
            vec![
                BackrefWide {
                    group: 0,
                    first: 0,
                    count: 0,
                    extra: 0
                },
                Match
            ],
            0
        )),
        VerifyReason::BadOperand
    );
    // And the view's mode-free `.` (VS-wany, #1971), in either form.
    for nl in [false, true] {
        assert_eq!(
            reject(prog(vec![AnyWide { nl }, Match], 0)),
            VerifyReason::BadOperand
        );
    }
    // And the view's mode-free `\p` (VS-propw, #2094), in either form.
    for negated in [false, true] {
        assert_eq!(
            reject(prog(
                vec![
                    PropWide {
                        prop: vm::Property {
                            kind: vm::PropKind::Any,
                            value: 0
                        },
                        negated
                    },
                    Match
                ],
                0
            )),
            VerifyReason::BadOperand
        );
    }
    // And the view's mode-free `\R` (VS-nlw, #2132), lone and repeated.
    assert_eq!(
        reject(prog(vec![NlWide, Match], 0)),
        VerifyReason::BadOperand
    );
    assert_eq!(
        reject(prog(
            vec![
                RepeatOne {
                    min: 0,
                    max: u32::MAX,
                    mode: vm::RepeatMode::Greedy
                },
                NlWide,
                Match
            ],
            0
        )),
        VerifyReason::BadOperand
    );
    assert_eq!(
        reject(prog(vec![RegSet { reg: 0, value: 0 }, Match], 0)),
        VerifyReason::RegOutOfRange
    );
    // A register a `Capture` takes its start from that a count also writes.
    let mut counted = prog(
        vec![
            RegSavePos { reg: 0 },
            RegSet { reg: 0, value: 0 },
            Capture { group: 1, reg: 0 },
            Match,
        ],
        1,
    );
    counted.regs = 1;
    let e = vm::verify(counted).unwrap_err();
    assert_eq!(
        (e.code, e.pc, e.reason),
        (codes::ERROR_INTERNAL, 1, VerifyReason::CountedPosition)
    );
    // A `Capture` register not below the instruction count, and the
    // highest one that is.
    let mut sparse = prog(vec![Capture { group: 1, reg: 2 }, Match], 1);
    sparse.regs = 3;
    let e = vm::verify(sparse.clone()).unwrap_err();
    assert_eq!(
        (e.code, e.pc, e.reason),
        (codes::ERROR_INTERNAL, 0, VerifyReason::SparseCaptureReg)
    );
    sparse.insts[0] = Capture { group: 1, reg: 1 };
    assert!(vm::verify(sparse).is_ok());
    let mut p = prog(
        vec![
            Repeat {
                reg: 0,
                min: 3,
                max: 2,
                greedy: true,
                exit: 1,
            },
            Match,
        ],
        0,
    );
    p.regs = 1;
    assert_eq!(reject(p), VerifyReason::BadOperand);
    assert_eq!(
        reject(prog(
            vec![
                Backref {
                    group: 1,
                    caseless: false
                },
                Match
            ],
            0
        )),
        VerifyReason::GroupOutOfRange
    );
    assert_eq!(
        reject(prog(vec![Match], 65536)),
        VerifyReason::TooManyCaptures
    );
    let mut bad_range = prog(vec![Class(0), Match], 0);
    bad_range.classes.push(Class {
        ranges: vec![(0x300, 0x200)],
        ..Class::new()
    });
    assert_eq!(reject(bad_range), VerifyReason::BadOperand);
}

// ---- limits (negative) ----

#[test]
fn match_limit_one_trips() {
    let p = star(A, true, B);
    let mut budget = Budget::new(1, 1000, 1000);
    assert_eq!(
        search_with(&p, b"aab", NONE, &mut budget).0,
        Outcome::Error(codes::ERROR_MATCHLIMIT)
    );
    // A program that never pushes a frame needs only the one call.
    let straight = ok(prog(vec![Char(A), Char(B), Match], 0));
    assert_eq!(
        search_with(&straight, b"ab", NONE, &mut budget).0,
        Outcome::Match { start: 0, end: 2 }
    );
    let mut zero = Budget::new(0, 1000, 1000);
    assert_eq!(
        search_with(&straight, b"ab", NONE, &mut zero).0,
        Outcome::Error(codes::ERROR_MATCHLIMIT)
    );
}

#[test]
fn small_heap_limit_trips() {
    let p = star(A, true, B);
    let subject = vec![b'a'; 1000];
    let mut budget = Budget::new(10_000_000, 10_000_000, 1);
    assert_eq!(
        search_with(&p, &subject, NONE, &mut budget).0,
        Outcome::Error(codes::ERROR_HEAPLIMIT)
    );
    // A zero heap limit refuses even the capture slots.
    let straight = ok(prog(vec![Char(A), Match], 0));
    let mut zero = Budget::new(10_000_000, 10_000_000, 0);
    assert_eq!(
        search_with(&straight, b"a", NONE, &mut zero).0,
        Outcome::Error(codes::ERROR_HEAPLIMIT)
    );
    // A register count far beyond the limit is refused before anything
    // is allocated.
    let mut many = prog(vec![RegSet { reg: 0, value: 1 }, Match], 0);
    many.regs = u32::MAX;
    let many = ok(many);
    let mut small = Budget::new(10_000_000, 10_000_000, 1024);
    assert_eq!(
        search_with(&many, b"a", NONE, &mut small).0,
        Outcome::Error(codes::ERROR_HEAPLIMIT)
    );
}

#[test]
fn sparse_capture_register_refused_before_allocating() {
    // The position-register table follows the highest `Capture` register,
    // so one far past the instruction count is refused in `verify`, before
    // a table that size (4 GiB here) is reserved and before any heap limit
    // applies.
    let mut p = prog(
        vec![
            Capture {
                group: 1,
                reg: u32::MAX - 1,
            },
            Match,
        ],
        1,
    );
    p.regs = u32::MAX;
    let e = vm::verify(p).unwrap_err();
    assert_eq!(
        (e.code, e.pc, e.reason),
        (codes::ERROR_INTERNAL, 0, VerifyReason::SparseCaptureReg)
    );
}

#[test]
fn small_depth_limit_trips() {
    let p = star(A, true, B);
    let subject = vec![b'a'; 100];
    let mut budget = Budget::new(10_000_000, 10, 20_000_000);
    assert_eq!(
        search_with(&p, &subject, NONE, &mut budget).0,
        Outcome::Error(codes::ERROR_DEPTHLIMIT)
    );
    let mut roomy = Budget::new(10_000_000, 1000, 20_000_000);
    let mut s = subject.clone();
    s.push(b'b');
    assert_eq!(
        search_with(&p, &s, NONE, &mut roomy).0,
        Outcome::Match { start: 0, end: 101 }
    );
}

#[test]
fn catastrophic_backtracking_trips_the_match_limit() {
    // (a*)*b on 30 a's: exponential, stopped by the default match limit
    // without memoization; with it, the VM answers (#192, ABI-021).
    let p = nested_star();
    let subject = vec![b'a'; 30];
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let (out, _) = search(&p, &subject);
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Auto);
    assert_eq!(out, Outcome::Error(codes::ERROR_MATCHLIMIT));
    // Upstream's default limits (a hardened build's are lower, which keeps
    // libpcre2's behaviour).
    let limit = cg_pcre2::vm::memo::UPSTREAM_LIMIT;
    let mut budget = Budget::new(limit, limit, 20_000_000);
    let (out, _) = search_with(&p, &subject, ExecFlags::default(), &mut budget);
    assert_eq!(out, Outcome::NoMatch);
}

#[test]
fn a_loop_without_progress_trips_the_match_limit() {
    // A miscompiled infinite loop verifies, but cannot hang: every
    // backward jump is charged.
    let p = ok(prog(vec![Jump(0)], 0));
    let mut budget = Budget::new(10_000, 10_000, 10_000);
    assert_eq!(
        search_with(&p, b"x", NONE, &mut budget).0,
        Outcome::Error(codes::ERROR_MATCHLIMIT)
    );
}

#[test]
fn bad_start_positions_are_errors() {
    let p = ok(prog(vec![Match], 0));
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    let input = Input::new(&b"ab"[..], 3);
    assert_eq!(
        vm::exec(&p, &input, &mut state, &mut budget, None),
        Outcome::Error(codes::ERROR_INTERNAL)
    );
}

// ---- tables ----

/// Parses the byte values out of upstream's `pcre2_chartables.c.dist`.
fn parse_chartables(src: &str) -> Vec<u8> {
    let body = src
        .split_once("default_tables)[] = {")
        .map(|(_, rest)| rest)
        .and_then(|rest| rest.split_once("};"))
        .map(|(body, _)| body)
        .expect("table body");
    let mut out = Vec::new();
    let mut rest = body;
    let mut code = String::new();
    while let Some(i) = rest.find("/*") {
        code.push_str(&rest[..i]);
        let after = &rest[i + 2..];
        let j = after.find("*/").expect("closed comment");
        rest = &after[j + 2..];
    }
    code.push_str(rest);
    for tok in code.split(',').map(str::trim).filter(|t| !t.is_empty()) {
        let v = match tok.strip_prefix("0x") {
            Some(hex) => u8::from_str_radix(hex, 16),
            None => tok.parse::<u8>(),
        };
        out.push(v.expect("byte value"));
    }
    out
}

#[test]
fn default_tables_equal_upstream_chartables() {
    let upstream = parse_chartables(include_str!("fixtures/pcre2_chartables.c.dist"));
    assert_eq!(upstream.len(), TABLES_LENGTH);
    assert_eq!(upstream.as_slice(), DEFAULT_TABLES.as_slice());
}

// ---- pinned limits (#185) ----
//
// The smallest `match_limit`, `depth_limit` and `heap_limit` (KiB) with
// which each pattern gets its full result, through the whole pipeline with
// the linear engine off so the VM runs. The values were taken before the
// interpreter's hot path was tuned (#185), and pin that the tuning charges
// the budget at exactly the same points (design 4.3 "Budget", ABI-004).

use cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR;
use cg_pcre2::{CompileOptions, MatchLimits, MatchOptions, MatchStatus, Regex};

/// A pattern, its subject (`unit` repeated `n` times, then `rest`), and
/// the smallest match limit, depth limit and heap limit (KiB) with which
/// it gets its full result.
struct Pinned {
    pattern: &'static str,
    unit: &'static str,
    n: usize,
    rest: &'static str,
    limits: [u32; 3],
}

const fn pin(
    pattern: &'static str,
    unit: &'static str,
    n: usize,
    rest: &'static str,
    limits: [u32; 3],
) -> Pinned {
    Pinned {
        pattern,
        unit,
        n,
        rest,
        limits,
    }
}

const PINNED: &[Pinned] = &[
    // A depth limit below 2 trips every attempt before its first item, as
    // libpcre2 10.49's does (#1775), so no depth figure is below 2.
    // Nested quantifiers.
    pin(r"^(a+)+$", "a", 12, "b", [10239, 12, 2]),
    pin(r"(\w+\s?)*\d$", "abcde ", 3, "x", [42320, 20, 3]),
    pin(r"^(?:a|b|ab)*c", "ab", 15, "c", [79, 62, 2]),
    pin(r"(a|b)*?c", "ab", 15, "c", [62, 16, 4]),
    pin(r"(*NO_START_OPT)(?:x+x+)+y", "x", 14, "", [16383, 10, 1]),
    pin(r"^(?:a|a)*(?=b)", "a", 12, "", [24574, 26, 1]),
    // Lookaround.
    pin(
        r"\b\w+(?=@example)",
        "",
        0,
        "foo bar quux@gmail.com notwithstanding@example.com",
        [10, 2, 1],
    ),
    pin(
        r"(?<=Sherlock )Holmes|Watson\b",
        "",
        0,
        "Sherlock Watsons and Sherlock Holmes",
        [3, 2, 1],
    ),
    pin(r"^(?:(?!ab).)*$", "x", 31, "ab", [65, 33, 2]),
    pin(r"(?<=a(?:b|cd)e)f", "", 0, "abef acdef", [3, 2, 1]),
    pin(r"^(?=.*\d)(?=.*[a-z]).{8,}$", "", 0, "abcdefgh1", [9, 2, 1]),
    // Backreferences.
    pin(
        r"\b(\w+) \1\b",
        "",
        0,
        "the cat sat sat on the mat",
        [2, 2, 1],
    ),
    pin(
        r"(?i)(holmes|watson).{0,20}\1",
        "",
        0,
        "Holmes and Watson met holmes",
        [7, 2, 1],
    ),
    pin(r"(*NO_START_OPT)^(a*)*\1b", "a", 9, "c", [1536, 19, 2]),
    // Recursion and subroutines.
    pin(
        r"^(\((?:[^()]|(?1))*\))$",
        "",
        0,
        "((a)(b(c))(d(e(f))))",
        [65, 32, 4],
    ),
    pin(r"^(?:(a)|b)(?1)*+c", "", 0, "baaaaaaaac", [30, 27, 3]),
    pin(
        r"(?(DEFINE)(?<w>\w+))(?&w) (?&w)!",
        "",
        0,
        "one two three four!",
        [17, 6, 1],
    ),
    // Atomic groups and verbs.
    pin(r"(*NO_START_OPT)(?>a+|ab)*c", "a", 15, "b", [8, 4, 1]),
    pin(r"a+(*SKIP)b|a+c", "", 0, "aaaaaaaac aaab", [4, 3, 1]),
    pin(r"(*MARK:A)a+(*PRUNE)b|.c", "", 0, "aaaaac", [5, 4, 1]),
    // One-step lookaheads (design 4.3 "Hot path") on and off the stack,
    // positive and negative, holding and failing.
    pin(r"(?:x(?=x))*y", "x", 300, "y", [601, 301, 29]),
    pin(r"(?:x(?!y))*z", "x", 300, "z", [602, 301, 10]),
    // One-step lookbehinds (#850): a positive one keeps its two trail
    // entries on the stack.
    pin(r"(?:x(?<=x))*y", "x", 300, "y", [602, 301, 29]),
    pin(r"(?:x(?<!y))*z", "x", 300, "z", [602, 301, 10]),
    pin(r"(?:a(?=[ab])b?)+c", "ab", 150, "c", [451, 300, 19]),
    pin(
        r"\w+(?=\.)|\w+(?!,)!",
        "",
        0,
        "foo bar baz, qux!",
        [12, 3, 1],
    ),
    // Long runs: deep stacks for the depth and heap limits.
    pin(r"(?:a|b)*c", "ab", 215, "c", [863, 647, 21]),
    pin(r"(a.)*+z|(?:b.)*z", "ba", 400, "z", [406, 401, 13]),
    // A greedy repeat giving back past what fails at once after it (#320):
    // a character, a caseless one, a literal run, a one-step lookahead and
    // a `\R` (#1144). Each give-back of such a run is a match call, as
    // upstream's (#2240), one less than libpcre2 10.49 needs; a lookahead
    // adds its own call (`\w+(?=@)`: 600, upstream 601). A `\R` after
    // `\S+` costs 3: upstream possessifies `\S+` there (2) and cg-pcre2
    // does not (ABI-029), so the run of give-backs is one call, as
    // upstream gives none back (`declined`, #2240).
    pin(r"\w+e!", "abcde", 40, "e?!", [201, 2, 1]),
    pin(r"(?i)[a-z]+E\d", "abcde", 40, "E?1", [201, 2, 1]),
    pin(r"[a-z]+ing", "ab", 100, "ixg ing", [203, 2, 1]),
    pin(r"\w+(?=@)", "abc", 100, "!", [600, 2, 1]),
    pin(
        r"\b\w+(?=@example)",
        "",
        0,
        "investigation of the matter alice@example.com",
        [26, 2, 1],
    ),
    pin(r"\S+\R", "ab", 100, "", [3, 2, 1]),
    pin(r"\S+\R\S", "ab", 100, "\n", [3, 2, 1]),
    // Under `PCRE2_NO_AUTO_POSSESS` (in the pattern here) upstream gives
    // back too, and so each give-back is charged: 200 (upstream 201).
    pin(r"(*NO_AUTO_POSSESS)\S+\R", "ab", 100, "", [200, 2, 1]),
    // Nested greedy repeats whose innermost follower fails at once: each
    // give-back of the inner run is charged, so the count grows as N^3,
    // as upstream's (libpcre2 10.49: 1,277 and 20,877), and the default
    // limit bounds the search (#2240).
    pin(".+.+%\x00(?C1)", "e", 50, "\x00", [1276, 2, 1]),
    pin(".+.+.+%\x00(?C1)", "e", 50, "\x00", [20876, 3, 1]),
    // A capture group's entry costs a call, as upstream's `OP_CBRA` does,
    // but not one a recursion into the group calls (`OP_RECURSE` skips
    // the `OP_CBRA`), nor that of a group of alternatives, whose `Split`
    // pays for each branch but the last (upstream pays for the last too,
    // so `(a|b)` on `b` needs one call less here, ABI-004); a greedy class
    // repeat's minimum costs one, as
    // upstream's `OP_CLASS` loop's, where a character's (`a*`) and a
    // negated character's (`[^b]*`, `OP_NOT`) do not: at a run that
    // stopped there, and on the give-back to it (#417). Each row but the
    // recursion's, whose return is charged too (#288), needs one call
    // less than libpcre2 10.49, which also counts its first.
    pin(r"(?:a)[ad]x", "", 0, "adx", [1, 2, 1]),
    pin(r"(a)[ad]x", "", 0, "adx", [2, 2, 1]),
    pin(r"(a)(?1)[ad]x", "", 0, "aadx", [4, 2, 1]),
    pin(r"(a|b)[ad]x", "", 0, "adx", [2, 2, 1]),
    pin(r"(a|b)[ad]x", "", 0, "bdx", [2, 2, 1]),
    pin(r"a*[ad]x", "", 0, "dx", [1, 2, 1]),
    pin(r"[ab]*[ad]x", "", 0, "dx", [2, 2, 1]),
    pin(r"[^b]*[ad]x", "", 0, "dx", [3, 2, 1]),
    pin(r"a*[ab]dx", "", 0, "adx", [2, 2, 1]),
    pin(r"[ab]*[ab]dx", "", 0, "adx", [3, 2, 1]),
];

/// The status and ovector of a match with the given limits, or the error.
fn limited(
    re: &Regex,
    subject: &[u8],
    limits: MatchLimits,
) -> Result<(MatchStatus, Vec<usize>), i32> {
    let mut state = cg_pcre2::MatchState::new();
    let mut ov = vec![usize::MAX; 2 * (re.capture_count() as usize + 1)];
    let options = MatchOptions { options: 0, limits };
    let out = re
        .match_at(subject, 0, &options, &mut state, &mut ov)
        .map_err(|e| e.code)?;
    Ok((out.status, ov))
}

/// The smallest value of one limit that gives `want`, the others at their
/// defaults; one below it must give `code`.
fn smallest(
    re: &Regex,
    subject: &[u8],
    want: &Result<(MatchStatus, Vec<usize>), i32>,
    code: i32,
    set: impl Fn(&mut MatchLimits, u32),
) -> u32 {
    let run = |v: u32| {
        let mut limits = MatchLimits::default();
        set(&mut limits, v);
        limited(re, subject, limits)
    };
    let (mut lo, mut hi) = (0u32, 1u32 << 24);
    assert_eq!(
        &run(hi),
        want,
        "{:?}: the search range is too small",
        re.pattern()
    );
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if &run(mid) == want {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    if lo > 0 {
        // A heap limit within a floor step of what a vector needs refuses
        // its growth (HL4's floor step), with the heap error too.
        let below = run(lo - 1);
        assert!(
            below == Err(code),
            "{:?} below {lo}: got = {below:?}, wanted = Err({code})",
            re.pattern()
        );
    }
    lo
}

fn vm_regex(pattern: &str) -> Regex {
    let options = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::default()
    };
    Regex::new(pattern.as_bytes(), &options).expect("pattern compiles")
}

#[test]
fn smallest_limits_are_pinned() {
    // The VM's own charging, without memoization (#192), which a lowered
    // heap limit keeps and which then needs less.
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let mut wrong = Vec::new();
    for p in PINNED {
        let re = vm_regex(p.pattern);
        let subject = format!("{}{}", p.unit.repeat(p.n), p.rest);
        let s = subject.as_bytes();
        let want = limited(&re, s, MatchLimits::default());
        assert!(
            want.is_ok(),
            "{}: {want:?} with the default limits",
            p.pattern
        );
        let got = [
            smallest(&re, s, &want, codes::ERROR_MATCHLIMIT, |l, v| {
                l.match_limit = v
            }),
            smallest(&re, s, &want, codes::ERROR_DEPTHLIMIT, |l, v| {
                l.depth_limit = v
            }),
            smallest(&re, s, &want, codes::ERROR_HEAPLIMIT, |l, v| {
                l.heap_limit = v
            }),
        ];
        // The heap limit counts bytes of 64-bit frames, slots and trail
        // entries; on a 32-bit target only the counts are pinned.
        let n = if cfg!(target_pointer_width = "64") {
            3
        } else {
            2
        };
        if got[..n] != p.limits[..n] {
            wrong.push(format!("{}: {got:?}, pinned {:?}", p.pattern, p.limits));
        }
    }
    assert!(wrong.is_empty(), "limits moved:\n{}", wrong.join("\n"));
}

// Nested greedy repeats whose innermost follower fails at once trip the
// default match limit, as libpcre2 10.49 does (#2240): the fuzzer's
// `.+.+.+%\x00(?C1)` on 400 `e` and a NUL took 9.75 s to answer no
// match when a run of such give-backs cost one call. The callout keeps
// the pattern off the linear engine; no callout function is set.
#[test]
fn nested_give_back_runs_trip_the_default_limit() {
    let re = Regex::new(b".+.+.+%\x00(?C1)", &CompileOptions::default()).expect("pattern compiles");
    let mut subject = vec![b'e'; 400];
    subject.push(0);
    let r = limited(&re, &subject, MatchLimits::default());
    assert_eq!(r, Err(codes::ERROR_MATCHLIMIT));
}

// A chain whose last repeat upstream possessifies and cg-pcre2 does not
// (ABI-029: `\S` and `\R` share NEL) pays one call for that repeat's run
// of give-backs, as upstream gives none back, so it stays within the
// default limit and answers no match, as libpcre2 10.49 does (about
// 330,000 calls); charging each give-back took it past 10,000,000 (#2240).
#[test]
fn declined_possessive_runs_stay_within_the_default_limit() {
    // Memoization off, so that the count is the loop's own.
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let options = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::default()
    };
    let re = Regex::new(br"\S+\S+\S+\S+\R", &options).expect("pattern compiles");
    let subject = vec![b'a'; 127];
    let r = limited(&re, &subject, MatchLimits::default());
    assert!(matches!(r, Ok((MatchStatus::NoMatch, _))), "{r:?}");
}

// Auto-possessification turned off through the optimization flags
// (`pcre2_set_optimize(PCRE2_AUTO_POSSESS_OFF)`, or
// `PCRE2_OPTIMIZATION_NONE`), which the program does not record: upstream
// then gives back every item of `\S+\R`, and so no repeat is `declined`
// and each give-back is charged, 200 on `ab` x 100 as the
// `(*NO_AUTO_POSSESS)` row (upstream 201). With the flag on it is 3, as
// the pinned row (#2240).
#[test]
fn optimization_flags_without_auto_possess_charge_each_give_back() {
    use cg_pcre2::options::{OPTIM_AUTO_POSSESS, OPTIMIZATION_ALL};
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let subject = "ab".repeat(100);
    let s = subject.as_bytes();
    for (flags, calls) in [
        (OPTIMIZATION_ALL & !OPTIM_AUTO_POSSESS, 200),
        (0, 200),
        (OPTIMIZATION_ALL, 3),
        (OPTIM_AUTO_POSSESS, 3),
    ] {
        let options = CompileOptions {
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            optimization_flags: flags,
            ..CompileOptions::default()
        };
        let re = Regex::new(br"\S+\R", &options).expect("pattern compiles");
        let want = limited(&re, s, MatchLimits::default());
        assert!(
            matches!(want, Ok((MatchStatus::NoMatch, _))),
            "{flags:#x}: {want:?}"
        );
        let got = smallest(&re, s, &want, codes::ERROR_MATCHLIMIT, |l, v| {
            l.match_limit = v
        });
        assert_eq!(got, calls, "optimization flags {flags:#x}");
    }
}

// Each item `upstream_type` maps, before a `\R` that fails at once on the
// whole run. The pair is `declined` (one call for the run's give-backs)
// only where upstream's table possessifies it: `\S` and `.` do, and the
// rest are negative controls that libpcre2 10.49 leaves unpossessed and
// charges per give-back (100 here, 101 there on 100 units; `\S+\R` and
// `.+\R` are 3 here, 2 there), which a wrong row, negation or class
// branch in the mapping would make cost one call (#2240, review of
// #2242). `\h` and `\H` compile to a class of `HSPACE_BITS` that is
// never in place (the class branch); `(*UTF)\h+\R` shares no character
// and is possessive (one call, upstream 2).
#[test]
fn declined_pairs_follow_upstreams_table() {
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let mut wrong = Vec::new();
    for (pattern, unit, calls) in [
        (r"\S+\R", "e", 3),
        (r".+\R", "e", 3),
        (r"\H+\R", "e", 100),
        (r"(*UTF)\H+\R", "e", 100),
        (r"(*UTF)\h+\R", " ", 1),
        (r"[^\h]+\R", "e", 100),
        (r"[\H]+\R", "e", 100),
        (r"(?s).+\R", "e", 100),
        (r"\D+\R", "e", 100),
        (r"\W+\R", "-", 100),
        (r"\s+\R", " ", 100),
        // A class follower (#2259): upstream's table possessifies `\h`
        // and `\v` before `\S` (2 calls), which share NBSP and NEL here,
        // so the run is declined, as `\S+\R`'s.
        (r"\h+\S", " ", 3),
        (r"\v+\S", "\n", 3),
        // A follower class with ranges above 255 that the bitmap does
        // not decide (`Machine::class_misses`, #2268).
        (r"(*UTF)\S+\v", "e", 3),
        (r"(*UTF)\S+\h", "e", 3),
        // Classes that share `a` upstream does not possessify either:
        // each give-back is a match call, as libpcre2 10.49's (102).
        (r"[ ab]+[ac]", " ", 100),
    ] {
        let re = vm_regex(pattern);
        let subject = unit.repeat(100);
        let s = subject.as_bytes();
        let want = limited(&re, s, MatchLimits::default());
        assert!(
            matches!(want, Ok((MatchStatus::NoMatch, _))),
            "{pattern}: {want:?}"
        );
        let got = smallest(&re, s, &want, codes::ERROR_MATCHLIMIT, |l, v| {
            l.match_limit = v
        });
        if got != calls {
            wrong.push(format!(
                "{pattern} on {unit:?} x 100: {got}, wanted {calls}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

// Upstream's auto-possessification has one budget of 1000 comparisons a
// pattern; once it is spent every repeat examined after stays
// unpossessed and pays a match call for each give-back. A first branch
// that spends it (1000 alternatives after `a+`, or `x*` and ten
// `(?:y?)?`, whose optional paths upstream's unmemoised walk follows
// again where they meet) leaves no repeat `declined`, so
// `.+.+.+.+\R(?C1)` after it is charged as with auto-possessification
// off, and the default match limit stops it on 1000 `e`s at once (as
// libpcre2 10.49's PCRE2_ERROR_MATCHLIMIT) rather than after seconds of
// uncharged give-backs (#2240, review of #2242).
#[test]
fn declined_needs_the_possess_budget() {
    use cg_pcre2::options::NO_AUTO_POSSESS;
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let tail = r".+.+.+.+\R(?C1)";
    let branches = format!("a+(?:{})|{tail}", vec!["b"; 1000].join("|"));
    let optional = format!("x*{}z|{tail}", "(?:y?)?".repeat(10));
    // On 12 `e`s the smallest match limits are one below libpcre2
    // 10.49's (564 and 1587); with the tail's repeats `declined` they
    // were 437 and 1460. The tail alone needs 562 with no repeat
    // possessive (upstream 563) and 436 with them `declined`.
    let subject = [b'e'; 12];
    let calls = |re: &Regex| {
        let want = limited(re, &subject, MatchLimits::default());
        assert!(
            matches!(want, Ok((MatchStatus::NoMatch, _))),
            "{:?}: {want:?}",
            re.pattern()
        );
        smallest(re, &subject, &want, codes::ERROR_MATCHLIMIT, |l, v| {
            l.match_limit = v
        })
    };
    let alone = |options: u32| {
        let options = CompileOptions {
            options,
            ..CompileOptions::default()
        };
        calls(&Regex::new(tail.as_bytes(), &options).expect("pattern compiles"))
    };
    let (charged, declined) = (alone(NO_AUTO_POSSESS), alone(0));
    assert_eq!((charged, declined), (562, 436), "the tail alone");
    for (p, want) in [(&branches, 563), (&optional, 1586)] {
        let name = &p[..12];
        let re = Regex::new(p.as_bytes(), &CompileOptions::default()).expect("pattern compiles");
        let r = limited(&re, &[b'e'; 1000], MatchLimits::default());
        assert_eq!(r, Err(codes::ERROR_MATCHLIMIT), "{name}");
        assert_eq!(calls(&re), want, "{name}: smallest match limit");
    }
}

// Where two paths of a possess walk meet, upstream's unmemoised walk
// follows the rest again, so `x*` and k `(?:y?)?` spend about 2^k of its
// 1000 calls; its budget runs out only at k = 10. Before that the tail's
// repeats stay `declined` and the default match limit holds; from it on
// they pay a call per give-back. 127 `a`, beside each row
// libpcre2 10.49's answer (#2264; #2242 marked the budget spent at the
// first meeting, from k = 3).
#[test]
fn possess_budget_counts_upstreams_rewalks() {
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    type Answer = Result<(MatchStatus, Vec<usize>), i32>;
    let no_match: Answer = Ok((MatchStatus::NoMatch, vec![]));
    let limit: Answer = Err(codes::ERROR_MATCHLIMIT);
    let rows = [
        (2, &no_match), // libpcre2 10.49: no match
        (3, &no_match), // no match (#2242 answered MATCHLIMIT from here)
        (9, &no_match), // no match (the last row before the budget)
        (10, &limit),   // PCRE2_ERROR_MATCHLIMIT
    ];
    // A match limit of 2,000,000 answers as the default does on both
    // sides (libpcre2 10.49 needs 333,507 to 334,015 calls for k <= 9 and
    // over 10,300,000 for k >= 10; the port about 961,380 for k <= 9), and
    // keeps the limit rows from running 10,000,000 calls in a debug build.
    let limits = MatchLimits {
        match_limit: 2_000_000,
        ..MatchLimits::default()
    };
    let mut wrong = Vec::new();
    for (k, want) in rows {
        let p = format!(r"x*{}z|\S+\S+\S+\S+\R(?C1)", "(?:y?)?".repeat(k));
        let re = Regex::new(p.as_bytes(), &CompileOptions::default()).expect("pattern compiles");
        let got = limited(&re, &[b'a'; 127], limits).map(|(s, _)| (s, vec![]));
        if got != *want {
            wrong.push(format!("{k} groups: {got:?}, wanted {want:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn every_unit_class_minimum_is_not_charged() {
    // A class of every code unit of the 8-bit library is upstream's
    // `OP_ALLANY`, a type, whose greedy repeat makes no call at its
    // minimum, so no class-minimum charge (#417): libpcre2 10.49 matches
    // at a match limit of 2.
    use cg_pcre2::options::{NO_AUTO_POSSESS, NO_START_OPTIMIZE};
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let options = CompileOptions {
        options: NO_AUTO_POSSESS | NO_START_OPTIMIZE,
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::default()
    };
    for p in [r"[\s\S]?[\s\S]?$", r"[\x00-\xff]*[\s\S]?$"] {
        let re = Regex::new(p.as_bytes(), &options).expect("pattern compiles");
        let limits = MatchLimits {
            match_limit: 2,
            ..MatchLimits::default()
        };
        let got = limited(&re, b"", limits);
        assert_eq!(got, Ok((MatchStatus::Matched, vec![0, 0])), "{p}");
    }
}

// ---- one-step lookaheads (#185) ----
//
// A lookahead whose body is one character test or literal run is decided
// in one step (design 4.3 "Hot path"). Each pattern here is matched
// against the same pattern with the body made general (`|(*FAIL)` adds a
// branch that never matches), which runs the frame-based path: the
// result, the ovector, the mark, the inspected range and every callout's
// position and flags (`BACKTRACK` after a failed assertion) must agree.

/// What a match shows: the outcome (status, mark, start and the leftmost
/// and rightmost units inspected), the ovector, and each callout's
/// number, position and flags.
type Observed = (
    Result<(cg_pcre2::MatchOutcome, Vec<usize>), i32>,
    Vec<(u32, usize, u32)>,
);

struct Recorder(Vec<(u32, usize, u32)>);

impl cg_pcre2::vm::CalloutHandler for Recorder {
    fn callout(&mut self, block: &cg_pcre2::vm::CalloutBlock<'_>) -> i32 {
        self.0
            .push((block.number, block.current_position, block.flags));
        0
    }
}

fn observe(pattern: &str, subject: &[u8], options: u32) -> Observed {
    let re = vm_regex(pattern);
    let mut state = cg_pcre2::MatchState::new();
    let mut ov = vec![usize::MAX; 2 * (re.capture_count() as usize + 1)];
    let mut rec = Recorder(Vec::new());
    let options = MatchOptions {
        options,
        limits: MatchLimits::default(),
    };
    let out = re
        .match_with_callout(subject, 0, &options, &mut state, &mut ov, Some(&mut rec))
        .map(|o| (o, ov.clone()))
        .map_err(|e| e.code);
    (out, rec.0)
}

#[test]
fn one_step_lookaheads_match_the_general_path() {
    let cases: &[(&str, &str, &str)] = &[
        (
            r"\w+(?=@)(?C1)|\w+(?C2)!",
            r"\w+(?=@|(*FAIL))(?C1)|\w+(?C2)!",
            "ab cd! ef@x",
        ),
        (
            r"x(?!y)(?C1)z|x(?=y)(?C2)",
            r"x(?!y|(*FAIL))(?C1)z|x(?=y|(*FAIL))(?C2)",
            "xyxz",
        ),
        (
            r"(?:a(?=a)(?C3))*b",
            r"(?:a(?=a|(*FAIL))(?C3))*b",
            "aaab aac",
        ),
        (
            r"(*MARK:M)a(?=bc)(?C4)|a(?!bd)(?C5).",
            r"(*MARK:M)a(?=bc|(*FAIL))(?C4)|a(?!bd|(*FAIL))(?C5).",
            "abd abe abc",
        ),
        (
            r"(?<n>a)(?=[^a])(?C6)\k<n>?",
            r"(?<n>a)(?=[^a]|(*FAIL))(?C6)\k<n>?",
            "aab",
        ),
        (
            r"(?=.)(?C7)\d(?!\n)",
            r"(?=.|(*FAIL))(?C7)\d(?!\n|(*FAIL))",
            "a\n1\n23",
        ),
        // The failed body of a negative assertion that holds sets
        // `BACKTRACK` for the next callout.
        (r"a(?!b)(?C8)c", r"a(?!b|(*FAIL))(?C8)c", "ac"),
        // A greedy repeat gives back past what fails at once after it
        // without going round the loop (#320).
        (
            r"\w+(?=@example)(?C9)",
            r"\w+(?=@example|(*FAIL))(?C9)",
            "foo bar@exam baz@example.com",
        ),
        (
            r"[a-z]+ing(?C10)",
            r"[a-z]+(?:ing|(*FAIL))(?C10)",
            "rings singing",
        ),
        (r"\w+e(?C11)!", r"\w+(?:e|(*FAIL))(?C11)!", "abcde! eee! xe"),
        (
            r"(?i)[a-z]+E(?C12)\d",
            r"(?i)[a-z]+(?:E|(*FAIL))(?C12)\d",
            "abEcde1 eE9",
        ),
        (
            r"(*UTF).+é(?C13)",
            r"(*UTF).+(?:é|(*FAIL))(?C13)",
            "aébéc\u{e9}x",
        ),
    ];
    use cg_pcre2::options::{NOTEMPTY, PARTIAL_HARD, PARTIAL_SOFT};
    for &(fast, slow, subject) in cases {
        for options in [0, NOTEMPTY, PARTIAL_SOFT, PARTIAL_HARD] {
            assert_eq!(
                observe(fast, subject.as_bytes(), options),
                observe(slow, subject.as_bytes(), options),
                "{fast} on {subject:?}"
            );
        }
    }
}

// ---- one-step lookbehinds (#850) ----
//
// An atomic or negative lookbehind of one length whose body is one
// character test or literal run is decided in one step too
// (`assert::simple_behind`). The general form here keeps the length and
// makes the body a group, `(?:X|X(*FAIL))`, which runs the frame path.

#[test]
fn one_step_lookbehinds_match_the_general_path() {
    let cases: &[(&str, &str, &str)] = &[
        (
            r"(?<=ab)(?C1)c",
            r"(?<=(?:ab|ab(*FAIL)))(?C1)c",
            "abc xbc c bc abcabc",
        ),
        (
            r"(?<!ab)(?C2)c",
            r"(?<!(?:ab|ab(*FAIL)))(?C2)c",
            "abc xbc c bc",
        ),
        // The first callout after a failed body sees `BACKTRACK`.
        (r"(?<!ab)(?C12)c", r"(?<!(?:ab|ab(*FAIL)))(?C12)c", "xbc"),
        (
            r"(?<=\d)(?C3)x|(?<!\d)(?C4)y",
            r"(?<=(?:\d|\d(*FAIL)))(?C3)x|(?<!(?:\d|\d(*FAIL)))(?C4)y",
            "1x ay 2y x",
        ),
        (
            r"(*MARK:M)(?<=a)(?C5)b|(?<!a)(?C6).",
            r"(*MARK:M)(?<=(?:a|a(*FAIL)))(?C5)b|(?<!(?:a|a(*FAIL)))(?C6).",
            "cb ab b",
        ),
        // A subject shorter than the length: the frame path decides.
        (
            r"(?<=abc)(?C7)d|(?<!abc)(?C8)e",
            r"(?<=(?:abc|abc(*FAIL)))(?C7)d|(?<!(?:abc|abc(*FAIL)))(?C8)e",
            "abd d e cd abcd",
        ),
        // A choice before the assertion that the match backtracks into.
        (
            r"(?:a|ab)(?<=b)(?C9)c",
            r"(?:a|ab)(?<=(?:b|b(*FAIL)))(?C9)c",
            "abc ac",
        ),
        (
            r"(*UTF)(?<=é)(?C10)x|(?<!é)(?C11)y",
            r"(*UTF)(?<=(?:é|é(*FAIL)))(?C10)x|(?<!(?:é|é(*FAIL)))(?C11)y",
            "éx ex éy ey",
        ),
    ];
    use cg_pcre2::options::{NOTEMPTY, PARTIAL_HARD, PARTIAL_SOFT};
    for &(fast, slow, subject) in cases {
        for options in [0, NOTEMPTY, PARTIAL_SOFT, PARTIAL_HARD] {
            assert_eq!(
                observe(fast, subject.as_bytes(), options),
                observe(slow, subject.as_bytes(), options),
                "{fast} on {subject:?}"
            );
        }
    }
}

#[test]
fn one_step_lookbehinds_on_invalid_utf_match_the_general_path() {
    // Under PCRE2_NO_UTF_CHECK the step back counts C3 80 80 as one
    // character, and the body decodes C3 80 as U+00C0, ending one unit
    // short of the assertion's start. A fixed-length lookbehind's end is
    // not checked (upstream's OP_REVERSE), so both paths and upstream 10.49
    // hold `(?<=\x{c0})` before the Z, and `(?<!\x{c0})` fails there.
    use cg_pcre2::options::NO_UTF_CHECK;
    let subject = b"\xc3\x80\x80Z";
    for (fast, slow) in [
        (
            r"(*UTF)(?<=\x{c0})(?C1)Z",
            r"(*UTF)(?<=(?:\x{c0}|\x{c0}(*FAIL)))(?C1)Z",
        ),
        (r"(*UTF)(?<=\x{c0})(?C1)Z", r"(*UTF)(*naplb:\x{c0})(?C1)Z"),
        (
            r"(*UTF)(?<!\x{c0})(?C2)Z",
            r"(*UTF)(?<!(?:\x{c0}|\x{c0}(*FAIL)))(?C2)Z",
        ),
    ] {
        assert_eq!(
            observe(fast, subject, NO_UTF_CHECK),
            observe(slow, subject, NO_UTF_CHECK),
            "{fast}"
        );
    }
    let status = |pattern: &str| match observe(pattern, subject, NO_UTF_CHECK).0 {
        Ok((o, ov)) => (o.status, ov[..2].to_vec()),
        Err(e) => panic!("{pattern}: got = error {e}, wanted = an answer"),
    };
    assert_eq!(
        status(r"(*UTF)(?<=\x{c0})Z"),
        (MatchStatus::Matched, vec![3, 4]),
        "positive: got != wanted"
    );
    assert_eq!(
        status(r"(*UTF)(?<!\x{c0})Z").0,
        MatchStatus::NoMatch,
        "negative: got != wanted"
    );
}
