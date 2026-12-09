//! Partial matching (#35, `pcre2partial`): the partial-matching sections of
//! upstream's testinput2 through `Regex`, and hand-built programs through
//! `driver::run` for the items the VM compiler does not compile yet
//! (lookbehind, backreferences) and for the inspected-text bounds.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::driver::{self, MatchReport, Pattern, PatternFacts};
use cg_pcre2::options::{
    CASELESS, ENDANCHORED, MATCH_INVALID_UTF, MULTILINE, NO_UTF_CHECK, NOTEMPTY, NOTEMPTY_ATSTART,
    PARTIAL_HARD, PARTIAL_SOFT, UNSET, UTF,
};
use cg_pcre2::vm::{self, Inst, Look, LookKind, Newline, Program};
use cg_pcre2::{CompileOptions, MatchError, MatchOptions, MatchState, MatchStatus, Regex};

use Inst::*;

const PS: u32 = PARTIAL_SOFT;
const PH: u32 = PARTIAL_HARD;

/// What a match call returned: group 0 of a match, pair 0 of a partial
/// match, or no match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum R {
    M(usize, usize),
    P(usize, usize),
    No,
}

use R::{M, No, P};

fn compile(pattern: &str, options: u32) -> Regex {
    match Regex::new(pattern.as_bytes(), &CompileOptions::with_options(options)) {
        Ok(re) => re,
        Err(e) => panic!("{pattern:?}: {e:?}"),
    }
}

/// Runs `re` on `subject` from `start` with an ovector of three pairs,
/// checking the ovector protocol for partial and failed matches.
fn run_re(re: &Regex, subject: &[u8], start: usize, options: u32) -> R {
    let mut ov = [7usize; 6];
    let mut st = MatchState::new();
    let out = re
        .match_at(
            subject,
            start,
            &MatchOptions::with_options(options),
            &mut st,
            &mut ov,
        )
        .unwrap_or_else(|e| panic!("{subject:?}: {e:?}"));
    match out.status {
        MatchStatus::Matched => M(ov[0], ov[1]),
        MatchStatus::Partial => {
            // Only pair 0 is written; it starts where the attempt started.
            assert_eq!(ov[2..], [7; 4], "{subject:?}");
            assert_eq!(out.startchar, ov[0], "{subject:?}");
            assert_eq!(ov[1], subject.len(), "{subject:?}");
            assert_eq!(out.rightchar, subject.len(), "{subject:?}");
            assert!(out.leftchar <= ov[0], "{subject:?}");
            P(ov[0], ov[1])
        }
        MatchStatus::NoMatch => {
            assert_eq!(ov, [7; 6], "{subject:?}");
            No
        }
    }
}

/// `(pattern, compile options, subject, match options, expected)`, from the
/// partial-matching sections of testinput2 and testoutput2 (the line of the
/// pattern in testinput2 is in the comment).
#[allow(clippy::type_complexity)]
const CASES: &[(&str, u32, &str, u32, R)] = &[
    // 1353
    ("abcde", 0, "ab", PS, P(0, 2)),
    ("abcde", 0, "abc", PS, P(0, 3)),
    ("abcde", 0, "abcd", PS, P(0, 4)),
    ("abcde", 0, "abcde", PS, M(0, 5)),
    ("abcde", 0, "the quick brown abc", PS, P(16, 19)),
    ("abcde", 0, "the quick brown abxyz fox", PS, No),
    // 1362
    (DATE, 0, "13/05/04", PS, M(0, 8)),
    (DATE, 0, "13/5/2004", PS, M(0, 9)),
    (DATE, 0, "1", PS, P(0, 1)),
    (DATE, 0, "1/2", PS, P(0, 3)),
    (DATE, 0, "1/2/0", PS, P(0, 5)),
    (DATE, 0, "1/2/04", PS, M(0, 6)),
    (DATE, 0, "02/1", PS, P(0, 4)),
    (DATE, 0, "", PS, No),
    (DATE, 0, "123", PS, No),
    (DATE, 0, "3/13/04", PS, No),
    (DATE, 0, "02/13", PS, No),
    // 1393
    ("[abc]?123", 0, "123", PS, M(0, 3)),
    ("[abc]?123", 0, "a", PS, P(0, 1)),
    ("[abc]?123", 0, "c12", PS, P(0, 3)),
    ("[abc]?123", 0, "c123", PS, M(0, 4)),
    // 1401
    ("^(?:\\d){3,5}X", 0, "1", PS, P(0, 1)),
    ("^(?:\\d){3,5}X", 0, "1234", PS, P(0, 4)),
    ("^(?:\\d){3,5}X", 0, "12345X", 0, M(0, 6)),
    ("^(?:\\d){3,5}X", 0, "123456", PS, No),
    // 2613: greedy, lazy and possessive repeats
    ("Xa{2,4}b", 0, "X", PS, P(0, 1)),
    ("Xa{2,4}b", 0, "Xaaaa", PS, P(0, 5)),
    ("Xa{2,4}?b", 0, "Xaa", PS, P(0, 3)),
    ("Xa{2,4}?b", 0, "Xaaaa", PS, P(0, 5)),
    ("Xa{2,4}+b", 0, "Xaaaa", PS, P(0, 5)),
    ("X\\d{2,4}b", 0, "X333", PS, P(0, 4)),
    ("X[ab]{2,4}+b", 0, "Xaba", PS, P(0, 4)),
    // 2753: hard prefers the earlier partial match, soft the complete one
    ("dog(sbody)?", 0, "dogs", PS, M(0, 3)),
    ("dog(sbody)?", 0, "dogs", PH, P(0, 4)),
    ("dog(sbody)??", 0, "dogs", PS, M(0, 3)),
    ("dog(sbody)??", 0, "dogs", PH, M(0, 3)),
    ("dog|dogsbody", 0, "dogs", PH, M(0, 3)),
    ("dogsbody|dog", 0, "dogs", PS, M(0, 3)),
    ("dogsbody|dog", 0, "dogs", PH, P(0, 4)),
    // 2769: \b at the end
    ("\\bthe cat\\b", 0, "the cat", PS, M(0, 7)),
    ("\\bthe cat\\b", 0, "the cat", PH, P(0, 7)),
    ("abc", 0, "abc", PS, M(0, 3)),
    ("abc", 0, "abc", PH, M(0, 3)),
    // 2777: \K does not move a partial match's start
    ("abc\\K123", 0, "xyzabc123pqr", 0, M(6, 9)),
    ("abc\\K123", 0, "xyzabc12", PS, P(3, 8)),
    ("abc\\K123", 0, "xyzabc12", PH, P(3, 8)),
    ("\\babc\\b", 0, "+++abc+++", 0, M(3, 6)),
    ("\\babc\\b", 0, "+++ab", PS, P(3, 5)),
    ("\\babc\\b", 0, "+++ab", PH, P(3, 5)),
    // 2984
    ("abcd*", 0, "xxxxabcd", PS, M(4, 8)),
    ("abcd*", 0, "xxxxabcd", PH, P(4, 8)),
    ("abcd*", CASELESS, "XXXXABCD", PH, P(4, 8)),
    ("abc\\d*", 0, "xxxxabc1", PH, P(4, 8)),
    ("abc[de]*", 0, "xxxxabcde", PS, M(4, 9)),
    ("abc[de]*", 0, "xxxxabcde", PH, P(4, 9)),
    // 3167: $, \z, \Z, \b and \B at the end
    ("abc$", 0, "abc", PS, M(0, 3)),
    ("abc$", 0, "abc", PH, P(0, 3)),
    ("abc$", MULTILINE, "abc\n", PH, M(0, 3)),
    ("abc$", MULTILINE, "abc", PH, P(0, 3)),
    ("abc$", MULTILINE, "abc", PS, M(0, 3)),
    ("abc\\z", 0, "abc", PS, M(0, 3)),
    ("abc\\z", 0, "abc", PH, P(0, 3)),
    ("abc\\Z", 0, "abc", PH, P(0, 3)),
    ("abc\\Z", 0, "abc\n", PH, P(0, 4)),
    ("abc\\b", 0, "abc", PS, M(0, 3)),
    ("abc\\b", 0, "abc", PH, P(0, 3)),
    ("abc\\B", 0, "abc", PS, P(0, 3)),
    ("abc\\B", 0, "abc", PH, P(0, 3)),
    ("abc\\B", 0, "abc", 0, No),
    // 3674: \R and CRLF newlines
    ("^\\R", 0, "\r", PS, M(0, 1)),
    ("^\\R", 0, "\r", PH, P(0, 1)),
    ("^\\R{2,3}x", 0, "\r", PS, P(0, 1)),
    ("^\\R{2,3}x", 0, "\r\r\r", PH, P(0, 3)),
    ("^\\R{2,3}?x", 0, "\r\r", PS, P(0, 2)),
    ("^\\R?x", 0, "\r", PH, P(0, 1)),
    ("^\\R+x", 0, "\r\n", PS, P(0, 2)),
    ("^\\R+x", 0, "\rx", 0, M(0, 2)),
    ("(*CRLF)^a$", 0, "a\r", PS, P(0, 2)),
    ("(*CRLF)^a$", MULTILINE, "a\r", PH, P(0, 2)),
    ("(*CRLF)^(a$|a\\r)", 0, "a\r", PS, M(0, 2)),
    ("(*CRLF)^(a$|a\\r)", 0, "a\r", PH, P(0, 2)),
    ("(*CRLF).", 0, "\r", PS, M(0, 1)),
    ("(*CRLF).", 0, "\r", PH, P(0, 1)),
    ("(*CRLF).{2,3}", 0, "\r\r", PS, M(0, 2)),
    ("(*CRLF).{2,3}", 0, "\r\r", PH, P(0, 2)),
    ("(*CRLF).{2,3}?", 0, "\r\r", PH, P(0, 2)),
    ("(*CRLF).{2,3}?", 0, "\r\r\r", PH, M(0, 2)),
    // 5354
    ("123\\Kabc", 0, "xxxx123a", PH, P(4, 8)),
    ("123\\Kabc", 0, "xxxx123a", PS, P(4, 8)),
    // 5609: nothing inspected at the end, no lookbehind, no empty match
    ("(*CRLF).", 0, "", PH, No),
    ("(*CRLF)^X.+?Z", 0, "XY\r", PS, P(0, 3)),
    // pcre2partial: the first partial match wins
    ("123\\w+X|dogY", 0, "abc123dog", PS, P(3, 9)),
    ("123\\w+X|dogY", 0, "abc123dog", PH, P(3, 9)),
    // pcre2partial: both options set, hard wins
    ("dog(sbody)?", 0, "dogs", PS | PH, P(0, 4)),
];

const DATE: &str = "^(0?[1-9]|[12][0-9]|3[01])/(0?[1-9]|1[012])/(20)?\\d\\d$";

#[test]
fn testinput2_partial_sections() {
    for &(pattern, copts, subject, mopts, want) in CASES {
        let re = compile(pattern, copts);
        assert_eq!(
            run_re(&re, subject.as_bytes(), 0, mopts),
            want,
            "/{pattern}/ {subject:?} options {mopts:#x}"
        );
    }
}

#[test]
fn utf_subjects() {
    // testinput5: the partial match covers whole characters.
    let re = compile("\u{123}\u{124}\u{125}", UTF);
    assert_eq!(run_re(&re, "\u{123}\u{124}".as_bytes(), 0, PS), P(0, 4));
    assert_eq!(run_re(&re, "x\u{123}".as_bytes(), 0, PH), P(1, 3));
    let re = compile("\u{100}.\\X", UTF);
    assert_eq!(run_re(&re, "\u{100}\u{101}".as_bytes(), 0, PH), P(0, 4));
    // \X at the end: a combining mark could follow.
    let re = compile("a\\X", UTF);
    assert_eq!(run_re(&re, b"ab", 0, PS), M(0, 2));
    assert_eq!(run_re(&re, b"ab", 0, PH), P(0, 2));
}

#[test]
fn start_offset_and_options() {
    let re = compile("abc", 0);
    assert_eq!(run_re(&re, b"abcab", 1, PS), P(3, 5));
    assert_eq!(run_re(&re, b"abcab", 5, PS), No);
    // The partial start is where the attempt started, even when the
    // start offset is inside the partial match's text.
    let re = compile("a+b", 0);
    assert_eq!(run_re(&re, b"xaaa", 2, PH), P(2, 4));
    // Anchored: only the first position is tried.
    let re = compile("^b", 0);
    assert_eq!(run_re(&re, b"ab", 0, PS), No);
}

#[test]
fn endanchored_is_refused() {
    // Negative: partial matching with PCRE2_ENDANCHORED, from the match
    // options or the pattern, is PCRE2_ERROR_BADOPTION and writes nothing.
    for (copts, mopts) in [
        (0, PS | ENDANCHORED),
        (0, PH | ENDANCHORED),
        (ENDANCHORED, PS),
        (ENDANCHORED, PH),
    ] {
        let re = compile("abc", copts);
        let mut ov = [7usize; 2];
        let r = re.match_at(
            b"ab",
            0,
            &MatchOptions::with_options(mopts),
            &mut MatchState::new(),
            &mut ov,
        );
        assert_eq!(
            r,
            Err(MatchError {
                code: codes::ERROR_BADOPTION,
                offset: 0
            })
        );
        assert_eq!(ov, [7, 7]);
    }
}

#[test]
fn inspected_text_bounds() {
    // \b looks at the character before the match.
    let re = compile("\\bab", 0);
    let mut ov = [UNSET; 2];
    let out = re
        .match_at(
            b"+ab",
            1,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!((out.status, ov), (MatchStatus::Matched, [1, 3]));
    assert_eq!((out.startchar, out.leftchar, out.rightchar), (1, 0, 3));
    // ... and after it: \b peeks at the next character.
    let re = compile("ab\\b", 0);
    let out = re
        .match_at(
            b"ab+",
            0,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!((out.leftchar, out.rightchar), (0, 3));
}

// ---- hand-built programs through the driver ----

/// A hand-built program and its facts.
struct H {
    prog: Program<u8>,
    facts: PatternFacts,
}

fn h(insts: Vec<Inst>, captures: u32, literals: &[&[u8]]) -> H {
    let mut prog = Program::new(insts, captures);
    prog.literals = literals.iter().map(|l| l.to_vec()).collect();
    H {
        prog,
        facts: PatternFacts::default(),
    }
}

impl H {
    fn utf(mut self) -> H {
        self.prog.utf = true;
        self.prog.compile_options |= UTF;
        self
    }

    fn regs(mut self, regs: u32) -> H {
        self.prog.regs = regs;
        self
    }

    fn facts(mut self, facts: PatternFacts) -> H {
        self.facts = facts;
        self
    }

    /// The report and the first two ovector pairs.
    fn report(&self, subject: &[u8], start: usize, options: u32) -> (MatchReport, [usize; 4]) {
        let program = match vm::verify(self.prog.clone()) {
            Ok(p) => p,
            Err(e) => panic!("program rejected: {e:?}"),
        };
        let pattern = Pattern {
            program: &program,
            facts: self.facts,
        };
        let mut ov = [7usize; 4];
        let r = driver::run(
            &pattern,
            subject,
            start,
            &MatchOptions::with_options(options),
            &mut vm::MatchState::new(),
            &mut ov,
            None,
        );
        match r {
            Ok(rep) => (rep, ov),
            Err(e) => panic!("{subject:?}: {e:?}"),
        }
    }

    fn run(&self, subject: &[u8], options: u32) -> R {
        let (rep, ov) = self.report(subject, 0, options);
        match rep.status {
            MatchStatus::Matched => M(ov[0], ov[1]),
            MatchStatus::Partial => {
                assert_eq!(rep.rc(2), codes::ERROR_PARTIAL);
                assert_eq!(ov[2..], [7, 7]);
                P(ov[0], ov[1])
            }
            MatchStatus::NoMatch => No,
        }
    }
}

fn behind(min: u32, max: u32, end: u32) -> Inst {
    LookStart {
        look: Look {
            kind: LookKind::Behind { min, max },
            negated: false,
            atomic: true,
        },
        end,
        cond_no: None,
    }
}

const A: u32 = b'a' as u32;
const B: u32 = b'b' as u32;
const C: u32 = b'c' as u32;

#[test]
fn lookbehind_sets_the_leftmost_inspected_unit() {
    // testinput2 2783: /(?<=abc)123/
    let x = h(
        vec![behind(3, 3, 2), Literal(0), LookEnd, Literal(1), Match],
        0,
        &[b"abc", b"123"],
    );
    assert_eq!(x.run(b"xyzabc123pqr", 0), M(6, 9));
    for o in [PS, PH] {
        let (rep, ov) = x.report(b"xyzabc12", 0, o);
        assert_eq!(rep.status, MatchStatus::Partial);
        assert_eq!(ov[..2], [6, 8]);
        assert_eq!((rep.startchar, rep.leftchar, rep.rightchar), (6, 3, 8));
    }
    // A match reports how far back the lookbehind looked.
    let (rep, _) = x.report(b"xyzabc123pqr", 0, 0);
    assert_eq!((rep.startchar, rep.leftchar, rep.rightchar), (6, 3, 9));
    // testinput2 3162: /(?<=abc)def/ gives an empty partial match at the
    // end: the lookbehind inspected the characters before it.
    let y = h(
        vec![behind(3, 3, 2), Literal(0), LookEnd, Literal(1), Match],
        0,
        &[b"abc", b"def"],
    );
    let (rep, ov) = y.report(b"abc", 0, PH);
    assert_eq!(
        (rep.status, ov[..2].to_vec()),
        (MatchStatus::Partial, vec![3, 3])
    );
    assert_eq!(rep.leftchar, 0);
}

#[test]
fn nested_lookbehind() {
    // testinput2 6117: /(?<=(?<=a)b)c.*/
    let x = h(
        vec![
            behind(1, 1, 5),
            behind(1, 1, 3),
            Char(A),
            LookEnd,
            Char(B),
            LookEnd,
            Char(C),
            Split {
                first: 8,
                second: 10,
            },
            AnyNotNewline,
            Jump(7),
            Match,
        ],
        0,
        &[],
    );
    let (rep, ov) = x.report(b"abc", 0, PH);
    assert_eq!(
        (rep.status, ov[..2].to_vec()),
        (MatchStatus::Partial, vec![2, 3])
    );
    assert_eq!(rep.leftchar, 0);
    assert_eq!(x.run(b"xbc", PH), No);
    assert_eq!(x.run(b"abc", PS), M(2, 3));
}

#[test]
fn empty_partial_needs_a_lookbehind_or_an_empty_match() {
    // c*(?<=b): at the end of "ab", c* needs a character before anything
    // was inspected.
    let insts = vec![
        Split {
            first: 1,
            second: 3,
        },
        Char(C),
        Jump(0),
        behind(1, 1, 5),
        Char(B),
        LookEnd,
        Match,
    ];
    // Without PCRE2_INFO_MAXLOOKBEHIND or MATCHEMPTY the end does not
    // count there, so the lookbehind matches.
    let plain = h(insts.clone(), 0, &[]);
    assert_eq!(plain.run(b"ab", PH), M(2, 2));
    // testinput2 6216: with them it does (upstream's allowemptypartial).
    for facts in [
        PatternFacts {
            max_lookbehind: 1,
            ..PatternFacts::default()
        },
        PatternFacts {
            match_empty: true,
            ..PatternFacts::default()
        },
    ] {
        let x = h(insts.clone(), 0, &[]).facts(facts);
        assert_eq!(x.run(b"ab", PH), P(2, 2));
        assert_eq!(x.run(b"ab", PS), M(2, 2));
        assert_eq!(x.run(b"abc", PH), P(2, 3));
        assert_eq!(x.run(b"abc", PS), M(2, 2));
    }
}

#[test]
fn notempty_turns_an_empty_match_into_a_partial_one() {
    // a*: the empty match at the end is refused, and the end was reached.
    let x = h(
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
        &[],
    )
    .facts(PatternFacts {
        match_empty: true,
        ..PatternFacts::default()
    });
    assert_eq!(x.run(b"b", PS), M(0, 0));
    assert_eq!(x.run(b"b", PS | NOTEMPTY), P(1, 1));
    assert_eq!(x.run(b"b", PH | NOTEMPTY), P(1, 1));
    assert_eq!(x.run(b"b", NOTEMPTY), No);
    assert_eq!(x.run(b"", PS | NOTEMPTY_ATSTART), P(0, 0));
    // A non-empty match still wins under soft partial matching.
    assert_eq!(x.run(b"ba", PS | NOTEMPTY), M(1, 2));
    assert_eq!(x.run(b"ba", PH | NOTEMPTY), P(1, 2));
}

#[test]
fn backreferences() {
    // testinput2 3615: /(..)\1/
    let pair = |caseless| {
        h(
            vec![
                RegSavePos { reg: 0 },
                AnyNotNewline,
                AnyNotNewline,
                Capture { group: 1, reg: 0 },
                Backref { group: 1, caseless },
                Match,
            ],
            1,
            &[],
        )
        .regs(1)
    };
    let x = pair(false);
    assert_eq!(x.run(b"ab", PS), P(0, 2));
    assert_eq!(x.run(b"aba", PS), P(0, 3));
    assert_eq!(x.run(b"abab", PS), M(0, 4));
    assert_eq!(x.run(b"abx", PS), P(1, 3));
    assert_eq!(x.run(b"abx", 0), No);
    // Without partial matching, a reference past the end fails without
    // reading what is left; with it, what is left decides.
    assert_eq!(x.run(b"aba", 0), No);
    assert_eq!(x.run(b"aba", PH), P(0, 3));
    assert_eq!(x.run(b"abb", PH), P(1, 3));
    // testinput2 3620: /(..)\1/i
    let y = pair(true);
    assert_eq!(y.run(b"abA", PS), P(0, 3));
    assert_eq!(y.run(b"aBAb", PS), M(0, 4));
    // UTF caseless compares per character.
    let z = pair(true).utf();
    assert_eq!(z.run("\u{e9}\u{e8}\u{c9}".as_bytes(), PS), P(0, 6));
    assert_eq!(z.run("\u{e9}\u{e8}\u{c9}\u{c8}".as_bytes(), PS), M(0, 8));
}

#[test]
fn literal_runs() {
    // A run cut between two characters is a partial match.
    let x = h(vec![Literal(0), Match], 0, &["a\u{e9}".as_bytes()]).utf();
    assert_eq!(x.run(b"a", PS), P(0, 1));
    assert_eq!(x.run(b"xa", PH), P(1, 2));
    // Upstream matches a character whole, so one cut inside a character
    // (only possible with PCRE2_NO_UTF_CHECK) is no match.
    assert_eq!(x.run(b"a\xc3", PS | NO_UTF_CHECK), No);
    // Outside UTF mode every unit is a character.
    let y = h(vec![Literal(0), Match], 0, &[b"abc"]);
    assert_eq!(y.run(b"xab", PS), P(1, 3));
    assert_eq!(y.run(b"xabd", PS), No);
}

#[test]
fn crlf_newlines() {
    // (*CRLF)\Z: a CR at the end could start the final newline.
    let mut x = h(
        vec![Char(A), Assert(vm::Anchor::SubjectEndOrNewline), Match],
        0,
        &[],
    );
    x.prog.newline = Newline::CrLf;
    assert_eq!(x.run(b"a\r", PS), P(0, 2));
    assert_eq!(x.run(b"a\r\n", PH), P(0, 3));
    assert_eq!(x.run(b"a\rb", PS), No);
    // Not for a newline convention without a two-unit newline.
    x.prog.newline = Newline::Cr;
    assert_eq!(x.run(b"a\r", PS), M(0, 1));
}

#[test]
fn invalid_utf_fragments() {
    // abc with MATCH_INVALID_UTF (testinput10 515): a partial match is
    // reported only at the end of the subject.
    let mut x = h(vec![Literal(0), Match], 0, &[b"abc"]).utf();
    x.prog.compile_options |= MATCH_INVALID_UTF;
    assert_eq!(x.run(b"ab\x80ab", PH), P(3, 5));
    assert_eq!(x.run(b"ab\x80cdef", PH), No);
    assert_eq!(x.run(b"ab\x80cdef", PS), No);
    // .a (testinput10 520): the last fragment's partial match.
    let mut y = h(vec![AnyNotNewline, Char(A), Match], 0, &[]).utf();
    y.prog.compile_options |= MATCH_INVALID_UTF;
    assert_eq!(y.run(b"ab", PH), P(1, 2));
    assert_eq!(y.run(b"b\xf0\x91\x88b", PS), P(4, 5));
    assert_eq!(y.run(b"b\x80", PS), No);
    assert_eq!(y.run(b"b\xf0\x91\x88", PH), No);
}

// testinput15:246: a literal that fails inside a negative lookahead still
// inspected the text up to and including the first unit that differs (as
// upstream's OP_CHAR items, which move past each unit they compare), or up
// to the end of the subject.
#[test]
fn failed_literal_inspects_up_to_the_difference() {
    let co = CompileOptions {
        extra_options: cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::default()
    };
    let bounds = |pattern: &str, subject: &[u8]| {
        let re = Regex::new(pattern.as_bytes(), &co).unwrap_or_else(|e| panic!("{e:?}"));
        let mut ov = [UNSET; 2];
        let out = re
            .match_at(
                subject,
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(out.status, MatchStatus::Matched, "{pattern} {subject:?}");
        (ov, out.leftchar, out.rightchar)
    };
    assert_eq!(bounds("b(?<!ax)(?!cx)", b"abc"), ([1, 2], 0, 3));
    assert_eq!(bounds("b(?<!ax)(?!cx)", b"abcz"), ([1, 2], 0, 4));
    assert_eq!(bounds("b(?!cxy)", b"bczzz"), ([0, 1], 0, 3));
    // UTF: the differing unit of a multi-unit character counts; a
    // character that does not fit before the end is not compared.
    let utf = "(*UTF)b(?!c\\x{e9})";
    assert_eq!(bounds(utf, "bc\u{e8}".as_bytes()), ([0, 1], 0, 4));
    assert_eq!(bounds(utf, b"bc"), ([0, 1], 0, 2));
}
