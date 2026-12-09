//! The match driver (#19): hand-built programs through `driver::run`, for
//! every match option, the UTF subject checks, the newline-aware advance,
//! the empty-match rules, `\K` and the ovector protocol.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::driver::{self, MatchReport, Pattern, PatternFacts};
use cg_pcre2::options::{
    ANCHORED, ENDANCHORED, FIRSTLINE, MATCH_INVALID_UTF, NO_UTF_CHECK, NOTBOL, NOTEMPTY,
    NOTEMPTY_ATSTART, NOTEOL, PARTIAL_HARD, PARTIAL_SOFT, UNSET, USE_OFFSET_LIMIT, UTF,
};
use cg_pcre2::vm::{self, Anchor, Inst, MatchState, Newline, Program, VerifiedProgram};
use cg_pcre2::{MatchError, MatchOptions, MatchStatus};

use Inst::*;

const A: u32 = b'a' as u32;
const B: u32 = b'b' as u32;
const C: u32 = b'c' as u32;
const CR: u32 = 0x0d;

/// A program builder with the knobs the driver reads.
struct P {
    prog: Program<u8>,
    facts: PatternFacts,
}

fn p(insts: Vec<Inst>, captures: u32) -> P {
    P {
        prog: Program::new(insts, captures),
        facts: PatternFacts::default(),
    }
}

/// A program matching the literal `lit` (code units, so UTF mode never
/// decodes).
fn lit(lit: &[u8]) -> P {
    let mut x = p(vec![Literal(0), Match], 0);
    x.prog.literals.push(lit.to_vec());
    x
}

impl P {
    fn opts(mut self, compile_options: u32) -> P {
        self.prog.compile_options |= compile_options;
        if compile_options & (UTF | MATCH_INVALID_UTF) != 0 {
            self.prog.utf = true;
        }
        self
    }

    fn newline(mut self, nl: Newline) -> P {
        self.prog.newline = nl;
        self
    }

    fn facts(mut self, f: PatternFacts) -> P {
        self.facts = f;
        self
    }

    fn verified(&self) -> VerifiedProgram<u8> {
        match vm::verify(self.prog.clone()) {
            Ok(v) => v,
            Err(e) => panic!("program rejected: {e:?}"),
        }
    }

    /// Runs the driver with an ovector of `pairs` pairs (filled with 7s).
    fn run_ov(
        &self,
        subject: &[u8],
        start: usize,
        options: &MatchOptions,
        pairs: usize,
    ) -> (Result<MatchReport, MatchError>, Vec<usize>) {
        let program = self.verified();
        let pattern = Pattern {
            program: &program,
            facts: self.facts,
        };
        let mut state = MatchState::new();
        let mut ov = vec![7usize; pairs * 2];
        let r = driver::run(&pattern, subject, start, options, &mut state, &mut ov, None);
        (r, ov)
    }

    /// Group 0 of the match, `None` for no match; panics on an error.
    fn find_with(
        &self,
        subject: &[u8],
        start: usize,
        options: &MatchOptions,
    ) -> Option<[usize; 2]> {
        let (r, ov) = self.run_ov(subject, start, options, 4);
        match r {
            Ok(rep) if rep.status == MatchStatus::Matched => Some([ov[0], ov[1]]),
            Ok(rep) if rep.status == MatchStatus::NoMatch => {
                assert_eq!(ov, [7; 8], "no match must leave the ovector alone");
                None
            }
            other => panic!("unexpected result {other:?}"),
        }
    }

    fn find_at(&self, subject: &[u8], start: usize, options: u32) -> Option<[usize; 2]> {
        self.find_with(subject, start, &MatchOptions::with_options(options))
    }

    fn find(&self, subject: &[u8]) -> Option<[usize; 2]> {
        self.find_at(subject, 0, 0)
    }

    /// The error a run returns.
    fn error(&self, subject: &[u8], start: usize, options: &MatchOptions) -> MatchError {
        let (r, ov) = self.run_ov(subject, start, options, 2);
        assert_eq!(ov, [7; 4], "an error must leave the ovector alone");
        match r {
            Err(e) => e,
            Ok(rep) => panic!("expected an error, got {rep:?}"),
        }
    }
}

fn err(code: i32, offset: usize) -> MatchError {
    MatchError { code, offset }
}

fn opts(options: u32) -> MatchOptions {
    MatchOptions::with_options(options)
}

// ---- start positions and anchoring ----

#[test]
fn unanchored_search_and_startchar() {
    let x = p(vec![Char(B), Match], 0);
    let (r, ov) = x.run_ov(b"abc", 0, &opts(0), 1);
    let rep = r.unwrap();
    assert_eq!(rep.status, MatchStatus::Matched);
    assert_eq!((rep.captures, rep.startchar, rep.rc(1)), (1, 1, 1));
    assert_eq!(ov, [1, 2]);
    assert_eq!(x.find_at(b"abcb", 2, 0), Some([3, 4]));
    assert_eq!(x.find(b"xyz"), None);
    // Empty subject, empty match at the end.
    assert_eq!(p(vec![Match], 0).find(b""), Some([0, 0]));
    assert_eq!(p(vec![Match], 0).find_at(b"ab", 2, 0), Some([2, 2]));
}

#[test]
fn anchored_by_option_or_pattern() {
    let x = p(vec![Char(B), Match], 0);
    assert_eq!(x.find_at(b"abc", 0, ANCHORED), None);
    assert_eq!(x.find_at(b"abc", 1, ANCHORED), Some([1, 2]));
    let y = p(vec![Char(B), Match], 0).opts(ANCHORED);
    assert_eq!(y.find(b"abc"), None);
    assert_eq!(y.find(b"bc"), Some([0, 1]));
}

#[test]
fn endanchored_by_option_or_pattern() {
    let x = p(vec![Char(B), Match], 0);
    assert_eq!(x.find_at(b"abcb", 0, ENDANCHORED), Some([3, 4]));
    assert_eq!(x.find_at(b"abc", 0, ENDANCHORED), None);
    let y = p(vec![Char(B), Match], 0).opts(ENDANCHORED);
    assert_eq!(y.find(b"abcb"), Some([3, 4]));
    assert_eq!(y.find(b"bc"), None);
    // Both anchors: the whole rest of the subject.
    assert_eq!(x.find_at(b"b", 0, ANCHORED | ENDANCHORED), Some([0, 1]));
    assert_eq!(x.find_at(b"bb", 0, ANCHORED | ENDANCHORED), None);
}

#[test]
fn backslash_g_is_the_start_offset() {
    // \Gb
    let x = p(vec![Assert(Anchor::MatchStart), Char(B), Match], 0);
    assert_eq!(x.find_at(b"bbb", 1, 0), Some([1, 2]));
    assert_eq!(x.find_at(b"abb", 0, 0), None);
    assert_eq!(x.find_at(b"abb", 2, 0), Some([2, 3]));
}

#[test]
fn notbol_and_noteol() {
    // ^a and a$
    let circ = p(vec![Assert(Anchor::Circ), Char(A), Match], 0);
    assert_eq!(circ.find(b"a"), Some([0, 1]));
    assert_eq!(circ.find_at(b"a", 0, NOTBOL), None);
    let dollar = p(
        vec![Char(A), Assert(Anchor::Dollar { endonly: false }), Match],
        0,
    );
    assert_eq!(dollar.find(b"ba"), Some([1, 2]));
    assert_eq!(dollar.find_at(b"ba", 0, NOTEOL), None);
    // \A ignores NOTBOL.
    let sod = p(vec![Assert(Anchor::SubjectStart), Char(A), Match], 0);
    assert_eq!(sod.find_at(b"a", 0, NOTBOL), Some([0, 1]));
}

#[test]
fn firstline_stops_at_the_first_newline() {
    let x = lit(b"b").opts(FIRSTLINE);
    assert_eq!(x.find(b"a\nb"), None);
    assert_eq!(x.find(b"ab\nb"), Some([1, 2]));
    // A match may continue over the newline.
    assert_eq!(lit(b"a\nb").opts(FIRSTLINE).find(b"xa\nb"), Some([1, 4]));
    assert_eq!(lit(b"b").find(b"a\nb"), Some([2, 3]));
    // Under CRLF a lone LF is not a newline.
    let crlf = lit(b"b").opts(FIRSTLINE).newline(Newline::CrLf);
    assert_eq!(crlf.find(b"a\nb"), Some([2, 3]));
    assert_eq!(crlf.find(b"a\r\nb"), None);
    // FIRSTLINE does nothing when anchored.
    assert_eq!(x.find_at(b"\nb", 1, ANCHORED), Some([1, 2]));
}

// ---- offset limit ----

#[test]
fn offset_limit() {
    let x = lit(b"b").opts(USE_OFFSET_LIMIT);
    let limited = |n: usize| {
        let mut o = MatchOptions::default();
        o.limits.offset_limit = n;
        o
    };
    assert_eq!(x.find_with(b"aab", 0, &limited(1)), None);
    assert_eq!(x.find_with(b"aab", 0, &limited(2)), Some([2, 3]));
    // The limit can be past the end.
    assert_eq!(x.find_with(b"aab", 0, &limited(100)), Some([2, 3]));
    // It limits starts, not ends.
    assert_eq!(
        lit(b"ab")
            .opts(USE_OFFSET_LIMIT)
            .find_with(b"ab", 0, &limited(0)),
        Some([0, 2])
    );
    // Negative: a limit without USE_OFFSET_LIMIT.
    assert_eq!(
        lit(b"b").error(b"aab", 0, &limited(1)),
        err(codes::ERROR_BADOFFSETLIMIT, 0)
    );
}

// ---- argument checks ----

#[test]
fn argument_checks() {
    let x = lit(b"a");
    // Negative: start offset past the end.
    assert_eq!(x.error(b"abc", 4, &opts(0)), err(codes::ERROR_BADOFFSET, 0));
    assert_eq!(x.error(b"", 1, &opts(0)), err(codes::ERROR_BADOFFSET, 0));
    assert_eq!(
        x.error(b"abc", usize::MAX, &opts(0)),
        err(codes::ERROR_BADOFFSET, 0)
    );
    // Negative: unknown option bits come first.
    assert_eq!(
        x.error(b"abc", 4, &opts(0x8000)),
        err(codes::ERROR_BADOPTION, 0)
    );
    assert_eq!(
        x.error(b"abc", 0, &opts(UTF)),
        err(codes::ERROR_BADOPTION, 0)
    );
    // Negative: partial matching with end-anchoring is refused, from the
    // options or from the pattern.
    for partial in [PARTIAL_SOFT, PARTIAL_HARD, PARTIAL_SOFT | PARTIAL_HARD] {
        assert_eq!(
            x.error(b"abc", 0, &opts(partial | ENDANCHORED)),
            err(codes::ERROR_BADOPTION, 0)
        );
        assert_eq!(
            lit(b"a").opts(ENDANCHORED).error(b"abc", 0, &opts(partial)),
            err(codes::ERROR_BADOPTION, 0)
        );
    }
}

// ---- newline- and UTF-aware advance ----

#[test]
fn crlf_advance() {
    // [^\r]: fails at the CR, would match the LF.
    let x = |nl| p(vec![NotChar(CR), Match], 0).newline(nl);
    for nl in [Newline::CrLf, Newline::Any, Newline::AnyCrLf] {
        assert_eq!(x(nl).find(b"\r\n"), None, "{nl:?}");
        assert_eq!(x(nl).find(b"\r\nb"), Some([2, 3]), "{nl:?}");
        // The start offset itself is always tried.
        assert_eq!(x(nl).find_at(b"\r\n", 1, 0), Some([1, 2]), "{nl:?}");
        // Not when the pattern has an explicit CR or LF.
        let explicit = x(nl).facts(PatternFacts {
            has_cr_or_lf: true,
            ..PatternFacts::default()
        });
        assert_eq!(explicit.find(b"\r\n"), Some([1, 2]), "{nl:?}");
    }
    for nl in [Newline::Lf, Newline::Cr, Newline::Nul] {
        assert_eq!(x(nl).find(b"\r\n"), Some([1, 2]), "{nl:?}");
    }
}

#[test]
fn utf_advance_skips_continuation_units() {
    // "\xa9b": the tail of é and a b. Without UTF the second unit of é is a
    // start position; with UTF it is not.
    let subject = "éb".as_bytes();
    assert_eq!(lit(b"\xa9b").find(subject), Some([1, 3]));
    assert_eq!(lit(b"\xa9b").opts(UTF).find(subject), None);
    assert_eq!(lit(b"b").opts(UTF).find(subject), Some([2, 3]));
    // . matches a whole character.
    assert_eq!(p(vec![Any, Match], 0).opts(UTF).find(subject), Some([0, 2]));
}

// ---- empty matches ----

#[test]
fn empty_match_rules() {
    // a?
    let x = p(
        vec![
            Split {
                first: 1,
                second: 2,
            },
            Char(A),
            Match,
        ],
        0,
    );
    assert_eq!(x.find(b"bab"), Some([0, 0]));
    assert_eq!(x.find_at(b"bab", 0, NOTEMPTY), Some([1, 2]));
    assert_eq!(x.find_at(b"bab", 0, NOTEMPTY_ATSTART), Some([1, 2]));
    // NOTEMPTY_ATSTART allows an empty match after the start offset.
    assert_eq!(x.find_at(b"bb", 0, NOTEMPTY), None);
    assert_eq!(x.find_at(b"bb", 0, NOTEMPTY_ATSTART), Some([1, 1]));
    assert_eq!(x.find_at(b"bb", 1, NOTEMPTY_ATSTART), Some([2, 2]));
    assert_eq!(x.find_at(b"bb", 2, NOTEMPTY_ATSTART), None);
    // (*NOTEMPTY) and (*NOTEMPTY_ATSTART) in the pattern act the same.
    let ne = |notempty, notempty_atstart| {
        p(
            vec![
                Split {
                    first: 1,
                    second: 2,
                },
                Char(A),
                Match,
            ],
            0,
        )
        .facts(PatternFacts {
            notempty,
            notempty_atstart,
            ..PatternFacts::default()
        })
    };
    assert_eq!(ne(true, false).find(b"bb"), None);
    assert_eq!(ne(false, true).find(b"bb"), Some([1, 1]));
}

// ---- \K ----

#[test]
fn backslash_k_reporting() {
    // a\Kb
    let x = p(vec![Char(A), SetStart, Char(B), Match], 0);
    let (r, ov) = x.run_ov(b"xab", 0, &opts(0), 1);
    let rep = r.unwrap();
    assert_eq!(ov, [2, 3]);
    assert_eq!(rep.startchar, 1);
    // a\K: an empty reported match is subject to NOTEMPTY ...
    let y = p(vec![Char(A), SetStart, Match], 0);
    assert_eq!(y.find(b"ba"), Some([2, 2]));
    assert_eq!(y.find_at(b"ba", 0, NOTEMPTY), None);
    // ... and NOTEMPTY_ATSTART compares the reported start with the start
    // offset, so it is allowed here.
    let (r, ov) = y.run_ov(b"ba", 0, &opts(NOTEMPTY_ATSTART), 1);
    assert_eq!(ov, [2, 2]);
    assert_eq!(r.unwrap().startchar, 1);
}

// ---- the ovector ----

#[test]
fn ovector_protocol() {
    // (a)|(b): group 1 or group 2.
    let mut x = p(
        vec![
            Split {
                first: 1,
                second: 5,
            },
            RegSavePos { reg: 0 },
            Char(A),
            Capture { group: 1, reg: 0 },
            Jump(8),
            RegSavePos { reg: 0 },
            Char(B),
            Capture { group: 2, reg: 0 },
            Match,
        ],
        2,
    );
    x.prog.regs = 1;

    // Gap: group 1 unset, group 2 set.
    let (r, ov) = x.run_ov(b"b", 0, &opts(0), 4);
    let rep = r.unwrap();
    assert_eq!((rep.captures, rep.rc(4)), (3, 3));
    assert_eq!(ov, [0, 1, UNSET, UNSET, 0, 1, 7, 7]);

    // Trailing unset group: written as UNSET up to the group count; pairs
    // beyond it are untouched.
    let (r, ov) = x.run_ov(b"a", 0, &opts(0), 4);
    let rep = r.unwrap();
    assert_eq!((rep.captures, rep.rc(4)), (2, 2));
    assert_eq!(ov, [0, 1, 0, 1, UNSET, UNSET, 7, 7]);

    // Too small: rc 0, the pairs that fit are still written.
    let (r, ov) = x.run_ov(b"b", 0, &opts(0), 2);
    let rep = r.unwrap();
    assert_eq!((rep.captures, rep.rc(2)), (3, 0));
    assert_eq!(ov, [0, 1, UNSET, UNSET]);
    let (r, ov) = x.run_ov(b"a", 0, &opts(0), 2);
    assert_eq!(r.unwrap().rc(2), 2);
    assert_eq!(ov, [0, 1, 0, 1]);

    // An empty ovector: nothing written, rc 0.
    let (r, ov) = x.run_ov(b"a", 0, &opts(0), 0);
    assert_eq!(r.unwrap().rc(0), 0);
    assert!(ov.is_empty());

    // No match: nothing written.
    let (r, ov) = x.run_ov(b"c", 0, &opts(0), 4);
    let rep = r.unwrap();
    assert_eq!(rep.status, MatchStatus::NoMatch);
    assert_eq!(rep.rc(4), codes::ERROR_NOMATCH);
    assert_eq!(ov, [7; 8]);
}

// ---- limits ----

#[test]
fn limits_apply_per_start_position() {
    // Each attempt charges one match call; the count restarts per start.
    let x = p(vec![Char(B), Match], 0);
    let mut o = MatchOptions::default();
    o.limits.match_limit = 1;
    assert_eq!(x.find_with(b"xxxxb", 0, &o), Some([4, 5]));
    o.limits.match_limit = 0;
    assert_eq!(x.error(b"xb", 0, &o), err(codes::ERROR_MATCHLIMIT, 0));
    // (*LIMIT_MATCH=0) in the pattern lowers the context's limit.
    let y = p(vec![Char(B), Match], 0).facts(PatternFacts {
        match_limit: Some(0),
        ..PatternFacts::default()
    });
    assert_eq!(y.error(b"b", 0, &opts(0)), err(codes::ERROR_MATCHLIMIT, 0));
    // ... but cannot raise it.
    let z = p(vec![Char(B), Match], 0).facts(PatternFacts {
        match_limit: Some(100),
        ..PatternFacts::default()
    });
    assert_eq!(z.error(b"b", 0, &o), err(codes::ERROR_MATCHLIMIT, 0));
    // A heap limit of 0 always trips.
    let h = p(vec![Char(B), Match], 0).facts(PatternFacts {
        heap_limit: Some(0),
        ..PatternFacts::default()
    });
    assert_eq!(h.error(b"b", 0, &opts(0)), err(codes::ERROR_HEAPLIMIT, 0));
}

// ---- UTF subject checks ----

#[test]
fn invalid_utf_subjects_report_code_and_offset() {
    let x = lit(b"a").opts(UTF);
    let cases: &[(&[u8], i32, usize)] = &[
        (b"ab\xff", codes::ERROR_UTF8_ERR21, 2),
        (b"a\xc3", codes::ERROR_UTF8_ERR1, 1),
        (b"a\xe2\x82", codes::ERROR_UTF8_ERR1, 1),
        (b"a\xf0\x9f", codes::ERROR_UTF8_ERR2, 1),
        (b"xx\xc3a", codes::ERROR_UTF8_ERR6, 2),
        (b"\xc0\x80", codes::ERROR_UTF8_ERR15, 0),
        (b"a\xed\xa0\x80", codes::ERROR_UTF8_ERR14, 1),
        (b"a\xf4\x90\x80\x80", codes::ERROR_UTF8_ERR13, 1),
        (b"\x80", codes::ERROR_UTF8_ERR20, 0),
        (b"a\x80", codes::ERROR_UTF8_ERR20, 1),
        (b"a\xfe", codes::ERROR_UTF8_ERR21, 1),
    ];
    for &(subject, code, offset) in cases {
        assert_eq!(
            x.error(subject, 0, &opts(0)),
            err(code, offset),
            "{subject:x?}"
        );
    }
    // Errors after the start offset are found too.
    assert_eq!(
        x.error(b"abc\xff", 1, &opts(0)),
        err(codes::ERROR_UTF8_ERR21, 3)
    );
}

#[test]
fn utf_check_covers_the_lookbehind_region() {
    let lb = |n| {
        lit(b"a").opts(UTF).facts(PatternFacts {
            max_lookbehind: n,
            ..PatternFacts::default()
        })
    };
    // No lookbehind: bytes before the start offset are not checked.
    assert_eq!(lb(0).find_at(b"\xffabc", 1, 0), Some([1, 2]));
    assert_eq!(
        lb(1).error(b"\xffabc", 1, &opts(0)),
        err(codes::ERROR_UTF8_ERR21, 0)
    );
    // Characters, not units: one character back from 3 is é at 1, two
    // reach the bad byte.
    let subject = b"\xff\xc3\xa9a";
    assert_eq!(lb(1).find_at(subject, 3, 0), Some([3, 4]));
    assert_eq!(
        lb(2).error(subject, 3, &opts(0)),
        err(codes::ERROR_UTF8_ERR21, 0)
    );
}

#[test]
fn start_offset_inside_a_character() {
    let x = lit(b"b").opts(UTF);
    let subject = "éb".as_bytes();
    // Negative: a nonzero start on a continuation unit.
    assert_eq!(
        x.error(subject, 1, &opts(0)),
        err(codes::ERROR_BADUTFOFFSET, 0)
    );
    // Offset 0 on a continuation unit is an isolated 0x80-style byte.
    assert_eq!(
        x.error(b"\xa9b", 0, &opts(0)),
        err(codes::ERROR_UTF8_ERR20, 0)
    );
    // A start at the end is fine.
    assert_eq!(x.find_at(subject, 3, 0), None);
    assert_eq!(x.find_at(subject, 2, 0), Some([2, 3]));
}

#[test]
fn no_utf_check_is_defined_behaviour() {
    // Negative: invalid input with NO_UTF_CHECK returns a result.
    let x = lit(b"b").opts(UTF);
    assert_eq!(x.find_at(b"a\xffb", 0, NO_UTF_CHECK), Some([2, 3]));
    assert_eq!(x.find_at(b"\xc3", 0, NO_UTF_CHECK), None);
    // A start inside a character is not refused.
    assert_eq!(
        lit(b"\xa9")
            .opts(UTF)
            .find_at("é".as_bytes(), 1, NO_UTF_CHECK),
        Some([1, 2])
    );
    // Every subject, start and option mix: a result or an error code,
    // never a panic, and any match lies inside the subject.
    let subjects: &[&[u8]] = &[
        b"",
        b"\x80",
        b"\xff\xfe",
        b"a\xc3",
        b"\xe2\x82",
        b"\xf0\x9f\x98",
        b"\xc3\xa9\x80b\xed\xa0\x80",
        b"\r\n\xc2\x85\xe2\x80\xa8b",
        b"\xf8\x88\x80\x80\x80a",
    ];
    let programs = [
        lit(b"b"),
        p(vec![Any, Match], 0),
        p(vec![AnyNotNewline, Match], 0),
        p(vec![Assert(Anchor::Dollar { endonly: false }), Match], 0),
        p(
            vec![
                Split {
                    first: 1,
                    second: 2,
                },
                Char(B),
                Match,
            ],
            0,
        ),
        p(vec![Char(C), Match], 0),
    ];
    for prog in programs {
        for flags in [UTF, UTF | MATCH_INVALID_UTF] {
            for nl in [Newline::Lf, Newline::Any, Newline::CrLf] {
                let prog = P {
                    prog: Program {
                        compile_options: flags,
                        utf: true,
                        newline: nl,
                        ..prog.prog.clone()
                    },
                    facts: PatternFacts {
                        max_lookbehind: 2,
                        ..PatternFacts::default()
                    },
                };
                for subject in subjects {
                    for start in 0..=subject.len() {
                        for o in [0, NO_UTF_CHECK, NO_UTF_CHECK | NOTEMPTY, ANCHORED] {
                            let (r, ov) = prog.run_ov(subject, start, &opts(o), 2);
                            match r {
                                Ok(rep) if rep.status == MatchStatus::Matched => {
                                    assert!(ov[0] <= subject.len() && ov[1] <= subject.len());
                                    assert!(rep.startchar >= start);
                                }
                                Ok(_) => {}
                                Err(e) => assert!(e.code < 0 && e.offset <= subject.len()),
                            }
                        }
                    }
                }
            }
        }
    }
}

// ---- PCRE2_MATCH_INVALID_UTF ----

#[test]
fn match_invalid_utf_matches_fragments() {
    let x = |l: &[u8]| lit(l).opts(MATCH_INVALID_UTF);
    // Invalid sequences never match and no match crosses one.
    assert_eq!(x(b"b").find(b"ab\xffcd"), Some([1, 2]));
    assert_eq!(x(b"cd").find(b"ab\xffcd"), Some([3, 5]));
    assert_eq!(x(b"bc").find(b"ab\xffcd"), None);
    assert_eq!(x(b"b\xffc").find(b"ab\xffcd"), None);
    assert_eq!(x(b"c").find(b"\xff\xfe\x80c"), Some([3, 4]));
    assert_eq!(x(b"c").find(b"a\xc3\xffc\xffc"), Some([3, 4]));
    // NO_UTF_CHECK does not turn the check off.
    assert_eq!(x(b"bc").find_at(b"ab\xffcd", 0, NO_UTF_CHECK), None);
    // No error for invalid input.
    assert_eq!(x(b"z").find(b"\xc0\x80\xff"), None);
}

#[test]
fn match_invalid_utf_fragment_boundaries_are_not_line_ends() {
    // b$ : only in the last fragment.
    let dollar = |endonly| {
        let mut x = p(
            vec![Literal(0), Assert(Anchor::Dollar { endonly }), Match],
            0,
        )
        .opts(MATCH_INVALID_UTF);
        x.prog.literals.push(b"b".to_vec());
        x
    };
    assert_eq!(dollar(false).find(b"ab\xffcd"), None);
    assert_eq!(dollar(false).find(b"ab\xffb"), Some([3, 4]));
    assert_eq!(dollar(true).find(b"ab\xffb"), Some([3, 4]));
    // (?m)$ before a newline still works inside a fragment.
    let mut ml =
        p(vec![Literal(0), Assert(Anchor::DollarMultiline), Match], 0).opts(MATCH_INVALID_UTF);
    ml.prog.literals.push(b"b".to_vec());
    assert_eq!(ml.find(b"b\n\xff"), Some([0, 1]));
    assert_eq!(ml.find(b"b\xff"), None);
    // ^ and (?m)^ never match after an invalid sequence.
    let circ = p(vec![Assert(Anchor::Circ), Match], 0).opts(MATCH_INVALID_UTF);
    assert_eq!(circ.find(b"\xffa"), Some([0, 0]));
    assert_eq!(circ.find_at(b"\xffa", 1, 0), None);
    let circ_m = p(
        vec![
            Assert(Anchor::CircMultiline {
                alt_circumflex: false,
            }),
            Char(A),
            Match,
        ],
        0,
    )
    .opts(MATCH_INVALID_UTF);
    assert_eq!(circ_m.find(b"\xffa"), None);
    assert_eq!(circ_m.find(b"\xff\na"), Some([2, 3]));
}

#[test]
fn match_invalid_utf_start_offsets() {
    let x = |l: &[u8]| lit(l).opts(MATCH_INVALID_UTF);
    // A start inside a character skips to the next character start.
    assert_eq!(x(b"b").find_at("éb".as_bytes(), 1, 0), Some([2, 3]));
    // An empty pattern matches at a start on an invalid lead byte.
    assert_eq!(
        p(vec![Match], 0).opts(MATCH_INVALID_UTF).find(b"\xff"),
        Some([0, 0])
    );
    // Invalid units in the lookbehind region are passed over.
    let lb = lit(b"a").opts(MATCH_INVALID_UTF).facts(PatternFacts {
        max_lookbehind: 2,
        ..PatternFacts::default()
    });
    assert_eq!(lb.find_at(b"\xff\x80ab", 2, 0), Some([2, 3]));
    assert_eq!(lb.find_at(b"\xffa\xfeab", 3, 0), Some([3, 4]));
    // \G still refers to the caller's start offset.
    let g = p(vec![Assert(Anchor::MatchStart), Char(B), Match], 0).opts(MATCH_INVALID_UTF);
    assert_eq!(g.find_at("éb".as_bytes(), 1, 0), None);
}

#[test]
fn match_invalid_utf_end_of_subject_is_the_true_end() {
    // a\z and a\Z: upstream tests the end of the subject, not of the
    // fragment (#81).
    for anchor in [Anchor::SubjectEnd, Anchor::SubjectEndOrNewline] {
        let x = p(vec![Char(A), Assert(anchor), Match], 0).opts(MATCH_INVALID_UTF);
        assert_eq!(x.find(b"a\xff"), None, "{anchor:?}");
        assert_eq!(x.find(b"a\xffa"), Some([2, 3]), "{anchor:?}");
        assert_eq!(x.find(b"a\n\xff"), None, "{anchor:?}");
    }
    let zn =
        p(vec![Char(A), Assert(Anchor::SubjectEndOrNewline), Match], 0).opts(MATCH_INVALID_UTF);
    assert_eq!(zn.find(b"\xffa\n"), Some([1, 2]));
    // Without invalid UTF nothing changes.
    let z = p(vec![Char(A), Assert(Anchor::SubjectEnd), Match], 0).opts(UTF);
    assert_eq!(z.find(b"aa"), Some([1, 2]));
}

/// `(?<=` `body` `)` followed by `b`, in UTF mode with MATCH_INVALID_UTF.
fn behind_then_b(min: u32, max: u32, body: Vec<Inst>) -> P {
    let end = u32::try_from(body.len() + 1).unwrap_or(u32::MAX);
    let mut insts = vec![LookStart {
        look: vm::Look {
            kind: vm::LookKind::Behind { min, max },
            negated: false,
            atomic: true,
        },
        end,
        cond_no: None,
    }];
    insts.extend(body);
    insts.extend([LookEnd, Char(B), Match]);
    p(insts, 0).opts(MATCH_INVALID_UTF)
}

#[test]
fn match_invalid_utf_lookbehind_stops_at_the_fragment() {
    // (?<=.)b: `.` skips units without decoding them, so without the
    // floor the lookbehind would step into the invalid sequence (#81).
    let x = behind_then_b(1, 1, vec![AnyNotNewline]);
    assert_eq!(x.find(b"\xffb"), None);
    assert_eq!(x.find(b"a\xffab"), Some([3, 4]));
    assert_eq!(x.find(b"ab\xffb"), Some([1, 2]));
    // A start offset on a continuation unit: the skipped units are not
    // looked at either (testinput10 "backward scans").
    assert_eq!(x.find_at(b"a\x80b", 1, 0), None);
    // (?<=..)b with PCRE2_INFO_MAXLOOKBEHIND 2 (testinput10 555): an
    // invalid sequence in the lookbehind region stops the lookbehind.
    let y = behind_then_b(2, 2, vec![AnyNotNewline, AnyNotNewline]).facts(PatternFacts {
        max_lookbehind: 2,
        ..PatternFacts::default()
    });
    assert_eq!(y.find_at(b"AB\x80AQbYZ", 5, 0), Some([5, 6]));
    assert_eq!(y.find_at(b"AB\x80AbYZ", 4, 0), None);
    assert_eq!(y.find_at(b"AB\x80\x80AbYZ", 5, 0), None);
    assert_eq!(y.find(b"AB\x80bYZ"), None);
    // Without MATCH_INVALID_UTF the lookbehind reaches back as before.
    let mut z = behind_then_b(1, 1, vec![AnyNotNewline]);
    z.prog.compile_options &= !MATCH_INVALID_UTF;
    assert_eq!(z.find_at(b"a\x80b", 2, NO_UTF_CHECK), Some([2, 3]));
}

#[test]
fn match_invalid_utf_word_boundary_at_the_fragment() {
    // \bb and \Bb after an invalid sequence (testinput10 "\bX", "\BX").
    let b = |negated| p(vec![WordBoundary { negated }, Char(B), Match], 0).opts(MATCH_INVALID_UTF);
    assert_eq!(b(false).find(b"a\x80b"), Some([2, 3]));
    assert_eq!(b(true).find(b"a\x80b"), None);
    assert_eq!(b(false).find_at(b"a\x80b", 1, 0), Some([2, 3]));
    assert_eq!(b(true).find(b"ab\x80"), Some([1, 2]));
}
