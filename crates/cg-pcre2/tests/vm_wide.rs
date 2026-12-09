//! The VM over 16- and 32-bit code units (#177, design 4.9): hand-built
//! programs, as `vm_core.rs` builds them, over `u16` and `u32` subjects.
//! Characters and literals above 0xff and 0xffff, UTF-16 surrogate pairs,
//! `.` and `\C`, `\X`, lookbehind across a pair, the tables' ctype tests,
//! newlines per width and script runs outside UTF mode; then the negative
//! side: lone and reversed surrogates and out-of-range UTF-32 units in an
//! unchecked subject read as upstream reads them, never match a valid
//! character, and never panic or index out of bounds.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::budget::Budget;
use cg_pcre2::vm::{
    self, Anchor, Bsr, Class, CodeUnit, Input, Inst, Look, LookKind, MatchState, Newline, Outcome,
    Program, PropKind, Property, RepeatMode, VerifiedProgram,
};
use cg_pcre2_unicode::props::{CategoryGroup, GeneralCategory};

use Inst::*;

const A: u32 = b'a' as u32;
const B: u32 = b'b' as u32;
/// U+1F600, a pair in UTF-16 (D83D DE00).
const GRIN: u32 = 0x1_f600;

fn ok<U: CodeUnit>(p: Program<U>) -> VerifiedProgram<U> {
    match vm::verify(p) {
        Ok(v) => v,
        Err(e) => panic!("program rejected: {e:?}"),
    }
}

fn prog<U>(insts: Vec<Inst>) -> Program<U> {
    Program::new(insts, 0)
}

fn utf<U>(insts: Vec<Inst>) -> Program<U> {
    let mut p = Program::new(insts, 0);
    p.utf = true;
    p.ucp = true;
    p
}

/// One attempt at `at`: the end of the match, or `None`. Any other
/// outcome (an error above all) fails the test.
fn attempt<U: CodeUnit>(p: &VerifiedProgram<U>, subject: &[U], at: usize) -> Option<usize> {
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    match vm::exec(p, &Input::new(subject, at), &mut state, &mut budget, None) {
        Outcome::Match { start, end } => {
            assert!(start <= end && end <= subject.len(), "{start}..{end}");
            Some(end)
        }
        Outcome::NoMatch => None,
        other => panic!("unexpected outcome {other:?} at {at} in {subject:x?}"),
    }
}

/// The first match, trying every start position.
fn span<U: CodeUnit>(p: &VerifiedProgram<U>, subject: &[U]) -> Option<(usize, usize)> {
    (0..=subject.len()).find_map(|at| attempt(p, subject, at).map(|end| (at, end)))
}

/// Every match start, trying every start position.
fn starts<U: CodeUnit>(p: &VerifiedProgram<U>, subject: &[U]) -> Vec<usize> {
    (0..=subject.len())
        .filter(|&at| attempt(p, subject, at).is_some())
        .collect()
}

fn u16s(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

fn u32s(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn class(ranges: &[(u32, u32)], negated: bool) -> Class {
    let mut c = Class::new();
    for &(lo, hi) in ranges {
        c.add_range(lo, hi);
    }
    c.negated = negated;
    c
}

fn with_class<U>(mut p: Program<U>, c: Class) -> Program<U> {
    p.classes.push(c);
    p
}

fn with_literal<U>(mut p: Program<U>, lit: Vec<U>) -> Program<U> {
    p.literals.push(lit);
    p
}

fn prop(kind: PropKind, value: u16, negated: bool) -> Inst {
    Prop {
        prop: Property { kind, value },
        negated,
    }
}

/// A lookbehind of `n` characters whose `LookEnd` is at `end`.
fn behind(n: u32, end: u32) -> Inst {
    LookStart {
        look: Look {
            kind: LookKind::Behind { min: n, max: n },
            negated: false,
            atomic: true,
        },
        end,
        cond_no: None,
    }
}

fn star(mode: RepeatMode) -> Inst {
    RepeatOne {
        min: 0,
        max: u32::MAX,
        mode,
    }
}

// ---- characters, literals and classes above 0xff ----

#[test]
fn characters_above_0xff_outside_utf() {
    // Each unit is the character of its value: 0x1234 is not 0x34.
    let p = ok(prog::<u16>(vec![Char(0x1234), Match]));
    assert_eq!(span(&p, &[0x34, 0x12, 0x1234]), Some((2, 3)));
    let p = ok(prog::<u16>(vec![Char(0x34), Match]));
    assert_eq!(span(&p, &[0x1234, 0x1134, 0x34]), Some((2, 3)));
    let p = ok(prog::<u16>(vec![NotChar(0xffff), Match]));
    assert_eq!(span(&p, &[0xffff, 0xff, 0xffff]), Some((1, 2)));
    let p = ok(prog::<u16>(vec![CharCaseless(0x3a3, 0x3c3), Match]));
    assert_eq!(span(&p, &[0xa3, 0x3c3]), Some((1, 2)));
    let p = ok(prog::<u16>(vec![NotCharCaseless(0x3a3, 0x3c3), Match]));
    assert_eq!(span(&p, &[0x3a3, 0x3c3, 0xc3]), Some((2, 3)));

    // 32 bits: any value, U+10FFFF and beyond included.
    let p = ok(prog::<u32>(vec![Char(0x1_0000), Char(0xffff_ffff), Match]));
    assert_eq!(
        span(&p, &[0, 0x1_0000, 0xffff_ffff]),
        Some((1, 3)),
        "outside UTF mode a unit is its value"
    );
    assert_eq!(span(&p, &[0x0000, 0xffff, 0xffff_ffff]), None);
    let p = ok(prog::<u32>(vec![Char(0xff), Match]));
    assert_eq!(span(&p, &[0x1ff, 0x100_00ff, 0xff]), Some((2, 3)));
}

#[test]
fn literals_above_0xff_and_0xffff() {
    let p = ok(with_literal(
        prog::<u16>(vec![Literal(0), Match]),
        vec![0x100, 0xffff, 0x61],
    ));
    assert_eq!(span(&p, &[0x100, 0x100, 0xffff, 0x61]), Some((1, 4)));
    assert_eq!(span(&p, &[0x100, 0xff, 0x61]), None);
    let p = ok(with_literal(
        prog::<u32>(vec![Literal(0), Match]),
        vec![0x1_0000, 0x10_ffff, 0xffff_ffff],
    ));
    assert_eq!(
        span(&p, &[0x1_0000, 0x1_0000, 0x10_ffff, 0xffff_ffff]),
        Some((1, 4))
    );
    assert_eq!(span(&p, &[0x0000, 0xffff, 0xffff]), None);
    // UTF-16: a literal run holding a pair matches it unit for unit.
    let p = ok(with_literal(
        utf::<u16>(vec![Literal(0), Match]),
        u16s("a\u{1f600}"),
    ));
    assert_eq!(span(&p, &u16s("xa\u{1f600}")), Some((1, 4)));
    assert_eq!(span(&p, &u16s("xa\u{1f601}")), None);
}

#[test]
fn classes_above_0xff_and_0xffff() {
    let c = class(&[(A, A), (0x100, 0x2000)], false);
    let p = ok(with_class(prog::<u16>(vec![Class(0), Match]), c));
    assert_eq!(span(&p, &[0x2001, 0xff, 0x1fff]), Some((2, 3)));
    assert_eq!(span(&p, &[0x2001, 0x161]), Some((1, 2)));
    // 0x161's low byte is 'a', which the bitmap holds: not a match.
    let p = ok(with_class(
        prog::<u16>(vec![Class(0), Match]),
        class(&[(A, A)], false),
    ));
    assert_eq!(span(&p, &[0x161, 0x4161, 0x61]), Some((2, 3)));
    // A negated bitmap matches every character above 255, as upstream's
    // OP_NCLASS does.
    let p = ok(with_class(
        prog::<u16>(vec![Class(0), Match]),
        class(&[(A, A)], true),
    ));
    assert_eq!(span(&p, &[0x61, 0x161]), Some((1, 2)));
    // The same through RepeatOne's unit loop.
    let p = ok(with_class(
        prog::<u16>(vec![star(RepeatMode::Greedy), Class(0), Match]),
        class(&[(A, A)], false),
    ));
    assert_eq!(attempt(&p, &[0x61, 0x61, 0x161, 0x61], 0), Some(2));
    let p = ok(with_class(
        prog::<u16>(vec![star(RepeatMode::Possessive), Class(0), Match]),
        class(&[(A, A)], true),
    ));
    assert_eq!(attempt(&p, &[0x161, 0xffff, 0x61], 0), Some(2));

    // 32 bits: ranges above U+FFFF and above U+10FFFF.
    let c = class(&[(0x1_0000, 0x1_ffff), (0x20_0000, 0xffff_ffff)], false);
    let p = ok(with_class(prog::<u32>(vec![Class(0), Class(0), Match]), c));
    assert_eq!(
        span(&p, &[0xffff, 0x1_0000, 0xffff_ffff, 0x10]),
        Some((1, 3))
    );
    // UTF-16: a class item is one character, a pair included.
    let c = class(&[(0x1_f600, 0x1_f64f)], false);
    let p = ok(with_class(utf::<u16>(vec![Class(0), Match]), c));
    assert_eq!(span(&p, &u16s("ab\u{1f601}")), Some((2, 4)));
    assert_eq!(span(&p, &u16s("ab\u{1f650}")), None);
}

#[test]
fn word_boundaries_and_ctypes_above_255() {
    // The tables cover 0-255: 0x161 is not a word character, though its
    // low byte 'a' is.
    let p = ok(prog::<u16>(vec![WordBoundary { negated: false }, Match]));
    assert_eq!(starts(&p, &[0x161, 0x61, 0x161]), [1, 2]);
    let p = ok(prog::<u32>(vec![WordBoundary { negated: true }, Match]));
    assert_eq!(starts(&p, &[0x1_0061, 0x61, 0x61]), [0, 2]);
    // `\d` and `\w` compile to bitmap classes: nothing above 255.
    let digits = class(&[(u32::from(b'0'), u32::from(b'9'))], false);
    let p = ok(with_class(prog::<u16>(vec![Class(0), Match]), digits));
    assert_eq!(span(&p, &[0x131, 0x661, 0x31]), Some((2, 3)));
}

// ---- UTF-16 pairs, `.`, `\C` and `\X` ----

#[test]
fn utf16_pairs_are_one_character() {
    let p = ok(utf::<u16>(vec![Char(A), Char(GRIN), Char(B), Match]));
    assert_eq!(span(&p, &u16s("xa\u{1f600}b")), Some((1, 5)));
    let p = ok(utf::<u16>(vec![NotChar(GRIN), Match]));
    let s = u16s("\u{1f600}\u{1f601}");
    assert_eq!(attempt(&p, &s, 0), None);
    assert_eq!(attempt(&p, &s, 2), Some(4));
    let p = ok(utf::<u16>(vec![
        prop(PropKind::GeneralCategory, CategoryGroup::S as u16, false),
        Match,
    ]));
    assert_eq!(span(&p, &u16s("ab\u{1f600}")), Some((2, 4)));
    // UTF-32: every character is one unit.
    let p = ok(utf::<u32>(vec![Char(A), Char(GRIN), Char(B), Match]));
    assert_eq!(span(&p, &u32s("xa\u{1f600}b")), Some((1, 4)));
}

#[test]
fn dot_and_backslash_c() {
    let s = u16s("\u{1f600}\u{e9}");
    let dot = ok(utf::<u16>(vec![Any, Match]));
    assert_eq!(attempt(&dot, &s, 0), Some(2));
    assert_eq!(attempt(&dot, &s, 2), Some(3));
    let nl = ok(utf::<u16>(vec![AnyNotNewline, Match]));
    assert_eq!(attempt(&nl, &s, 0), Some(2));
    let c = ok(utf::<u16>(vec![AnyUnit, Match]));
    assert_eq!(attempt(&c, &s, 0), Some(1));
    // `.{2}` takes two pairs; `\C{3}` three units.
    let two = |item| {
        ok(utf::<u16>(vec![
            RepeatOne {
                min: 2,
                max: 2,
                mode: RepeatMode::Greedy,
            },
            item,
            Match,
        ]))
    };
    let s = u16s("\u{1f600}\u{1f601}x");
    assert_eq!(attempt(&two(Any), &s, 0), Some(4));
    assert_eq!(attempt(&two(AnyUnit), &s, 0), Some(2));
    // A greedy `.*` gives back whole pairs: `.*\x{1f601}`.
    let p = ok(utf::<u16>(vec![
        star(RepeatMode::Greedy),
        Any,
        Char(0x1_f601),
        Match,
    ]));
    assert_eq!(attempt(&p, &s, 0), Some(4));
    // UTF-32: `\C` is one unit, which is one character.
    let p = ok(utf::<u32>(vec![AnyUnit, AnyUnit, Match]));
    assert_eq!(span(&p, &u32s("\u{1f600}\u{1f601}")), Some((0, 2)));
}

#[test]
fn extended_grapheme_clusters() {
    let x = ok(utf::<u16>(vec![ExtGrapheme, Match]));
    // e + COMBINING ACUTE: one cluster of two units.
    assert_eq!(attempt(&x, &u16s("e\u{301}x"), 0), Some(2));
    // MAN ZWJ WOMAN ZWJ GIRL: pairs and ZWJs, eight units.
    let family = u16s("\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}!");
    assert_eq!(attempt(&x, &family, 0), Some(8));
    // Two flags: Regional_Indicators pair up, four units each.
    let flags = u16s("\u{1f1fa}\u{1f1f8}\u{1f1eb}\u{1f1f7}");
    assert_eq!(attempt(&x, &flags, 0), Some(4));
    assert_eq!(attempt(&x, &flags, 4), Some(8));
    let x = ok(utf::<u32>(vec![ExtGrapheme, Match]));
    let family = u32s("\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}!");
    assert_eq!(attempt(&x, &family, 0), Some(5));
    let flags = u32s("\u{1f1fa}\u{1f1f8}\u{1f1eb}\u{1f1f7}");
    assert_eq!(attempt(&x, &flags, 2), Some(4));
}

#[test]
fn lookbehind_across_a_pair() {
    // (?<=\x{1f600})b
    let p = ok(utf::<u16>(vec![
        behind(1, 2),
        Char(GRIN),
        LookEnd,
        Char(B),
        Match,
    ]));
    assert_eq!(span(&p, &u16s("x\u{1f600}b")), Some((3, 4)));
    assert_eq!(span(&p, &u16s("\u{1f601}b")), None);
    // (?<=a.)b: one character back is the whole pair.
    let p = ok(utf::<u16>(vec![
        behind(2, 3),
        Char(A),
        Any,
        LookEnd,
        Char(B),
        Match,
    ]));
    assert_eq!(span(&p, &u16s("a\u{1f600}b")), Some((3, 4)));
    assert_eq!(span(&p, &u16s("\u{1f600}b")), None);
    // UTF-32: one unit back.
    let p = ok(utf::<u32>(vec![
        behind(1, 2),
        Char(GRIN),
        LookEnd,
        Char(B),
        Match,
    ]));
    assert_eq!(span(&p, &u32s("x\u{1f600}b")), Some((2, 3)));
}

/// Issue #358: a lookbehind steps back as upstream's `BACKCHAR` does for
/// the width. In an unchecked UTF-16 subject that is over one low
/// surrogate, not every one: before the end of D83D DC00 DC00, the first
/// character back starts at 1 (the second DC00) and the second at 0, so
/// `(?<=..)` fits and `(?<=...)` does not.
#[test]
fn lookbehind_steps_back_over_one_low_surrogate() {
    let subject: Vec<u16> = vec![0xd83d, 0xdc00, 0xdc00];
    let two = ok(utf::<u16>(vec![behind(2, 3), Any, Any, LookEnd, Match]));
    assert_eq!(attempt(&two, &subject, 3), Some(3));
    let three = ok(utf::<u16>(vec![
        behind(3, 4),
        Any,
        Any,
        Any,
        LookEnd,
        Match,
    ]));
    assert_eq!(attempt(&three, &subject, 3), None);
}

/// Issue #358: with `PCRE2_MATCH_INVALID_UTF`, a lookbehind stops before a
/// unit the decoder finds invalid, a UTF-32 unit above U+10FFFF as well as
/// a surrogate, even with no floor from the driver (`vm::exec` alone).
#[test]
fn invalid_utf_lookbehind_stops_before_any_invalid_unit() {
    let build = || {
        let mut p = utf::<u32>(vec![behind(1, 2), Any, LookEnd, Char(B), Match]);
        p.compile_options |= cg_pcre2::options::MATCH_INVALID_UTF;
        ok(p)
    };
    let p = build();
    for bad in [0x11_0000, 0xd800, 0xffff_ffff] {
        assert_eq!(attempt(&p, &[bad, B], 1), None, "{bad:#x}");
    }
    // Negative: a valid character behind is stepped over.
    assert_eq!(attempt(&p, &[A, B], 1), Some(2));
    assert_eq!(attempt(&p, &[0x10_ffff, B], 1), Some(2));
}

// ---- newlines per width ----

#[test]
fn nel_ls_and_ps_are_one_unit_newlines() {
    for utf_mode in [false, true] {
        let build = |insts: Vec<Inst>| {
            let mut p = Program::<u16>::new(insts, 0);
            p.utf = utf_mode;
            p.newline = Newline::Any;
            p.bsr = Bsr::Unicode;
            ok(p)
        };
        let s: Vec<u16> = vec![0x61, 0x2028, 0x62, 0x85, 0x63, 0x2029, 0x64];
        // `.` stops at each of them.
        assert_eq!(starts(&build(vec![AnyNotNewline, Match]), &s), [0, 2, 4, 6]);
        // Multiline `^` is after each, `$` before each.
        let circ = build(vec![
            Assert(Anchor::CircMultiline {
                alt_circumflex: false,
            }),
            Match,
        ]);
        assert_eq!(starts(&circ, &s), [0, 2, 4, 6]);
        let dollar = build(vec![Assert(Anchor::DollarMultiline), Match]);
        assert_eq!(starts(&dollar, &s), [1, 3, 5, 7]);
        // `\R` takes one unit.
        assert_eq!(starts(&build(vec![AnyNewline, Match]), &s), [1, 3, 5]);
    }
    // 32 bits, and a unit whose low half is LS is not LS.
    let mut p = Program::<u32>::new(vec![AnyNotNewline, Match], 0);
    p.newline = Newline::Any;
    let p = ok(p);
    assert_eq!(starts(&p, &[0x2028, 0x1_2028, 0x85, 0x185]), [1, 3]);
}

// ---- script runs ----

/// `(*sr:..)`: two characters that must be a script run.
fn script_run2<U>(utf_mode: bool) -> Program<U> {
    let mut p = Program::new(
        vec![RegSavePos { reg: 0 }, Any, Any, ScriptRun { reg: 0 }, Match],
        0,
    );
    p.regs = 1;
    p.utf = utf_mode;
    p
}

#[test]
fn script_runs_outside_utf_take_units_as_characters() {
    let p = ok(script_run2::<u16>(false));
    // Greek alpha and beta: one script, though the low bytes (U+00B1,
    // U+00B2) are Common in Latin-1.
    assert_eq!(attempt(&p, &[0x3b1, 0x3b2], 0), Some(2));
    // Latin a then Greek alpha: no run.
    assert_eq!(attempt(&p, &[0x61, 0x3b1], 0), None);
    let p = ok(script_run2::<u32>(false));
    assert_eq!(attempt(&p, &[0x1_0400, 0x1_0401], 0), Some(2));
    // Above U+10FFFF the script is Unknown.
    assert_eq!(attempt(&p, &[0x11_0061, 0x11_0062], 0), None);
    // UTF-16: a pair is one character (two Deseret letters).
    let p = ok(script_run2::<u16>(true));
    assert_eq!(attempt(&p, &u16s("\u{10400}\u{10401}"), 0), Some(4));
    assert_eq!(attempt(&p, &u16s("a\u{10401}"), 0), None);
}

// ---- negatives: unchecked invalid UTF ----

/// Programs that match a valid character (or more) in UTF mode.
fn valid_char_programs<U: CodeUnit>() -> Vec<VerifiedProgram<U>> {
    let mut out = Vec::new();
    for item in [
        Char(GRIN),
        Char(0x1_0000),
        Char(0xd7ff),
        Char(0xe000),
        Char(A),
        prop(PropKind::GeneralCategory, CategoryGroup::L as u16, false),
        prop(PropKind::GeneralCategory, CategoryGroup::S as u16, false),
        HSpace { negated: false },
        VSpace { negated: false },
    ] {
        out.push(ok(utf::<U>(vec![item, Match])));
    }
    let c = class(&[(0x1_0000, 0x10_ffff), (A, A), (0xe000, 0xffff)], false);
    out.push(ok(with_class(utf::<U>(vec![Class(0), Match]), c)));
    out
}

#[test]
fn lone_and_reversed_surrogates_never_match_a_valid_character() {
    let bad: [&[u16]; 6] = [
        &[0xd800],
        &[0xdc00],
        &[0xde00, 0xd83d],
        &[0xd83d, 0x61],
        &[0x61, 0xdbff],
        &[0xdfff, 0xdfff, 0xd800],
    ];
    for s in bad {
        for p in valid_char_programs::<u16>() {
            let found: Vec<_> = (0..=s.len()).filter_map(|at| attempt(&p, s, at)).collect();
            // Only a valid neighbour ('a') may match.
            let a_at = s.iter().position(|&u| u == 0x61);
            for end in found {
                assert_eq!(Some(end - 1), a_at, "{s:x?} with {:?}", p.insts);
            }
        }
    }
    // Upstream reads a lone surrogate unchecked as its own code point (one
    // unit): `.` takes it, and so does `\p{Cs}`.
    let cs = ok(utf::<u16>(vec![
        prop(PropKind::Category, GeneralCategory::Cs as u16, false),
        Match,
    ]));
    assert_eq!(starts(&cs, &[0xde00, 0xd83d, 0x61]), [0, 1]);
    let dot = ok(utf::<u16>(vec![Any, Match]));
    assert_eq!(attempt(&dot, &[0xde00, 0xd83d], 0), Some(1));
    assert_eq!(attempt(&dot, &[0xd83d, 0x61], 0), Some(1));
    // ACROSSCHAR skips at most one low surrogate in UTF-16.
    assert_eq!(attempt(&dot, &[0xd83d, 0xde00, 0xde00], 0), Some(2));
    assert_eq!(attempt(&dot, &[0xd83d, 0xde00, 0xde00], 2), Some(3));
    // A pair is never split: a lookbehind for the high half fails.
    let p = ok(utf::<u16>(vec![
        behind(1, 2),
        prop(PropKind::Category, GeneralCategory::Cs as u16, false),
        LookEnd,
        Match,
    ]));
    assert_eq!(attempt(&p, &u16s("\u{1f600}"), 2), None);
    assert_eq!(attempt(&p, &[0xd800, 0x61], 1), Some(1));
}

#[test]
fn out_of_range_utf32_units_never_match_a_valid_character() {
    let bad: [&[u32]; 4] = [
        &[0x11_0000],
        &[0xd800],
        &[0xffff_ffff, 0x61],
        &[0x61, 0xdfff, 0x7fff_ffff],
    ];
    for s in bad {
        for p in valid_char_programs::<u32>() {
            let found: Vec<_> = (0..=s.len()).filter_map(|at| attempt(&p, s, at)).collect();
            let a_at = s.iter().position(|&u| u == 0x61);
            for end in found {
                assert_eq!(Some(end - 1), a_at, "{s:x?} with {:?}", p.insts);
            }
        }
    }
    // Unchecked, a surrogate is Cs and a value above U+10FFFF gets the
    // dummy record (Cn), as upstream reads them.
    let cs = ok(utf::<u32>(vec![
        prop(PropKind::Category, GeneralCategory::Cs as u16, false),
        Match,
    ]));
    assert_eq!(starts(&cs, &[0x11_0000, 0xdc00, 0x61]), [1]);
    let cn = ok(utf::<u32>(vec![
        prop(PropKind::Category, GeneralCategory::Cn as u16, false),
        Match,
    ]));
    assert_eq!(starts(&cn, &[0x11_0000, 0xdc00, 0xffff_ffff]), [0, 2]);
}

/// xorshift64, for the no-panic sweep.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(n).unwrap_or(1)).unwrap_or(0)
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }
}

/// Every instruction that reads characters, in a few shapes, over random
/// invalid subjects: matches stay inside the subject and nothing errors
/// or panics.
fn sweep<U: CodeUnit>(units: &[U], seed: u64) {
    let mut rng = Rng(seed);
    let c = class(&[(A, A), (0x100, 0x10_ffff)], false);
    let items = [
        Any,
        AnyUnit,
        AnyNotNewline,
        Char(GRIN),
        NotChar(A),
        CharCaseless(0x3a3, 0x3c3),
        Class(0),
        ExtGrapheme,
        AnyNewline,
        HSpace { negated: true },
        UcpWordBoundary { negated: false },
        WordBoundary { negated: true },
        prop(PropKind::Any, 0, false),
        prop(PropKind::GeneralCategory, CategoryGroup::L as u16, true),
    ];
    let mut programs = Vec::new();
    for item in items {
        for utf_mode in [false, true] {
            let shapes = [
                vec![item, Match],
                vec![star(RepeatMode::Greedy), item, Char(B), Match],
                vec![
                    star(RepeatMode::Lazy),
                    item,
                    Assert(Anchor::SubjectEnd),
                    Match,
                ],
                vec![behind(1, 2), item, LookEnd, Any, Match],
                vec![behind(2, 3), item, Any, LookEnd, Match],
            ];
            for insts in shapes {
                if !matches!(
                    item,
                    ExtGrapheme | AnyNewline | UcpWordBoundary { .. } | WordBoundary { .. }
                ) || insts.len() == 2
                {
                    let mut p = Program::<U>::new(insts, 0);
                    p.utf = utf_mode;
                    p.ucp = utf_mode;
                    p.newline = Newline::Any;
                    p.classes.push(c.clone());
                    programs.push(ok(p));
                }
            }
        }
    }
    for _ in 0..300 {
        let len = rng.below(7);
        let s: Vec<U> = (0..len).map(|_| rng.pick(units)).collect();
        for p in &programs {
            for at in 0..=s.len() {
                let _ = attempt(p, &s, at);
            }
        }
    }
}

#[test]
fn invalid_units_never_panic_or_index_out_of_bounds() {
    sweep::<u16>(
        &[
            0x61, 0x62, 0xd83d, 0xde00, 0xd800, 0xdbff, 0xdc00, 0xdfff, 0x2028, 0x0d, 0x0a, 0x301,
            0x200d,
        ],
        0x9e37_79b9_7f4a_7c15,
    );
    sweep::<u32>(
        &[
            0x61,
            0x62,
            0xd800,
            0xdfff,
            0x10_ffff,
            0x11_0000,
            0xffff_ffff,
            0x8000_0000,
            0x2029,
            0x0d,
            0x0a,
            0x1_f600,
        ],
        0xd1b5_4a32_d192_ed03,
    );
}
