//! The VM compiler at the 16- and 32-bit widths (#179, design 4.1 and
//! 4.9): `compile::compile::<U>` encodes literal runs, group names, verb
//! names and callout strings in `U`'s code units (UTF-16 surrogate pairs,
//! one unit a character in UTF-32 and outside UTF mode), the instructions
//! do not change, every program verifies and runs, a character the width
//! cannot hold is an internal error and never truncated, and
//! `compiled_size` counts the width so `max_pattern_compiled_length` caps
//! a wide compile.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::compile::{self, Settings};
use cg_pcre2::driver::{self, Pattern, PatternFacts};
use cg_pcre2::options::{ALT_VERBNAMES, CASELESS, UNSET, UTF};
use cg_pcre2::vm::{self, CodeUnit, Inst, MatchState, Program, VerifiedProgram};
use cg_pcre2::{CompileError, CompileOptions, Info, MatchOptions, MatchStatus};
use cg_pcre2_syntax::ir::{self, Ir, LowerOptions, NodeKind};
use cg_pcre2_syntax::parse::{self, ParseOptions};

// ---- Helpers ----

/// The code units of `text` at `U`'s width: UTF-8, UTF-16 or UTF-32.
fn units<U: CodeUnit>(text: &str) -> Vec<U> {
    let mut out = Vec::new();
    for c in text.chars() {
        U::encode_utf(c, &mut out);
    }
    out
}

/// Values as units of `U`.
fn raw<U: CodeUnit>(values: &[u32]) -> Vec<U> {
    values
        .iter()
        .map(|&v| U::from_value(v).unwrap_or_else(|| panic!("{v:#x} does not fit")))
        .collect()
}

/// Parses and lowers `pattern` for `U`'s width.
fn lower<U: CodeUnit>(pattern: &[U], options: u32) -> Ir {
    let po = ParseOptions {
        options,
        ..ParseOptions::default()
    };
    let ast = parse::parse(pattern, &po).unwrap_or_else(|e| panic!("parse: {e:?}"));
    let text: Vec<u8> = pattern
        .iter()
        .map(|u| u8::try_from(u.value()).unwrap_or(0xff))
        .collect();
    let lo = LowerOptions {
        width: U::WIDTH,
        ..LowerOptions::new(&text)
    };
    ir::lower(&ast, &lo).unwrap_or_else(|e| panic!("lower: {e:?}"))
}

/// The study's facts and the program for `pattern` at `U`'s width.
fn build<U: CodeUnit>(pattern: &[U], options: u32) -> (Info, Program<U>) {
    let mut ir = lower(pattern, options);
    let mut info = Info {
        all_options: ir.options.compile,
        ..Info::default()
    };
    cg_pcre2::analysis::run_width(
        &mut ir,
        &CompileOptions::with_options(options),
        &mut info,
        U::WIDTH,
    )
    .unwrap_or_else(|e| panic!("analysis: {e:?}"));
    let prog = compile::compile(&ir, &Settings::default()).unwrap_or_else(|e| panic!("{e:?}"));
    (info, prog)
}

fn verified<U: CodeUnit>(prog: Program<U>) -> VerifiedProgram<U> {
    vm::verify(prog).unwrap_or_else(|e| panic!("verify: {e:?}"))
}

/// The match of `pattern` in `subject` (both text, at `U`'s width), as
/// unit offsets.
fn find<U: CodeUnit>(pattern: &str, options: u32, subject: &str) -> Option<(usize, usize)> {
    let (info, prog) = build::<U>(&units::<U>(pattern), options);
    let prog = verified(prog);
    let p = Pattern {
        program: &prog,
        facts: PatternFacts::from_info(&info),
    };
    let mut ov = vec![UNSET; 2 * (prog.captures as usize + 1)];
    let mut state = MatchState::new();
    let r = driver::run(
        &p,
        &units::<U>(subject),
        0,
        &MatchOptions::default(),
        &mut state,
        &mut ov,
        None,
    )
    .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
    (r.status == MatchStatus::Matched).then_some((ov[0], ov[1]))
}

// ---- Encoding ----

#[test]
fn literal_runs_are_code_units_of_the_width() {
    // UTF-16: a character above 0xffff is a surrogate pair in a run.
    let (_, p) = build::<u16>(&units("a\u{10000}b"), UTF);
    assert_eq!(p.literals, [raw::<u16>(&[0x61, 0xd800, 0xdc00, 0x62])]);
    // UTF-32 and UTF-8.
    let (_, p) = build::<u32>(&units("a\u{10000}b"), UTF);
    assert_eq!(p.literals, [raw::<u32>(&[0x61, 0x1_0000, 0x62])]);
    let (_, p) = build::<u8>(&units("a\u{10000}b"), UTF);
    assert_eq!(p.literals, [vec![0x61, 0xf0, 0x90, 0x80, 0x80, 0x62]]);
    // Outside UTF mode a character is one unit, up to the width's maximum.
    let (_, p) = build::<u16>(&units(r"\x{ffff}ab"), 0);
    assert_eq!(p.literals, [raw::<u16>(&[0xffff, 0x61, 0x62])]);
    let (_, p) = build::<u32>(&units(r"\x{ffffffff}a"), 0);
    assert_eq!(p.literals, [raw::<u32>(&[0xffff_ffff, 0x61])]);
}

#[test]
fn a_lone_character_is_a_char_unless_it_takes_two_units() {
    // One unit in UTF-16 (BMP) and UTF-32: `Char`; a pair: a `Literal`.
    let (_, p) = build::<u16>(&units(r"\x{100}"), UTF);
    assert!(p.insts.contains(&Inst::Char(0x100)), "{:?}", p.insts);
    assert!(p.literals.is_empty());
    let (_, p) = build::<u16>(&units(r"\x{10400}"), UTF);
    assert!(p.insts.contains(&Inst::Literal(0)), "{:?}", p.insts);
    assert_eq!(p.literals, [raw::<u16>(&[0xd801, 0xdc00])]);
    let (_, p) = build::<u32>(&units(r"\x{10400}"), UTF);
    assert!(p.insts.contains(&Inst::Char(0x10400)), "{:?}", p.insts);
    assert!(p.literals.is_empty());
    // The 8-bit library: `Char` below 0x80 only.
    let (_, p) = build::<u8>(&units(r"\x{100}"), UTF);
    assert_eq!(p.literals, [vec![0xc4, 0x80]]);
}

#[test]
fn instructions_do_not_depend_on_the_width() {
    // An ASCII pattern compiles to the same instructions at every width,
    // with the same text in wider units.
    for pattern in [
        r"(?<name>ab|cd)+?x{2,5}(*MARK:mk)\k<name>(?C1)(?C'str')",
        r"^(?:a(?=b)|c(?<!d))*[e-g]\d+$",
    ] {
        let (_, p8) = build::<u8>(&units(pattern), 0);
        let (_, p16) = build::<u16>(&units(pattern), 0);
        let (_, p32) = build::<u32>(&units(pattern), 0);
        assert_eq!(p8.insts, p16.insts, "{pattern}");
        assert_eq!(p8.insts, p32.insts, "{pattern}");
        let widen = |v: &Vec<u8>| v.iter().map(|&b| u32::from(b)).collect::<Vec<u32>>();
        let lit32: Vec<Vec<u32>> = p32.literals.clone();
        assert_eq!(p8.literals.iter().map(widen).collect::<Vec<_>>(), lit32);
        let names16: Vec<Vec<u16>> = p16.names.iter().map(|n| n.name.clone()).collect();
        let names8: Vec<Vec<u16>> = p8
            .names
            .iter()
            .map(|n| n.name.iter().map(|&b| u16::from(b)).collect())
            .collect();
        assert_eq!(names8, names16);
        assert_eq!(p8.verb_names.len(), p16.verb_names.len());
        assert_eq!(p8.callouts.len(), p32.callouts.len());
        verified(p8);
        verified(p16);
        verified(p32);
    }
}

#[test]
fn names_verb_names_and_callout_strings_are_code_units() {
    // A group name keeps the pattern's units.
    let (_, p) = build::<u16>(&units("(?<a\u{10400}>x)"), UTF);
    assert_eq!(p.names[0].name, raw::<u16>(&[0x61, 0xd801, 0xdc00]));
    let (_, p) = build::<u32>(&units("(?<a\u{10400}>x)"), UTF);
    assert_eq!(p.names[0].name, raw::<u32>(&[0x61, 0x10400]));
    // A verb name is characters in the IR, encoded by the compiler, also
    // from an escape under ALT_VERBNAMES.
    let (_, p) = build::<u16>(&units("(*MARK:\u{10400}b)"), UTF);
    assert_eq!(p.verb_names, [raw::<u16>(&[0xd801, 0xdc00, 0x62])]);
    let (_, p) = build::<u16>(&units(r"(*MARK:\x{10400})"), UTF | ALT_VERBNAMES);
    assert_eq!(p.verb_names, [raw::<u16>(&[0xd801, 0xdc00])]);
    let (_, p) = build::<u32>(&units(r"(*MARK:\x{10400})"), UTF | ALT_VERBNAMES);
    assert_eq!(p.verb_names, [raw::<u32>(&[0x10400])]);
    let (_, p) = build::<u16>(&units(r"(*MARK:\x{ffff})"), ALT_VERBNAMES);
    assert_eq!(p.verb_names, [raw::<u16>(&[0xffff])]);
    // A callout string keeps the pattern's units.
    let (_, p) = build::<u16>(&units("(?C'x\u{10400}')a"), UTF);
    let string = p.callouts[0].string.clone();
    assert_eq!(string, Some(raw::<u16>(&[0x78, 0xd801, 0xdc00])));
    let (_, p) = build::<u16>(
        &raw::<u16>(&[0x28, 0x3f, 0x43, 0x27, 0x1234, 0x27, 0x29]),
        0,
    );
    assert_eq!(p.callouts[0].string, Some(raw::<u16>(&[0x1234])));
    verified(p);
}

#[test]
fn wide_programs_run() {
    assert_eq!(
        find::<u16>(r"\x{10000}+b", UTF, "a\u{10000}\u{10000}b"),
        Some((1, 6))
    );
    assert_eq!(
        find::<u32>(r"\x{10000}+b", UTF, "a\u{10000}\u{10000}b"),
        Some((1, 4))
    );
    assert_eq!(
        find::<u16>("(?i)\u{e9}t\u{e9}", UTF, "x\u{c9}T\u{c9}"),
        Some((1, 4))
    );
    assert_eq!(
        find::<u16>(r"[\x{100}-\x{200}]+", 0, "a\u{150}\u{1ff}b"),
        Some((1, 3))
    );
    assert_eq!(
        find::<u32>(r"(*MARK:\x{10400})a", ALT_VERBNAMES | UTF, "ba"),
        Some((1, 2))
    );
    assert_eq!(find::<u16>(r"\x{ffff}", 0, "a\u{ffff}"), Some((1, 2)));
    assert_eq!(find::<u16>(r"\x{100}", CASELESS, "\u{101}"), None);
    assert_eq!(
        find::<u16>(r"\x{100}", CASELESS | UTF, "\u{101}"),
        Some((0, 1))
    );
}

// ---- Characters the width cannot hold ----

/// The IR of `pattern` with its first literal given another value.
fn with_literal<U: CodeUnit>(pattern: &str, options: u32, value: u32) -> Ir {
    let mut ir = lower::<U>(&units(pattern), options);
    let node = ir
        .nodes
        .iter_mut()
        .find(|n| matches!(n.kind, NodeKind::Literal(_)))
        .unwrap_or_else(|| panic!("no literal"));
    node.kind = NodeKind::Literal(value);
    ir
}

fn internal_error<U: CodeUnit>(ir: &Ir) {
    let r: Result<Program<U>, CompileError> = compile::compile(ir, &Settings::default());
    match r {
        Err(e) => assert_eq!(e.code, codes::ERROR_INTERNAL_BAD_CODE, "{e:?}"),
        Ok(p) => panic!("compiled to {:?} / {:?}", p.insts, p.literals),
    }
}

#[test]
fn a_character_above_the_width_is_an_internal_error_not_a_truncation() {
    // Alone (a `Char`) and in a run, outside UTF mode.
    internal_error::<u8>(&with_literal::<u8>("a", 0, 0x100));
    internal_error::<u8>(&with_literal::<u8>("abc", 0, 0x161));
    internal_error::<u16>(&with_literal::<u16>("a", 0, 0x1_0000));
    internal_error::<u16>(&with_literal::<u16>("abc", 0, 0x1_0061));
    // UTF-8 and UTF-16 cannot encode a value above U+10FFFF.
    internal_error::<u8>(&with_literal::<u8>("abc", UTF, 0x11_0000));
    internal_error::<u16>(&with_literal::<u16>("a", UTF, 0x11_0000));
    internal_error::<u16>(&with_literal::<u16>("abc", UTF, 0x11_0000));
    // A verb name character above the width.
    let mut ir = lower::<u16>(&units("(*MARK:ab)"), 0);
    for n in &mut ir.nodes {
        if let NodeKind::Verb(v) = &mut n.kind {
            v.name = Some(vec![0x61, 0x1_0000].into_boxed_slice());
        }
    }
    internal_error::<u16>(&ir);
    // The largest values that fit compile.
    let ir = with_literal::<u16>("abc", 0, 0xffff);
    let p: Program<u16> = compile::compile(&ir, &Settings::default()).unwrap_or_else(|e| {
        panic!("{e:?}");
    });
    assert_eq!(p.literals, [raw::<u16>(&[0xffff, 0x62, 0x63])]);
    verified(p);
}

// ---- The compiled size ----

#[test]
fn the_compiled_size_counts_the_width() {
    let pattern = "x".repeat(1000);
    let (_, p8) = build::<u8>(&units(&pattern), 0);
    let (_, p16) = build::<u16>(&units(&pattern), 0);
    let (_, p32) = build::<u32>(&units(&pattern), 0);
    let (s8, s16, s32) = (
        compile::compiled_size(&p8, 0),
        compile::compiled_size(&p16, 0),
        compile::compiled_size(&p32, 0),
    );
    // The literal run is 1000 units of 1, 2 or 4 bytes.
    assert!(s16 >= s8 + 1000, "{s8} {s16}");
    assert!(s32 >= s16 + 2000, "{s16} {s32}");
    // So a `max_pattern_compiled_length` the 8-bit program fits in can
    // refuse the wide ones, as the compile pipeline checks it.
    let limit = s8;
    assert!(s8 <= limit && s16 > limit && s32 > limit);
}
