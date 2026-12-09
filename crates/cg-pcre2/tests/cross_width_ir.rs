//! XW1's interim check (verus/theorems/XW1.md (b), #446): every UTF-mode
//! pattern of upstream's testinput1 to testinput29, as the same scalar
//! text at u8, u16 and u32, parses and lowers to the same IR at each
//! width, modulo the unit type and modulo offsets: the rendering, each
//! node's options, each lookbehind's branch lengths, and the IR's
//! pattern-level fields, with the name table by name and group. An error
//! is compared by its code, not its offset. A missing file fails the test.
//! `(*UTF16)`- and `(*UTF32)`-style start items and the `(?(VERSION=`
//! check are skipped and counted; the other patterns that differ by width
//! are pinned by line in `EXCUSED`, with each width's error code: name
//! lengths counted in code units, surrogate escapes at 16 bits, and
//! ABI-031's `\C`.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::unwrap_used)]

use std::collections::BTreeMap;

use cg_pcre2::CompileOptions;
use cg_pcre2::codes;
use cg_pcre2::options::*;
use cg_pcre2::vm::CodeUnit;
use cg_pcre2_syntax::ir::{self, LowerOptions};
use cg_pcre2_syntax::parse::{self, ParseOptions};
use cg_pcre2_syntax::utf::Decoded;
use cg_pcre2_testdata::{Block, Modifier, TESTDATA, TestFile, parse};

const COMPILE_BITS: &[(&str, u32)] = &[
    ("allow_empty_class", ALLOW_EMPTY_CLASS),
    ("alt_bsux", ALT_BSUX),
    ("alt_circumflex", ALT_CIRCUMFLEX),
    ("alt_extended_class", ALT_EXTENDED_CLASS),
    ("alt_verbnames", ALT_VERBNAMES),
    ("anchored", ANCHORED),
    ("auto_callout", AUTO_CALLOUT),
    ("caseless", CASELESS),
    ("dollar_endonly", DOLLAR_ENDONLY),
    ("dotall", DOTALL),
    ("dupnames", DUPNAMES),
    ("endanchored", ENDANCHORED),
    ("extended", EXTENDED),
    ("extended_more", EXTENDED_MORE),
    ("firstline", FIRSTLINE),
    ("literal", LITERAL),
    ("match_invalid_utf", MATCH_INVALID_UTF),
    ("match_unset_backref", MATCH_UNSET_BACKREF),
    ("multiline", MULTILINE),
    ("never_backslash_c", NEVER_BACKSLASH_C),
    ("never_ucp", NEVER_UCP),
    ("never_utf", NEVER_UTF),
    ("no_auto_capture", NO_AUTO_CAPTURE),
    ("no_auto_possess", NO_AUTO_POSSESS),
    ("no_dotstar_anchor", NO_DOTSTAR_ANCHOR),
    ("no_start_optimize", NO_START_OPTIMIZE),
    ("ucp", UCP),
    ("ungreedy", UNGREEDY),
    ("use_offset_limit", USE_OFFSET_LIMIT),
    ("utf", UTF),
];

const EXTRA_BITS: &[(&str, u32)] = &[
    ("allow_lookaround_bsk", EXTRA_ALLOW_LOOKAROUND_BSK),
    ("allow_surrogate_escapes", EXTRA_ALLOW_SURROGATE_ESCAPES),
    (
        "ascii_all",
        EXTRA_ASCII_BSD | EXTRA_ASCII_BSS | EXTRA_ASCII_BSW | EXTRA_ASCII_POSIX,
    ),
    ("ascii_bsd", EXTRA_ASCII_BSD),
    ("ascii_bss", EXTRA_ASCII_BSS),
    ("ascii_bsw", EXTRA_ASCII_BSW),
    ("ascii_digit", EXTRA_ASCII_DIGIT),
    ("ascii_posix", EXTRA_ASCII_POSIX),
    ("bad_escape_is_literal", EXTRA_BAD_ESCAPE_IS_LITERAL),
    ("caseless_restrict", EXTRA_CASELESS_RESTRICT),
    ("escaped_cr_is_lf", EXTRA_ESCAPED_CR_IS_LF),
    ("extra_alt_bsux", EXTRA_ALT_BSUX),
    ("match_line", EXTRA_MATCH_LINE),
    ("match_word", EXTRA_MATCH_WORD),
    ("never_callout", EXTRA_NEVER_CALLOUT),
    ("no_bs0", EXTRA_NO_BS0),
    ("python_octal", EXTRA_PYTHON_OCTAL),
    ("turkish_casing", EXTRA_TURKISH_CASING),
];

fn bit(table: &[(&str, u32)], name: &str) -> Option<u32> {
    table.iter().find(|(n, _)| *n == name).map(|&(_, b)| b)
}

/// The compile options of a block: the modifiers above, `newline`,
/// `bsr` and the optimization switches; the others are ignored.
fn compile_options(block: &Block, mods: &[Modifier]) -> CompileOptions {
    let mut co = CompileOptions::default();
    let mut newline_set = false;
    for m in mods {
        if let Some(b) = bit(COMPILE_BITS, m.name) {
            if m.name == "extended" && m.short && co.options & EXTENDED != 0 {
                co.options = (co.options & !EXTENDED) | EXTENDED_MORE;
            } else if m.off {
                co.options &= !b;
            } else {
                co.options |= b;
            }
        } else if let Some(b) = bit(EXTRA_BITS, m.name) {
            if m.off {
                co.extra_options &= !b;
            } else {
                co.extra_options |= b;
            }
        } else if m.name == "newline" {
            let names = ["default", "cr", "lf", "crlf", "any", "anycrlf", "nul"];
            let value = m.value.as_deref().unwrap_or_default();
            if let Some(nl) = names.iter().position(|n| n.eq_ignore_ascii_case(value)) {
                newline_set = nl != 0;
                co.newline = if nl == 0 {
                    2
                } else {
                    u32::try_from(nl).unwrap_or(2)
                };
            }
        } else if m.name == "bsr" {
            let value = m.value.as_deref().unwrap_or_default();
            co.bsr = if value.eq_ignore_ascii_case("anycrlf") {
                2
            } else {
                1
            };
        } else if m.name == "optimization_none" {
            co.optimization_flags = 0;
        } else if m.name == "auto_possess_off" {
            co.optimization_flags &= !OPTIM_AUTO_POSSESS;
        } else if m.name == "dotstar_anchor_off" {
            co.optimization_flags &= !OPTIM_DOTSTAR_ANCHOR;
        } else if m.name == "start_optimize_off" {
            co.optimization_flags &= !OPTIM_START_OPTIMIZE;
        }
    }
    if !newline_set && block.newline_default != 0 {
        co.newline = block.newline_default;
    }
    if block.forbid_utf && co.options & LITERAL == 0 {
        co.options |= NEVER_UTF | NEVER_UCP;
    }
    co
}

/// The pattern's scalar text: in UTF mode its UTF-8 decoded (`None` if it
/// is not UTF-8), otherwise one character per byte.
fn scalars(pattern: &[u8], utf: bool) -> Option<Vec<u32>> {
    if utf {
        Some(
            std::str::from_utf8(pattern)
                .ok()?
                .chars()
                .map(u32::from)
                .collect(),
        )
    } else {
        Some(pattern.iter().map(|&b| u32::from(b)).collect())
    }
}

/// `text` at `U`'s width: each character's UTF encoding in UTF mode, one
/// unit per character otherwise (`None` if a unit cannot hold one).
fn encode<U: CodeUnit>(text: &[u32], utf: bool) -> Option<Vec<U>> {
    let mut out = Vec::new();
    for &c in text {
        if utf {
            U::encode_utf(char::from_u32(c)?, &mut out);
        } else {
            out.push(U::from_value(c)?);
        }
    }
    Some(out)
}

/// The characters of code units `units` of `U` (a name in the name table),
/// `None` for a unit that is not a character.
fn decoded<U: CodeUnit>(units: &[u32]) -> Vec<Option<char>> {
    let units: Vec<U> = units.iter().map(|&v| U::from_value(v).unwrap()).collect();
    let mut out = Vec::new();
    let mut pos = 0;
    while let Some((d, n)) = U::decode(&units, pos) {
        out.push(match d {
            Decoded::Char(c) => Some(c),
            _ => None,
        });
        pos += n;
    }
    out
}

/// What the IR says, without offsets: the rendering, each node's options,
/// and the pattern-level fields (the name table by name and group). An
/// error is its code.
fn ir_text<U: CodeUnit>(pattern: &[U], co: &CompileOptions) -> Result<String, i32> {
    let po = ParseOptions {
        options: co.options,
        extra_options: co.extra_options,
        newline: co.newline,
        bsr: co.bsr,
        ..ParseOptions::default()
    };
    let ast = parse::parse(pattern, &po).map_err(|e| e.code)?;
    let text: Vec<u8> = pattern
        .iter()
        .map(|u| u8::try_from(u.value()).unwrap_or(0xff))
        .collect();
    let lo = LowerOptions {
        newline: co.newline,
        bsr: co.bsr,
        width: U::WIDTH,
        ..LowerOptions::new(&text)
    };
    let ir = ir::lower(&ast, &lo).map_err(|e| e.code)?;
    // The rendering shows a lookbehind's `length` but not the per-branch
    // lengths the matcher steps back by, which are characters too.
    let branches: Vec<_> = ir
        .nodes
        .iter()
        .filter_map(|n| match &n.kind {
            ir::NodeKind::Lookaround(l) => Some(&l.branches),
            _ => None,
        })
        .collect();
    let options: Vec<_> = ir
        .nodes
        .iter()
        .map(|n| format!("{:?}", n.options))
        .collect();
    // A name is held in the width's code units: compared as its characters.
    let names: Vec<_> = ir
        .names
        .entries()
        .iter()
        .map(|e| (decoded::<U>(&e.name), e.group))
        .collect();
    Ok(format!(
        "{}\noptions {:?}\nnodes {:?}\nlookbehind branches {:?}\ncaptures {} names {:?}\nnewline {} bsr {} limits {:?}\nfacts {:?}\nshapes {:?}",
        ir,
        ir.options,
        options,
        branches,
        ir.captures,
        names,
        ir.newline,
        ir.bsr,
        ir.limits,
        ir.facts,
        ir.class_shapes,
    ))
}

/// Upstream's own per-width cases (XW1.md (b) step 4): start items that
/// name a width, the `(?(VERSION=` check, and names, whose length limit
/// counts code units.
fn upstream_per_width(pattern: &[u8]) -> Option<&'static str> {
    let has = |s: &[u8]| pattern.windows(s.len()).any(|w| w == s);
    if has(b"(*UTF16") || has(b"(*UTF32") {
        Some("width start item")
    } else if has(b"(?(VERSION") {
        Some("VERSION")
    } else {
        None
    }
}

/// The upstream testinput files, every one of which is read.
const FILES: std::ops::RangeInclusive<u32> = 1..=29;

/// Reads `testinputN` against its output, failing if either is missing or
/// does not parse. A file whose output differs by width has only
/// width-suffixed outputs; any one of them will do, since only the
/// patterns and their modifiers are used.
fn load_input(n: u32) -> TestFile {
    let output = match n {
        8 => "testoutput8-8-2".to_string(),
        11 => "testoutput11-16".to_string(),
        12 => "testoutput12-16".to_string(),
        14 => "testoutput14-8".to_string(),
        22 => "testoutput22-8".to_string(),
        _ => format!("testoutput{n}"),
    };
    let name = format!("testinput{n}");
    let read =
        |f: &str| std::fs::read(format!("{TESTDATA}/{f}")).unwrap_or_else(|e| panic!("{f}: {e}"));
    let tf = parse(&name, &read(&name), &read(&output));
    let unread = tf
        .blocks
        .iter()
        .filter(|b| b.pattern.is_err() || b.modifiers.is_err())
        .count();
    let wanted = UNREAD
        .iter()
        .find(|&&(f, _, _)| f == n)
        .map_or((0, 0), |&(_, e, b)| (e, b));
    assert_eq!(
        (tf.errors.len(), unread),
        wanted,
        "{name} against {output}: (parse errors, unread blocks): got = left, wanted = right; {:?}",
        tf.errors
    );
    tf
}

/// The files with lines the parser does not follow, and blocks whose
/// pattern or modifiers it cannot read, by count: (file, parse errors,
/// unread blocks). The parser reads on past both; a file not listed has
/// neither.
const UNREAD: &[(u32, usize, usize)] = &[
    // Patterns pcre2test rejects (`newline=bad`, an odd-length hex pattern).
    (2, 0, 8),
    // `#load` and `#pop`, and the lines between them.
    (17, 5, 0),
    // `#save`, `#load` and `#pop`, and the lines between them.
    (20, 36, 0),
    // `#if ebcdic-nl25`.
    (28, 1, 0),
];

/// The patterns whose result differs by width, pinned by file and line:
/// each width's error code (`None` where it compiles, and the widths that
/// compile must agree), and why.
const EXCUSED: &[(u32, usize, [Option<i32>; 3], &str)] = &[
    (10, 466, VERB_NAME_U8, NAME_UNITS),
    (10, 473, SURROGATE_U16, SURROGATES),
    (10, 476, SURROGATE_U16, SURROGATES),
    (10, 497, GROUP_NAME_U8, NAME_UNITS),
    (12, 375, SURROGATE_U16, SURROGATES),
    (12, 378, SURROGATE_U16, SURROGATES),
    (12, 402, SURROGATE_U16, SURROGATES),
    (22, 6, NO_C, ABI_031),
    (22, 12, NO_C, ABI_031),
    (22, 19, NO_C, ABI_031),
    (22, 21, NO_C, ABI_031),
    (22, 27, NO_C, ABI_031),
    (22, 31, NO_C, ABI_031),
    (22, 36, NO_C, ABI_031),
    (22, 41, NO_C, ABI_031),
    (22, 44, NO_C, ABI_031),
    (22, 47, NO_C, ABI_031),
    (22, 59, NO_C, ABI_031),
    (22, 69, NO_C, ABI_031),
    (22, 74, NO_C, ABI_031),
    (22, 79, NO_C, ABI_031),
    (22, 86, NO_C, ABI_031),
    (22, 93, NO_C, ABI_031),
    (22, 97, NO_C, ABI_031),
    (22, 101, NO_C, ABI_031),
    (22, 104, NO_C, ABI_031),
];

/// Upstream's own: a name's length limit counts code units, and a
/// non-ASCII character is more units in UTF-8.
const NAME_UNITS: &str = "name length in code units";
const VERB_NAME_U8: [Option<i32>; 3] = [Some(codes::ERROR_VERB_NAME_TOO_LONG), None, None];
const GROUP_NAME_U8: [Option<i32>; 3] = [Some(codes::ERROR_SUBPATTERN_NAME_TOO_LONG), None, None];
/// Upstream's own: `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES` is refused at 16
/// bits.
const SURROGATES: &str = "surrogate escapes at 16 bits";
const SURROGATE_U16: [Option<i32>; 3] = [None, Some(codes::ERROR_NO_SURROGATES_IN_UTF16), None];
/// cg-pcre2's own (docs/abi-changes.md ABI-031): in UTF mode `\C` is error
/// 185 from the parser at 8 and 16 bits, where a unit can be part of a
/// character, and compiles at 32. Upstream compiles it at every width
/// except in a lookbehind (testinput22:12), so `ir/lookbehind.rs`'s error
/// 136 is not reached here.
const ABI_031: &str = "ABI-031: \\C in UTF mode";
const NO_C: [Option<i32>; 3] = [
    Some(codes::ERROR_BACKSLASH_C_LIBRARY_DISABLED),
    Some(codes::ERROR_BACKSLASH_C_LIBRARY_DISABLED),
    None,
];

#[test]
fn ir_is_the_same_at_every_width() {
    let mut compared = 0;
    let mut skipped: BTreeMap<&str, usize> = BTreeMap::new();
    let mut excused = Vec::new();
    let mut failures = Vec::new();
    for file in FILES {
        let tf = load_input(file);
        for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            if let Some(why) = upstream_per_width(pattern) {
                *skipped.entry(why).or_default() += 1;
                continue;
            }
            let co = compile_options(block, mods);
            // Outside UTF mode a character is a code unit, whose range is the
            // width's (a negated class reaches 0xff at 8 bits, 0xffff at 16):
            // not the same scalar text.
            let utf = co.options & UTF != 0 || pattern.starts_with(b"(*UTF)");
            if !utf {
                *skipped.entry("not UTF mode").or_default() += 1;
                continue;
            }
            let Some(text) = scalars(pattern, utf) else {
                *skipped.entry("not UTF-8").or_default() += 1;
                continue;
            };
            let (Some(p8), Some(p16), Some(p32)) = (
                encode::<u8>(&text, utf),
                encode::<u16>(&text, utf),
                encode::<u32>(&text, utf),
            ) else {
                *skipped.entry("not representable").or_default() += 1;
                continue;
            };
            let r8 = ir_text(&p8, &co);
            let r16 = ir_text(&p16, &co);
            let r32 = ir_text(&p32, &co);
            if r8 == r16 && r16 == r32 {
                compared += 1;
                continue;
            }
            let codes = [&r8, &r16, &r32].map(|r| r.as_ref().err().copied());
            let mut oks = [&r8, &r16, &r32].into_iter().filter(|r| r.is_ok());
            let oks_agree = oks.next().is_none_or(|first| oks.all(|r| r == first));
            if oks_agree
                && EXCUSED
                    .iter()
                    .any(|&(f, l, c, _)| (f, l, c) == (file, block.line, codes))
            {
                excused.push((file, block.line));
                continue;
            }
            failures.push(format!(
                "testinput{file}:{} /{}/ {:#x}:\n  u8  {r8:?}\n  u16 {r16:?}\n  u32 {r32:?}",
                block.line,
                String::from_utf8_lossy(pattern),
                co.options,
            ));
        }
    }
    println!(
        "{compared} patterns the same at every width; {} excused; skipped {skipped:?}",
        excused.len()
    );
    for f in failures.iter().take(20) {
        println!("{f}");
    }
    // A stale entry would excuse a difference that reappears elsewhere.
    let pinned: Vec<_> = EXCUSED.iter().map(|&(f, l, _, _)| (f, l)).collect();
    assert_eq!(
        excused, pinned,
        "excused patterns: got = left, wanted = right"
    );
    // Near the measured 3712, so a pattern that stops being compared shows.
    assert!(compared >= 3700, "{compared}");
    assert!(
        failures.is_empty(),
        "{} patterns differ by width",
        failures.len()
    );
}
