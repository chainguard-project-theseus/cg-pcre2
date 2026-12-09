//! The study and auto-possessification at the 16- and 32-bit widths
//! (#179, design 4.1 and 4.9), against PCRE2 10.49's own test output.
//!
//! Every pattern of `testinput2`, `testinput5`, `testinput11` and
//! `testinput12` that upstream compiles at a width is compiled at that
//! width through the wide pipeline (`parse::<U>`, lowering for the width,
//! `analysis::run_width`, `compile::compile::<U>`), and its program must
//! verify. Where upstream's output prints `/I` lines, the study's facts
//! (`May match empty string`, auto-anchoring, the first code unit or the
//! start bitmap, the last code unit and the minimum length) must be the
//! lines it prints. `RunTest` checks the 16- and 32-bit libraries against
//! the same `testoutput2` and `testoutput5` as the 8-bit one, and against
//! `testoutput11-16`, `-32` and `testoutput12-16`, `-32` for the
//! width-specific tests. Each block's plain subjects are run with and
//! without the start-of-match facts, which must not change a result.
//! Then more `/I` output and auto-possessification choices from
//! `pcre2test -16` and `-32`, for the rules the files do not reach.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::MatchOptions;
use cg_pcre2::compile::{self, Settings};
use cg_pcre2::driver::{self, Pattern, PatternFacts};
use cg_pcre2::options::*;
use cg_pcre2::tables::Tables;
use cg_pcre2::vm::{self, CodeUnit, Program};
use cg_pcre2::{CompileError, CompileOptions, Info, Width};
use cg_pcre2_syntax::ir::{self, LowerOptions};
use cg_pcre2_syntax::parse::{self, ParseOptions};
use cg_pcre2_testdata::{
    Block, CompileExpect, Modifier, Piece, TESTDATA, parse as parse_testfile, parse_modifiers,
};

// ---- The wide pipeline ----

/// What a wide compile gives: the facts and the verified program.
struct Compiled<U> {
    info: Info,
    program: vm::VerifiedProgram<U>,
}

/// Compiles `pattern` at `U`'s width as the compile pipeline does
/// (`engine.rs`), with the wide analysis and compiler.
fn compile_wide<U: CodeUnit>(
    pattern: &[U],
    co: &CompileOptions,
) -> Result<Compiled<U>, CompileError> {
    let tables = co.tables.as_deref().map(|t| t.as_slice());
    let po = ParseOptions {
        options: co.options,
        extra_options: co.extra_options,
        parens_nest_limit: co.parens_nest_limit,
        max_pattern_length: co.max_pattern_length,
        newline: co.newline,
        bsr: co.bsr,
    };
    let err = |e: parse::ParseError| CompileError {
        code: e.code,
        offset: e.offset,
    };
    let ast = parse::parse_with_tables(pattern, &po, tables).map_err(err)?;
    // One byte per code unit for lowering's error offsets (design 4.9).
    let text: Vec<u8> = pattern
        .iter()
        .map(|u| u8::try_from(u.value()).unwrap_or(0xff))
        .collect();
    let lo = LowerOptions {
        pattern: &text,
        newline: co.newline,
        bsr: co.bsr,
        max_varlookbehind: co.max_varlookbehind,
        width: U::WIDTH,
    };
    let mut ir = ir::lower_with_tables(&ast, &lo, tables).map_err(err)?;
    // The basics `engine.rs` fills from the IR before the analysis.
    let mut info = Info {
        all_options: ir.options.compile,
        arg_options: co.options,
        backref_max: ir.facts.max_backref,
        capture_count: ir.captures,
        has_cr_or_lf: ir.facts.has_cr_or_lf,
        match_limit: ir.limits.match_limit,
        depth_limit: ir.limits.depth,
        heap_limit: ir.limits.heap,
        newline: ir.newline,
        bsr: ir.bsr,
        max_lookbehind: max_lookbehind(&ir),
        ..Info::default()
    };
    cg_pcre2::analysis::run_width(&mut ir, co, &mut info, U::WIDTH)?;
    let settings = Settings {
        tables: co
            .tables
            .as_ref()
            .map_or_else(Tables::default, |t| Tables::from_bytes(t)),
        recursion_guard: None,
        ordered: false,
    };
    let prog: Program<U> = compile::compile(&ir, &settings)?;
    if compile::compiled_size(&prog, 0) > co.max_pattern_compiled_length {
        return Err(CompileError {
            code: cg_pcre2::codes::ERROR_PATTERN_COMPILED_SIZE_TOO_BIG,
            offset: 0,
        });
    }
    let program = vm::verify(prog).unwrap_or_else(|e| panic!("verify: {e:?}"));
    Ok(Compiled { info, program })
}

/// `PCRE2_INFO_MAXLOOKBEHIND`, as `engine.rs` computes it.
fn max_lookbehind(ir: &ir::Ir) -> u32 {
    use cg_pcre2_syntax::ir::{Anchor, LookDirection, NodeKind};
    let mut max = 0;
    let mut looks_back = false;
    for node in &ir.nodes {
        match &node.kind {
            NodeKind::Lookaround(l) if l.direction == LookDirection::Behind => {
                if let Some(len) = l.length {
                    max = max.max(len.max);
                }
            }
            NodeKind::Assertion(Anchor::WordBoundary { .. } | Anchor::SubjectStart) => {
                looks_back = true;
            }
            _ => {}
        }
    }
    if max == 0 && looks_back { 1 } else { max }
}

// ---- pcre2test's rendering ----

fn printable(c: u32) -> bool {
    (0x20..0x7f).contains(&c)
}

/// A first or last code unit as `pcre2test` prints it (`pchar`).
fn unit(c: u32) -> String {
    match char::from_u32(c) {
        Some(ch) if c != 0xff && printable(c) => format!("'{ch}'"),
        _ if c < 0x100 => format!("\\x{c:02x}"),
        _ => format!("\\x{{{c:02x}}}"),
    }
}

/// The study lines `pcre2test` prints for `info`; auto-anchoring is the
/// line `ANCHORED`.
fn render(info: &Info, co: &CompileOptions) -> Vec<String> {
    let mut out = Vec::new();
    if info.match_empty {
        out.push("May match empty string".to_string());
    }
    if info.all_options & ANCHORED != 0 && info.arg_options & ANCHORED == 0 {
        out.push("ANCHORED".to_string());
    }
    let caseless = |on: bool| if on { " (caseless)" } else { "" };
    match info.first_code_type {
        CodeUnitKind::StartOfLine => {
            out.push("First code unit at start or follows newline".to_string());
        }
        CodeUnitKind::Fixed => out.push(format!(
            "First code unit = {}{}",
            unit(info.first_code_unit),
            caseless(info.first_code_caseless)
        )),
        CodeUnitKind::None => {
            if let Some(map) = &info.first_bitmap {
                let mut line = String::from("Starting code units:");
                let mut col = 24;
                for c in 0..256u32 {
                    if map[(c / 8) as usize] & (1 << (c % 8)) == 0 {
                        continue;
                    }
                    if col > 75 {
                        out.push(line);
                        line = String::from(" ");
                        col = 2;
                    }
                    match char::from_u32(c) {
                        Some(ch) if printable(c) && c != 0x20 => {
                            line.push_str(&format!(" {ch}"));
                            col += 2;
                        }
                        _ => {
                            line.push_str(&format!(" \\x{c:02x}"));
                            col += 5;
                        }
                    }
                }
                out.push(line);
            }
        }
    }
    if info.last_code_type == CodeUnitKind::Fixed {
        out.push(format!(
            "Last code unit = {}{}",
            unit(info.last_code_unit),
            caseless(info.last_code_caseless)
        ));
    }
    let start_optimize = co.optimization_flags & OPTIM_START_OPTIMIZE != 0
        && info.all_options & NO_START_OPTIMIZE == 0;
    if start_optimize {
        out.push(format!("Subject length lower bound = {}", info.min_length));
    }
    out
}

/// The study lines among the lines `pcre2test` printed after a pattern,
/// in [`render`]'s form; `None` when it printed no `/I` output.
fn study_lines(printed: &[&str]) -> Option<Vec<String>> {
    let mut out = Vec::new();
    let mut info = false;
    let mut compile_anchored = false;
    let mut overall_anchored = false;
    let mut in_bitmap = false;
    let anchored = |l: &str| l.split(' ').any(|w| w == "anchored");
    for &l in printed {
        if in_bitmap && l.starts_with("  ") && !l.starts_with("   ") {
            out.push(l.to_string());
            continue;
        }
        in_bitmap = false;
        if l.starts_with("Capture group count") {
            info = true;
        } else if let Some(rest) = l.strip_prefix("Compile options:") {
            compile_anchored = anchored(rest);
        } else if let Some(rest) = l.strip_prefix("Overall options:") {
            overall_anchored = anchored(rest);
        } else if l == "May match empty string"
            || l.starts_with("First code unit")
            || l.starts_with("Last code unit")
            || l.starts_with("Subject length lower bound")
        {
            out.push(l.to_string());
        } else if l.starts_with("Starting code units:") {
            out.push(l.to_string());
            in_bitmap = true;
        }
    }
    if overall_anchored && !compile_anchored {
        let at = usize::from(out.first().is_some_and(|l| l == "May match empty string"));
        out.insert(at, "ANCHORED".to_string());
    }
    info.then_some(out)
}

// ---- Reading the test files ----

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
    ("no_utf_check", NO_UTF_CHECK),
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

/// Modifiers whose effect this test does not model (other tables, the
/// POSIX and conversion APIs).
const UNMODELLED: &[&str] = &["tables", "locale", "posix", "posix_nosub", "convert"];

fn bit(table: &[(&str, u32)], name: &str) -> Option<u32> {
    table.iter().find(|(n, _)| *n == name).map(|&(_, b)| b)
}

fn flag(mods: &[Modifier], name: &str) -> bool {
    mods.iter()
        .rev()
        .find(|m| m.name == name)
        .is_some_and(|m| !m.off)
}

/// The compile options of a block, or `None` when it needs a modifier
/// this test does not model.
fn compile_options(block: &Block, mods: &[Modifier]) -> Option<CompileOptions> {
    compile_options_with(mods, block.newline_default, block.forbid_utf)
}

/// The compile options `mods` give, with `#newline_default` and
/// `#forbid_utf` in force.
fn compile_options_with(
    mods: &[Modifier],
    newline_default: u32,
    forbid_utf: bool,
) -> Option<CompileOptions> {
    let mut co = CompileOptions::default();
    let mut newline_set = false;
    for m in mods {
        if UNMODELLED.contains(&m.name) {
            return None;
        }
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
            let nl = names.iter().position(|n| n.eq_ignore_ascii_case(value))?;
            newline_set = nl != 0;
            co.newline = if nl == 0 { 2 } else { u32::try_from(nl).ok()? };
        } else if m.name == "bsr" {
            let value = m.value.as_deref().unwrap_or_default();
            co.bsr = if value.eq_ignore_ascii_case("anycrlf") {
                2
            } else {
                1
            };
        } else if m.name == "max_varlookbehind" {
            co.max_varlookbehind = u32::try_from(m.number()?).ok()?;
        } else if m.name == "parens_nest_limit" {
            co.parens_nest_limit = u32::try_from(m.number()?).ok()?;
        } else if m.name == "optimization_none" {
            co.optimization_flags = 0;
        } else if m.name == "optimization_full" {
            co.optimization_flags = OPTIMIZATION_ALL;
        } else if m.name == "auto_possess_off" {
            co.optimization_flags &= !OPTIM_AUTO_POSSESS;
        } else if m.name == "auto_possess" {
            co.optimization_flags |= OPTIM_AUTO_POSSESS;
        } else if m.name == "dotstar_anchor_off" {
            co.optimization_flags &= !OPTIM_DOTSTAR_ANCHOR;
        } else if m.name == "dotstar_anchor" {
            co.optimization_flags |= OPTIM_DOTSTAR_ANCHOR;
        } else if m.name == "start_optimize_off" {
            co.optimization_flags &= !OPTIM_START_OPTIMIZE;
        } else if m.name == "start_optimize" {
            co.optimization_flags |= OPTIM_START_OPTIMIZE;
        }
    }
    if !newline_set && newline_default != 0 {
        co.newline = newline_default;
    }
    if forbid_utf && co.options & LITERAL == 0 {
        co.options |= NEVER_UTF | NEVER_UCP;
    }
    Some(co)
}

/// pcre2test's `utf8_to_ord`: RFC 2279 UTF-8, up to six bytes, surrogates
/// allowed. `None` for a malformed sequence.
fn utf8_values(s: &[u8]) -> Option<Vec<u32>> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(&b) = s.get(i) {
        let (extra, init) = match b {
            0x00..=0x7f => (0, u32::from(b)),
            0xc0..=0xdf => (1, u32::from(b & 0x1f)),
            0xe0..=0xef => (2, u32::from(b & 0x0f)),
            0xf0..=0xf7 => (3, u32::from(b & 0x07)),
            0xf8..=0xfb => (4, u32::from(b & 0x03)),
            0xfc..=0xfd => (5, u32::from(b & 0x01)),
            _ => return None,
        };
        let mut c = init;
        for k in 1..=extra {
            let t = *s.get(i + k)?;
            if t & 0xc0 != 0x80 {
                return None;
            }
            c = (c << 6) | u32::from(t & 0x3f);
        }
        out.push(c);
        i += extra + 1;
    }
    Some(out)
}

/// The pattern as pcre2test passes it to the library of `U`'s width
/// (`to16`, `to32`): UTF-8 decoded in UTF mode or with `utf8_input`,
/// otherwise one unit a byte. `None` where pcre2test refuses it.
fn pattern_units<U: CodeUnit>(pattern: &[u8], utf_input: bool, utf: bool) -> Option<Vec<U>> {
    if !utf_input {
        return pattern
            .iter()
            .map(|&b| U::from_value(u32::from(b)))
            .collect();
    }
    let mut out = Vec::new();
    for c in utf8_values(pattern)? {
        if c > 0x10_ffff && utf {
            return None;
        }
        if U::WIDTH == Width::W16 && c > 0xffff {
            if !utf {
                return None;
            }
            let v = c - 0x1_0000;
            out.push(U::from_value(0xd800 | (v >> 10))?);
            out.push(U::from_value(0xdc00 | (v & 0x3ff))?);
        } else {
            out.push(U::from_value(c)?);
        }
    }
    Some(out)
}

/// The output lines that follow the echo of a block's pattern lines, up
/// to the next blank line or subject line; `/B` code between its rules of
/// dashes is skipped.
fn printed_after<'o>(
    input: &[&str],
    output: &[&'o str],
    pos: &mut usize,
    block: &Block,
) -> Option<Vec<&'o str>> {
    let line = block.line.checked_sub(1)?;
    let first = *input.get(line)?;
    let start = *pos + output.get(*pos..)?.iter().position(|l| *l == first)?;
    // A pattern may go on over several lines, each echoed; pcre2test
    // joins them with newlines.
    let more = block
        .pattern
        .as_ref()
        .map_or(0, |p| p.iter().filter(|&&b| b == b'\n').count());
    let start = start + more;
    let mut end = start + 1;
    let mut in_code = false;
    while let Some(l) = output.get(end) {
        if l.starts_with("------") {
            in_code = !in_code;
        } else if !in_code && (l.trim().is_empty() || l.starts_with("    ") || l.starts_with("\\="))
        {
            break;
        }
        end += 1;
    }
    *pos = end;
    Some(output.get(start + 1..end)?.to_vec())
}

fn read_lines(name: &str) -> Vec<u8> {
    std::fs::read(format!("{TESTDATA}/{name}")).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The results of one test file at one width.
#[derive(Default)]
struct Tally {
    compiled: usize,
    studied: usize,
    subjects: usize,
    failures: Vec<String>,
}

/// A subject line as `pcre2test` passes it to the library of `U`'s width:
/// the line's UTF-8 decoded in UTF mode, else a unit a byte, and escaped
/// values as units. `None` for a repeat or a value that does not fit.
fn subject_units<U: CodeUnit>(pieces: &[Piece], utf: bool) -> Option<Vec<U>> {
    let mut chars = Vec::new();
    let mut bytes = Vec::new();
    for piece in pieces {
        match piece {
            Piece::Byte(b) => bytes.push(*b),
            Piece::Char(c, _) => {
                if utf {
                    chars.extend(utf8_values(&bytes)?);
                } else {
                    chars.extend(bytes.iter().map(|&b| u32::from(b)));
                }
                bytes.clear();
                chars.push(*c);
            }
            Piece::Repeat(..) => return None,
        }
    }
    if utf {
        chars.extend(utf8_values(&bytes)?);
    } else {
        chars.extend(bytes.iter().map(|&b| u32::from(b)));
    }
    let mut out = Vec::new();
    for c in chars {
        if utf && U::WIDTH == Width::W16 && c > 0xffff {
            let v = c.checked_sub(0x1_0000).filter(|&v| v < 0x10_0000)?;
            out.push(U::from_value(0xd800 | (v >> 10))?);
            out.push(U::from_value(0xdc00 | (v & 0x3ff))?);
        } else {
            out.push(U::from_value(c)?);
        }
    }
    Some(out)
}

/// Runs the block's plain subject lines with the study's first code unit,
/// start bitmap, required code unit and minimum length and without them:
/// those facts may only skip work, never change a result. Patterns with verbs or callouts, whose results upstream lets
/// the start-of-match optimizations change, are left out. Returns the
/// number of subjects run.
fn same_without_start_facts<U: CodeUnit>(
    c: &Compiled<U>,
    block: &Block,
    utf: bool,
    at: &str,
    tally: &mut Tally,
) -> usize {
    let pattern = block.pattern.as_deref().unwrap_or_default();
    let observable = |needle: &[u8]| pattern.windows(needle.len()).any(|w| w == needle);
    if observable(b"(*") || observable(b"(?C") || c.info.all_options & AUTO_CALLOUT != 0 {
        return 0;
    }
    let with = PatternFacts::from_info(&c.info);
    // Anchoring and the start-of-line rule are kept: where they skip a
    // CRLF their effect is observable upstream too.
    let without = PatternFacts {
        first_unit: None,
        start_bitmap: None,
        req_unit: None,
        min_length: 0,
        ..with
    };
    let mut count = 0;
    for subject in &block.subjects {
        let Ok(line) = &subject.parsed else {
            continue;
        };
        if !line.modifiers.is_empty() || !subject.defaults.is_empty() {
            continue;
        }
        let Some(units) = subject_units::<U>(&line.pieces, utf) else {
            continue;
        };
        let run = |facts: PatternFacts| {
            let p = Pattern {
                program: &c.program,
                facts,
            };
            let mut ov = vec![UNSET; 2 * (c.program.captures as usize + 1)];
            let mut state = vm::MatchState::new();
            let r = driver::run(
                &p,
                &units,
                0,
                &MatchOptions::default(),
                &mut state,
                &mut ov,
                None,
            );
            r.map(|r| (r.status, ov))
        };
        count += 1;
        let (a, b) = (run(with), run(without));
        if a != b {
            tally.failures.push(format!(
                "{at} on line {}: with the start facts {a:?}, without {b:?}",
                subject.line
            ));
        }
    }
    count
}

/// Compiles every block of `testinput<n>` that upstream compiles at `U`'s
/// width (from `output`), verifies its program and compares its study
/// lines with upstream's.
fn check_file<U: CodeUnit>(n: u32, output: &str) -> Tally {
    let input_bytes = read_lines(&format!("testinput{n}"));
    let output_bytes = read_lines(output);
    let tf = parse_testfile(&format!("testinput{n}"), &input_bytes, &output_bytes);
    assert!(tf.errors.is_empty(), "{output}: {:?}", tf.errors);
    let input_text = String::from_utf8_lossy(&input_bytes);
    let output_text = String::from_utf8_lossy(&output_bytes);
    let input: Vec<&str> = input_text.split('\n').collect();
    let out_lines: Vec<&str> = output_text.split('\n').collect();
    let mut pos = 0;
    let mut tally = Tally::default();
    for block in &tf.blocks {
        let printed = printed_after(&input, &out_lines, &mut pos, block);
        let (Ok(pattern), Ok(mods), CompileExpect::Compiled) =
            (&block.pattern, &block.modifiers, &block.compile)
        else {
            continue;
        };
        let Some(co) = compile_options(block, mods) else {
            continue;
        };
        let utf = co.options & UTF != 0;
        let Some(units) = pattern_units::<U>(pattern, utf || flag(mods, "utf8_input"), utf) else {
            continue;
        };
        let want = printed.as_deref().and_then(study_lines);
        let at = format!(
            "{output}:{} {:?}",
            block.line,
            String::from_utf8_lossy(pattern)
        );
        match compile_wide(&units, &co) {
            Ok(c) => {
                tally.compiled += 1;
                assert!(!c.program.insts.is_empty(), "{at}: empty program");
                tally.subjects += same_without_start_facts(&c, block, utf, &at, &mut tally);
                if let Some(want) = want {
                    tally.studied += 1;
                    let got = render(&c.info, &co);
                    if got != want {
                        tally
                            .failures
                            .push(format!("{at}\n  want {want:?}\n  got  {got:?}"));
                    }
                }
            }
            Err(e) => tally
                .failures
                .push(format!("{at}: upstream compiles it, cg-pcre2 gives {e:?}")),
        }
    }
    tally
}

fn check<U: CodeUnit>(files: &[(u32, &str)]) {
    let mut failures = Vec::new();
    for &(n, output) in files {
        let t = check_file::<U>(n, output);
        println!(
            "{output} at {:?}: {} compiled, {} with study lines, {} subjects, {} differ",
            U::WIDTH,
            t.compiled,
            t.studied,
            t.subjects,
            t.failures.len()
        );
        assert!(t.compiled > 20, "{output}: only {} compiled", t.compiled);
        failures.extend(t.failures);
    }
    assert!(
        failures.is_empty(),
        "{} differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn study_facts_16() {
    check::<u16>(&[
        (2, "testoutput2"),
        (5, "testoutput5"),
        (11, "testoutput11-16"),
        (12, "testoutput12-16"),
    ]);
}

#[test]
fn study_facts_32() {
    check::<u32>(&[
        (2, "testoutput2"),
        (5, "testoutput5"),
        (11, "testoutput11-32"),
        (12, "testoutput12-32"),
    ]);
}

// ---- Auto-possessification ----

/// The repeats upstream may possessify, in pattern order (as
/// `analysis_possess.rs` lists them): `P` for a possessive one, `N` for
/// one that is not.
fn listing(ir: &ir::Ir) -> String {
    use cg_pcre2_syntax::ir::{Greed, NodeId, NodeKind};
    let is_char = |k: &NodeKind| {
        matches!(
            k,
            NodeKind::Literal(_)
                | NodeKind::CaselessLiteral(_)
                | NodeKind::Class(_)
                | NodeKind::Property(_)
                | NodeKind::AnyChar
                | NodeKind::AnyNotNewline
                | NodeKind::AnyCodeUnit
                | NodeKind::AnyNewline
                | NodeKind::ExtendedGrapheme
        )
    };
    let mut out = String::new();
    let mut stack = vec![ir.root];
    while let Some(id) = stack.pop() {
        let node = &ir.nodes[id.index()];
        if let NodeKind::Repeat(r) = &node.kind
            && is_char(&ir.nodes[r.child.index()].kind)
        {
            if r.max != Some(r.min) && r.max != Some(0) {
                out.push(if r.greed == Greed::Possessive {
                    'P'
                } else {
                    'N'
                });
            }
            continue;
        }
        let mut kids: Vec<NodeId> = Vec::new();
        node.kind.for_each_child(|c| kids.push(c));
        stack.extend(kids.into_iter().rev());
    }
    out
}

/// The listing for `pattern` (UTF-16 or UTF-32 units of the text) after
/// the pass runs at `U`'s width.
fn possessive<U: CodeUnit>(pattern: &str, options: u32) -> String {
    let units: Vec<U> = match U::WIDTH {
        Width::W16 => pattern
            .encode_utf16()
            .map(|u| U::from_value(u32::from(u)).unwrap_or_else(|| panic!()))
            .collect(),
        _ => pattern
            .chars()
            .map(|c| U::from_value(u32::from(c)).unwrap_or_else(|| panic!()))
            .collect(),
    };
    let co = CompileOptions::with_options(options);
    let po = ParseOptions {
        options,
        ..ParseOptions::default()
    };
    let ast = parse::parse(&units, &po).unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
    let text: Vec<u8> = units
        .iter()
        .map(|u| u8::try_from(u.value()).unwrap_or(0xff))
        .collect();
    let lo = LowerOptions {
        width: U::WIDTH,
        ..LowerOptions::new(&text)
    };
    let mut ir = ir::lower(&ast, &lo).unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
    cg_pcre2::analysis::possess::run_width(&mut ir, &co, U::WIDTH)
        .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
    listing(&ir)
}

/// Upstream's choices at both wide widths (`pcre2test -16` and `-32` with
/// `/B`), where the wide libraries' rules for characters and classes
/// above 255 decide. The comment is the 8-bit library's choice where it
/// differs or the pattern is not valid there.
const POSSESS_WIDE: &[(&str, u32, &str)] = &[
    // Outside UTF and UCP a caseless character above 255 matches only
    // itself, but upstream's comparison still takes its other case.
    (r"(?i)\x{100}+\x{101}", 0, "N"),
    (r"(?i)[\x{100}]+\x{101}", 0, "N"),
    (r"(?i)\x{100}+[\x{101}]", 0, "N"),
    (r"(?i)\x{100}+\x{102}", 0, "P"),
    (r"\x{100}+\x{101}", 0, "P"),
    (r"\x{100}+[^a]", 0, "N"),
    (r"[^a]+\x{100}", 0, "N"),
    // OP_CLASS never matches above 255, OP_NCLASS always does.
    (r"[a-z]+\x{100}", 0, "P"),
    (r"[^a-z]+\x{100}", 0, "N"),
    (r"[a-z]+[^a-z]", 0, "P"),
    (r"[^a-z]+[a-z]", 0, "P"),
    // An OP_NCLASS is not compared as a bitmap (8-bit: P).
    (r"[^0-9]+\d", 0, "N"),
    // OP_XCLASS.
    (r"[^\x{100}-\x{200}]+a", 0, "N"),
    (r"[a\x{100}]+b", 0, "P"),
    (r"[a\x{100}]+\x{100}", 0, "N"),
    // Types cover the width's characters.
    (r"\h+\x{3000}", 0, "N"),
    (r"\h+\x{3001}", 0, "P"),
    (r"\W+\x{100}", 0, "N"),
    (r"\w+\x{100}", 0, "P"),
    // A negated class that holds every character above the width's
    // largest is an OP_CLASS of what it leaves below 256: a negated
    // escape (`[^\W]`, whose `\W` flips the negation) or a range to the
    // top (`XCLASS_HIGH_ANY`), #673.
    (r"[^\W]*\s*", 0, "PP"),
    (r"[^\S]*\w*", 0, "PP"),
    (r"[^\D]+\D", 0, "P"),
    (r"[^\W]+\x{100}", 0, "P"),
    (r"[^\W\x{100}]+\s", 0, "P"),
    (r"[^\W]+[^\w]", 0, "P"),
    (r"(?i)[^\W]+\s", 0, "P"),
    (r"[^[:^alpha:]]+\d", 0, "P"),
    (r"[^\d\W]+\s", 0, "P"),
    (r"[^\W]+\s", UCP, "N"),
    (r"[^\W]+\s", UTF, "P"),
    (r"[^\W\x{100}]+\s", UTF, "P"),
    (r"[^\x{100}-\x{10ffff}a]+a", UTF, "P"),
    (r"[^\x{100}-\x{10ffff}a]+b", UTF, "N"),
    // UTF mode.
    ("\\x{10000}+\\x{10001}", UTF, "P"),
    ("(?i)\\x{10400}+\\x{10428}", UTF, "N"),
];

#[test]
fn possessification_16_and_32() {
    let mut failures = Vec::new();
    for &(pattern, options, want) in POSSESS_WIDE {
        for (width, got) in [
            (16, possessive::<u16>(pattern, options)),
            (32, possessive::<u32>(pattern, options)),
        ] {
            if got != want {
                failures.push(format!("{width}: {pattern:?}: want {want}, got {got}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `\C` is OP_ALLANY outside UTF mode, which possessifies its repeat at
/// every width (#362, `pcre2test -16`/`-32` `/B`). In UTF mode it does not
/// compile (ABI-031).
#[test]
fn any_code_unit_possessification_by_width() {
    let rows: &[(&str, u32, &str, &str)] = &[(r"\C*\z", 0, "P", "P"), (r"\C?", 0, "P", "P")];
    for &(pattern, options, want16, want32) in rows {
        assert_eq!(
            possessive::<u16>(pattern, options),
            want16,
            "16: {pattern:?}"
        );
        assert_eq!(
            possessive::<u32>(pattern, options),
            want32,
            "32: {pattern:?}"
        );
    }
}

// A negated class whose ranges hold every character from 256 to the
// width's largest code unit (`max_char`, #686) is a bitmap `OP_CLASS`, so
// it is compared with the next class by bitmap: possessive at 16 bits,
// where `\x{ffff}` is the top, and not at 32 bits unless the range runs to
// `\x{ffffffff}`. libpcre2 10.49's auto-callout traces (pcre2test -16/-32)
// show the same.
#[test]
fn negated_class_to_the_largest_unit_by_width() {
    let p = r"[^\x{100}-\x{ffff}a]+[a\x{1000}]";
    assert_eq!(possessive::<u16>(p, 0), "P", "16: {p:?}");
    assert_eq!(possessive::<u32>(p, 0), "N", "32: {p:?}");
    let p = r"[^\x{100}-\x{ffffffff}a]+[a\x{1000}]";
    assert_eq!(possessive::<u32>(p, 0), "P", "32: {p:?}");
}

// ---- More of upstream's `/I` output ----

/// The study lines `pcre2test` printed, or `None` for a compile error.
type Lines = Option<&'static [&'static str]>;

/// `pcre2test -32` printed what `-16` printed.
const SAME: Lines = Some(&["(as the 16-bit library)"]);

/// Patterns whose study facts depend on the wide rules beyond what the
/// test files show, with the study lines PCRE2 10.49's `pcre2test -16` and
/// `-32` print for them (`None`: an error at that width). One row checks
/// the 8-bit rule shared with UTF-8 too (`[^\x{100}-\x{10ffff}]`, an
/// `OP_CLASS` of every character below 256).
#[rustfmt::skip]
const WIDE_STUDY: &[(&str, Lines, Lines)] = &[
    (r#"/\h/I"#, Some(&[r#"Starting code units: \x09 \x20 \xa0 \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\v/I"#, Some(&[r#"Starting code units: \x0a \x0b \x0c \x0d \x85 \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\R/I"#, Some(&[r#"Starting code units: \x0a \x0b \x0c \x0d \x85 \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\H/I"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\d/I"#, Some(&[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\D/I"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^ _ ` a b c"#, r#"  d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f \x80 \x81 \x82"#, r#"  \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91"#, r#"  \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0"#, r#"  \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf"#, r#"  \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe"#, r#"  \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd"#, r#"  \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc"#, r#"  \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb"#, r#"  \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa"#, r#"  \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\S/I"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x0e \x0f"#, r#"  \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19 \x1a \x1b \x1c \x1d \x1e"#, r#"  \x1f ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4 5 6 7 8 9 : ; < = > ? @ A B C"#, r#"  D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^ _ ` a b c d e f g h"#, r#"  i j k l m n o p q r s t u v w x y z { | } ~ \x7f \x80 \x81 \x82 \x83 \x84"#, r#"  \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92 \x93"#, r#"  \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1 \xa2"#, r#"  \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf \xb0 \xb1"#, r#"  \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf \xc0"#, r#"  \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf"#, r#"  \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde"#, r#"  \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed"#, r#"  \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc"#, r#"  \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\w/I"#, Some(&[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\W/I"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ [ \ ] ^ ` { | } ~ \x7f \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89"#, r#"  \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98"#, r#"  \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7"#, r#"  \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6"#, r#"  \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5"#, r#"  \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4"#, r#"  \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3"#, r#"  \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2"#, r#"  \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^a]b/I"#, Some(&[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/[^ab]/I"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y"#, r#"  Z [ \ ] ^ _ ` c d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f"#, r#"  \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e"#, r#"  \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d"#, r#"  \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac"#, r#"  \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb"#, r#"  \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca"#, r#"  \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9"#, r#"  \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8"#, r#"  \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7"#, r#"  \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[ab\x{100}]/I"#, Some(&[r#"Starting code units: a b \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[a\x{100}]/I"#, Some(&[r#"Starting code units: a \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^\x{100}\x{200}]/I"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^a\x{100}]/I"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y"#, r#"  Z [ \ ] ^ _ ` b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f"#, r#"  \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e"#, r#"  \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d"#, r#"  \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac"#, r#"  \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb"#, r#"  \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca"#, r#"  \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9"#, r#"  \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8"#, r#"  \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7"#, r#"  \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x00-\x{ffff}]/I"#, Some(&[r#"Subject length lower bound = 1"#]), Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y"#, r#"  Z [ \ ] ^ _ ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~"#, r#"  \x7f \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d"#, r#"  \x8e \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c"#, r#"  \x9d \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab"#, r#"  \xac \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba"#, r#"  \xbb \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9"#, r#"  \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8"#, r#"  \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7"#, r#"  \xe8 \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6"#, r#"  \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#])),
    (r#"/[\x00-\xff]/I"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y"#, r#"  Z [ \ ] ^ _ ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~"#, r#"  \x7f \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d"#, r#"  \x8e \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c"#, r#"  \x9d \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab"#, r#"  \xac \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba"#, r#"  \xbb \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9"#, r#"  \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8"#, r#"  \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7"#, r#"  \xe8 \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6"#, r#"  \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\xff]x/I"#, Some(&[r#"First code unit = \xff"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/\xffx|ab/I"#, Some(&[r#"Starting code units: a \xff"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/[\xfe\xff]/I"#, Some(&[r#"Starting code units: \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{e9}/I"#, Some(&[r#"First code unit = \xe9"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{e9}/I,utf"#, Some(&[r#"First code unit = \xe9 (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{e9}/I,ucp"#, Some(&[r#"First code unit = \xe9 (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{100}/I"#, Some(&[r#"First code unit = \x{100}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{100}/I,utf"#, Some(&[r#"First code unit = \x{100} (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{10400}/I,utf"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), Some(&[r#"First code unit = \x{10400} (caseless)"#, r#"Subject length lower bound = 1"#])),
    (r#"/(?i)\x{10400}x/I,utf"#, Some(&[r#"Starting code units: \xff"#, r#"Last code unit = 'x' (caseless)"#, r#"Subject length lower bound = 2"#]), Some(&[r#"First code unit = \x{10400} (caseless)"#, r#"Last code unit = 'x' (caseless)"#, r#"Subject length lower bound = 2"#])),
    (r#"/x(?i)\x{10400}/I,utf"#, Some(&[r#"First code unit = 'x'"#, r#"Subject length lower bound = 2"#]), Some(&[r#"First code unit = 'x'"#, r#"Last code unit = \x{10400} (caseless)"#, r#"Subject length lower bound = 2"#])),
    (r#"/x\x{10400}/I,utf"#, Some(&[r#"First code unit = 'x'"#, r#"Last code unit = \x{dc00}"#, r#"Subject length lower bound = 2"#]), Some(&[r#"First code unit = 'x'"#, r#"Last code unit = \x{10400}"#, r#"Subject length lower bound = 2"#])),
    (r#"/\x{10400}x/I,utf"#, Some(&[r#"First code unit = \x{d801}"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 2"#]), Some(&[r#"First code unit = \x{10400}"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 2"#])),
    (r#"/(?i)[\x{e9}\x{c9}]/I,utf"#, Some(&[r#"First code unit = \xe9 (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)k/I,utf"#, Some(&[r#"Starting code units: K k \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)k/I"#, Some(&[r#"First code unit = 'k' (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?=\x{10400})/I,utf"#, Some(&[r#"May match empty string"#, r#"First code unit = \x{d801}"#, r#"Last code unit = \x{dc00}"#, r#"Subject length lower bound = 1"#]), Some(&[r#"May match empty string"#, r#"First code unit = \x{10400}"#, r#"Subject length lower bound = 1"#])),
    (r#"/(?=(?i)\x{e9})./I,utf"#, Some(&[r#"First code unit = \xe9 (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?=(?i)\x{e9})./I"#, Some(&[r#"First code unit = \xe9"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?=(?i)\x{d800})./I"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), Some(&[r#"First code unit = \x{d800}"#, r#"Subject length lower bound = 1"#])),
    (r#"/a\C+b/I"#, Some(&[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), SAME),
    (r#"/(\x{100}|\x{101})x/I"#, Some(&[r#"Starting code units: \xff"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/(?i)(\x{e9}|\x{c9})x/I,utf"#, Some(&[r#"First code unit = \xc9 (caseless)"#, r#"Last code unit = 'x' (caseless)"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/(\x{ff}|\x{fe})/I"#, Some(&[r#"Starting code units: \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(a|\x{100})/I"#, Some(&[r#"Starting code units: a \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(a|\x{10400})/I,utf"#, Some(&[r#"Starting code units: a \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\p{L}]/I"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^\p{L}]/I"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\p{L}/I"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{3a3}/I,utf"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{3a3}/I,ucp"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{1e9e}/I,utf"#, Some(&[r#"First code unit = \x{1e9e} (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[[:alpha:]]/I"#, Some(&[r#"Starting code units: A B C D E F G H I J K L M N O P Q R S T U V W X Y Z"#, r#"  a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[[:^alpha:]]/I,utf"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ [ \ ] ^ _ ` { | } ~ \x7f \x80 \x81 \x82 \x83 \x84"#, r#"  \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92 \x93"#, r#"  \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1 \xa2"#, r#"  \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf \xb0 \xb1"#, r#"  \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf \xc0"#, r#"  \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf"#, r#"  \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde"#, r#"  \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed"#, r#"  \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc"#, r#"  \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{100}-\x{10ffff}]/I,utf"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^\x{100}-\x{10ffff}]/I,utf"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y"#, r#"  Z [ \ ] ^ _ ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~"#, r#"  \x7f \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d"#, r#"  \x8e \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c"#, r#"  \x9d \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab"#, r#"  \xac \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba"#, r#"  \xbb \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9"#, r#"  \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8"#, r#"  \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7"#, r#"  \xe8 \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6"#, r#"  \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{100}-\x{ffff}]/I"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[a-z\x{100}-\x{ffff}]/I"#, Some(&[r#"Starting code units: a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"  \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?[ [a-z] & [^m] ])/I"#, Some(&[r#"Starting code units: a b c d e f g h i j k l n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?[ [a-z\x{100}] - [m] ])/I"#, Some(&[r#"Starting code units: a b c d e f g h i j k l n o p q r s t u v w x y z \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?[[\x{100}-\x{200}] + [a] ])/I,utf"#, Some(&[r#"Starting code units: a \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/a*\x{10400}/I,utf"#, Some(&[r#"Starting code units: a \xff"#, r#"Last code unit = \x{dc00}"#, r#"Subject length lower bound = 1"#]), Some(&[r#"Starting code units: a \xff"#, r#"Last code unit = \x{10400}"#, r#"Subject length lower bound = 1"#])),
    (r#"/a?\x{100}/I"#, Some(&[r#"Starting code units: a \xff"#, r#"Last code unit = \x{100}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\x{d7ff}\x{e000}/I,utf"#, Some(&[r#"First code unit = \x{d7ff}"#, r#"Last code unit = \x{e000}"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/\x{ffff}\x{10000}/I,utf"#, Some(&[r#"First code unit = \x{ffff}"#, r#"Last code unit = \x{dc00}"#, r#"Subject length lower bound = 2"#]), Some(&[r#"First code unit = \x{ffff}"#, r#"Last code unit = \x{10000}"#, r#"Subject length lower bound = 2"#])),
    (r#"/\x{10000}\x{10000}/I,utf"#, Some(&[r#"First code unit = \x{d800}"#, r#"Last code unit = \x{dc00}"#, r#"Subject length lower bound = 2"#]), Some(&[r#"First code unit = \x{10000}"#, r#"Last code unit = \x{10000}"#, r#"Subject length lower bound = 2"#])),
    (r#"/\x{10000}+/I,utf"#, Some(&[r#"First code unit = \x{d800}"#, r#"Last code unit = \x{dc00}"#, r#"Subject length lower bound = 1"#]), Some(&[r#"First code unit = \x{10000}"#, r#"Subject length lower bound = 1"#])),
    (r#"/[\x{10000}-\x{10010}]/I,utf"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\N{U+10400}?b/I,utf"#, Some(&[r#"Starting code units: b \xff"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(*UTF)\x{10400}/I"#, Some(&[r#"First code unit = \x{d801}"#, r#"Last code unit = \x{dc00}"#, r#"Subject length lower bound = 1"#]), Some(&[r#"First code unit = \x{10400}"#, r#"Subject length lower bound = 1"#])),
    (r#"/\x{85}+/I"#, Some(&[r#"First code unit = \x85"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{85}\x{2028}]/I"#, Some(&[r#"Starting code units: \x85 \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\x{2028}|\x{2029}/I"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{212a}/I,utf"#, Some(&[r#"Starting code units: K k \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{212a}/I,ucp"#, Some(&[r#"Starting code units: K k \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{212a}k]/I,ucp"#, Some(&[r#"Starting code units: k \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)[^k]/I,utf"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)[^\x{100}]/I"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^\x{100}]/I"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{130}/I,utf,turkish_casing"#, Some(&[r#"Starting code units: i \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\x{ff}?\x{100}/I"#, Some(&[r#"Starting code units: \xff"#, r#"Last code unit = \x{100}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{100}x/I,ucp"#, Some(&[r#"First code unit = \x{100} (caseless)"#, r#"Last code unit = 'x' (caseless)"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/x(?i)\x{100}/I,ucp"#, Some(&[r#"First code unit = 'x'"#, r#"Last code unit = \x{100} (caseless)"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/[\x{100}\x{101}]/I,ucp"#, Some(&[r#"First code unit = \x{100} (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{101}\x{100}]x/I"#, Some(&[r#"Starting code units: \xff"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/(?i)[\x{100}]/I"#, Some(&[r#"First code unit = \x{100}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{fb01}/I,utf"#, Some(&[r#"First code unit = \x{fb01}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{1f88}/I,utf"#, Some(&[r#"First code unit = \x{1f88} (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?r)(?i)k/I,utf"#, Some(&[r#"First code unit = 'k' (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{10400}\x{10428}]/I,utf"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), Some(&[r#"First code unit = \x{10400} (caseless)"#, r#"Subject length lower bound = 1"#])),
    (r#"/(?i)\x{10428}|\x{10400}/I,utf"#, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\x{d800}/I"#, Some(&[r#"First code unit = \x{d800}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\x{dc00}\x{d800}/I"#, Some(&[r#"First code unit = \x{dc00}"#, r#"Last code unit = \x{d800}"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/(?i)\x{d800}/I"#, Some(&[r#"First code unit = \x{d800}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{d800}x/I"#, Some(&[r#"First code unit = \x{d800}"#, r#"Last code unit = 'x' (caseless)"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/x(?i)\x{dc00}/I"#, Some(&[r#"First code unit = 'x'"#, r#"Last code unit = \x{dc00}"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/\h+a|\v+b/I"#, Some(&[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20 \x85 \xa0 \xff"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/[\x{a0}\x{3000}]/I"#, Some(&[r#"Starting code units: \xa0 \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{a0}\x{3000}]/I,utf"#, Some(&[r#"Starting code units: \xa0 \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\Ra/I"#, Some(&[r#"Starting code units: \x0a \x0b \x0c \x0d \x85 \xff"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/^\x{100}/Im"#, Some(&[r#"First code unit at start or follows newline"#, r#"Last code unit = \x{100}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?m)^\x{100}|\x{200}/I"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{100}-\x{2ff}]?x/I"#, Some(&[r#"Starting code units: x \xff"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?=\x{100})\x{100}?/I"#, Some(&[r#"May match empty string"#, r#"First code unit = \x{100}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?=\x{100})\x{101}*/I"#, Some(&[r#"May match empty string"#, r#"First code unit = \x{100}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?=(?i)\x{100})\x{101}*/I,ucp"#, Some(&[r#"May match empty string"#, r#"First code unit = \x{100} (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?=\x{10400})./I,utf"#, Some(&[r#"First code unit = \x{d801}"#, r#"Last code unit = \x{dc00}"#, r#"Subject length lower bound = 1"#]), Some(&[r#"First code unit = \x{10400}"#, r#"Subject length lower bound = 1"#])),
    (r#"/\x{10400}?\x{10401}/I,utf"#, Some(&[r#"Starting code units: \xff"#, r#"Last code unit = \x{dc01}"#, r#"Subject length lower bound = 1"#]), Some(&[r#"Starting code units: \xff"#, r#"Last code unit = \x{10401}"#, r#"Subject length lower bound = 1"#])),
    (r#"/\x{ff}?\x{fe}/I"#, Some(&[r#"Starting code units: \xfe \xff"#, r#"Last code unit = \xfe"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\d?\x{100}/I"#, Some(&[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 \xff"#, r#"Last code unit = \x{100}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\D?\x{100}/I,utf"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^ _ ` a b c"#, r#"  d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f \x80 \x81 \x82"#, r#"  \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91"#, r#"  \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0"#, r#"  \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf"#, r#"  \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe"#, r#"  \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd"#, r#"  \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc"#, r#"  \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb"#, r#"  \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa"#, r#"  \xfb \xfc \xfd \xfe \xff"#, r#"Last code unit = \x{100}"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^\d]?x/I"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^ _ ` a b c"#, r#"  d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f \x80 \x81 \x82"#, r#"  \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91"#, r#"  \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0"#, r#"  \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf"#, r#"  \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe"#, r#"  \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd"#, r#"  \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc"#, r#"  \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb"#, r#"  \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa"#, r#"  \xfb \xfc \xfd \xfe \xff"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\W\d]/I"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ [ \ ] ^ ` { | } ~ \x7f \x80 \x81 \x82 \x83 \x84 \x85"#, r#"  \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92 \x93 \x94"#, r#"  \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1 \xa2 \xa3"#, r#"  \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf \xb0 \xb1 \xb2"#, r#"  \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf \xc0 \xc1"#, r#"  \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf \xd0"#, r#"  \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde \xdf"#, r#"  \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed \xee"#, r#"  \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd"#, r#"  \xfe \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\w\x{100}]/I"#, Some(&[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"  \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{ff}/I"#, Some(&[r#"First code unit = \xff"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{ff}/I,ucp"#, Some(&[r#"First code unit = \xff (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{ff}/I,utf"#, Some(&[r#"First code unit = \xff (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/(?i)\x{178}/I,ucp"#, Some(&[r#"First code unit = \x{178} (caseless)"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\x{ffffffff}/I"#, None, Some(&[r#"First code unit = \x{ffffffff}"#, r#"Subject length lower bound = 1"#])),
    (r#"/(?i)\x{10ffff}/I"#, None, Some(&[r#"First code unit = \x{10ffff}"#, r#"Subject length lower bound = 1"#])),
    (r#"/(?i)\x{110000}/I"#, None, Some(&[r#"First code unit = \x{110000}"#, r#"Subject length lower bound = 1"#])),
    // A literal from 0x80000000 skips only the one- and two-character
    // optimizations; the class still leaves its property tests out when
    // its other items hold every character from 256 up, and its
    // single character is the first code unit (#675).
    (r#"/[^\d\x{80000000}\W\pL]/I"#, None, Some(&[r#"First code unit = '_'"#, r#"Subject length lower bound = 1"#])),
    (r#"/[^\d\x{ff000080}\W\pL]/I"#, None, Some(&[r#"First code unit = '_'"#, r#"Subject length lower bound = 1"#])),
    (r#"/[^\d\x{7fffffff}\W\pL]/I"#, None, Some(&[r#"First code unit = '_'"#, r#"Subject length lower bound = 1"#])),
    (r#"/[^\d\x{80000000}\W\pL]/I,ucp"#, None, Some(&[r#"Subject length lower bound = 1"#])),
    (r#"/[^\d\x{80000000}\W]/I"#, None, Some(&[r#"Starting code units: A B C D E F G H I J K L M N O P Q R S T U V W X Y Z"#, r#"  _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#])),
    (r#"/[^\x{80000000}\W]/I"#, None, Some(&[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#])),
    (r#"/[\x{80000000}\W]/I"#, None, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ [ \ ] ^ ` { | } ~ \x7f \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89"#, r#"  \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98"#, r#"  \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7"#, r#"  \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6"#, r#"  \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5"#, r#"  \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4"#, r#"  \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3"#, r#"  \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2"#, r#"  \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#])),
    (r#"/[^\x{80000000}]/I"#, None, Some(&[r#"Subject length lower bound = 1"#])),
    (r#"/[\x{80000000}]/I"#, None, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#])),
    (r#"/[\x{80000000}a]/I"#, None, Some(&[r#"Starting code units: a \xff"#, r#"Subject length lower bound = 1"#])),
    (r#"/[\x{80000000}\x{80000001}]/I"#, None, Some(&[r#"Starting code units: \xff"#, r#"Subject length lower bound = 1"#])),
    (r#"/[^\d\x{ffff}\W\pL]/I"#, Some(&[r#"First code unit = '_'"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^\d\W\pL]/I"#, Some(&[r#"First code unit = '_'"#, r#"Subject length lower bound = 1"#]), SAME),
    // A negated class holding \W and \Ps matches nothing; a member from
    // 0x80000000 no longer hides that, so its branch adds no start facts
    // and an alternative supplies the first code unit (#675, #666's
    // LASTCODETYPE finding).
    (r#"/[^\W\Ps\x{80000000}]\x{0}|\x{0}/I"#, None, Some(&[r#"First code unit = \x00"#, r#"Subject length lower bound = 1"#])),
    (r#"/[^\W\Ps\x{fffe0001}]a|ba/I"#, None, Some(&[r#"First code unit = 'b'"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 2"#])),
    (r#"/[^\W\Ps\x{80000000}]/I"#, None, Some(&[r#"Starting code units:"#, r#"Subject length lower bound = 1"#])),
    (r#"/[^\W\Ps\x{80000000}]\x{0}/I"#, None, Some(&[r#"Starting code units:"#, r#"Last code unit = \x00"#, r#"Subject length lower bound = 2"#])),
    (r#"/[^\W\Ps]\x{0}|\x{0}/I"#, Some(&[r#"First code unit = \x00"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^\W\Ps\x{100}]\x{0}|\x{0}/I"#, Some(&[r#"First code unit = \x00"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/\x{110000}a/I"#, None, Some(&[r#"First code unit = \x{110000}"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 2"#])),    // A class whose other items hold every character from 256 up leaves
    // its property tests out above 255: an OP_CLASS or OP_NCLASS, or
    // OP_ALLANY when full (#357).
    (r#"/[^\p{Lu}\x{101}\W]/I,utf"#, Some(&[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 _ a b c d e f g h i j k l m n o"#, r#"  p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{80}-\x{ffff}\w]/I,ucp"#, Some(&[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"  \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e"#, r#"  \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d"#, r#"  \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac"#, r#"  \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb"#, r#"  \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca"#, r#"  \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9"#, r#"  \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8"#, r#"  \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7"#, r#"  \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), Some(&[r#"Subject length lower bound = 1"#])),
    (r#"/[^\w\x{80}-\x{10ffff}]/I,utf,ucp"#, Some(&[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ [ \ ] ^ ` { | } ~ \x7f"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\p{Nd}\x00-\x{10ffff}]x/I,utf"#, Some(&[r#"Last code unit = 'x'"#, r#"Subject length lower bound = 2"#]), SAME),
    (r#"/[^\P{Nd}\S]/I,utf"#, Some(&[r#"Starting code units:"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^\p{Nd}\D]/I"#, Some(&[r#"Starting code units:"#, r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\p{Nd}\x00-\x{ffff}]x/I"#, Some(&[r#"Last code unit = 'x'"#, r#"Subject length lower bound = 2"#]), SAME),
    // Under UCP, [:graph:] is a property test, which upstream keeps unless
    // the other items hold every character from 256 up (#378).
    (r#"/[\x{17f}\x{100}-\x{fffe}[:graph:]]/I,utf,ucp"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[\x{17f}\x{100}-\x{fffe}[:graph:]]/I,ucp"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
    (r#"/[^[:graph:]\x{200}-\x{ffff}]/I,ucp"#, Some(&[r#"Subject length lower bound = 1"#]), SAME),
];

/// The study lines for a `/pattern/modifiers` line at `U`'s width.
fn study_of<U: CodeUnit>(line: &str) -> Vec<String> {
    let body = line.strip_prefix('/').unwrap_or_else(|| panic!("{line}"));
    let end = body.rfind('/').unwrap_or_else(|| panic!("{line}"));
    let (pattern, mods) = (&body[..end], &body[end + 1..]);
    let mods = parse_modifiers(mods.as_bytes()).unwrap_or_else(|e| panic!("{line}: {e}"));
    let co = compile_options_with(&mods, 0, false).unwrap_or_else(|| panic!("{line}"));
    let utf = co.options & UTF != 0;
    let units = pattern_units::<U>(pattern.as_bytes(), utf, utf).unwrap_or_else(|| panic!());
    match compile_wide(&units, &co) {
        Ok(c) => render(&c.info, &co),
        Err(e) => panic!("{line} at {:?}: {e:?}", U::WIDTH),
    }
}

#[test]
fn more_study_facts_16_and_32() {
    let mut failures = Vec::new();
    for &(line, want16, want32) in WIDE_STUDY {
        let want32 = if want32 == SAME { want16 } else { want32 };
        for (width, want, got) in [
            (16, want16, want16.map(|_| study_of::<u16>(line))),
            (32, want32, want32.map(|_| study_of::<u32>(line))),
        ] {
            if let (Some(want), Some(got)) = (want, got)
                && got != want
            {
                failures.push(format!("{width}: {line}\n  want {want:?}\n  got  {got:?}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    // The 8-bit library shares the rule for a negated class of every
    // character above 255.
    let co = CompileOptions::with_options(UTF);
    let c = compile_wide::<u8>(br"[^\x{100}-\x{10ffff}]", &co).unwrap_or_else(|e| panic!("{e:?}"));
    let map = c.info.first_bitmap.unwrap_or_else(|| panic!("no bitmap"));
    let mut want = [0u8; 32];
    want[..16].fill(0xff);
    want[24] = 0x0c; // \xc2 \xc3
    assert_eq!(map, want);
}
