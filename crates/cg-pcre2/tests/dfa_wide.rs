//! DFA matching over 16- and 32-bit subjects (#195, design 4.5 and 4.9).
//!
//! - Upstream's testinput13 (characters above 255 in non-UTF mode) and
//!   testinput6 and 7 (the DFA tests every width runs, with the shared
//!   testoutput6 and 7) are run through the safe DFA API at each width by
//!   a small pcre2test model: the subject lines it can model (match
//!   options, `ovector`, `dfa_shortest`, `dfa_restart` with pcre2test's
//!   one workspace, `aftertext`) are compared line for line with
//!   upstream's output; the rest are skipped and counted. The 8-bit run
//!   checks the model itself.
//! - Characters above 0xffff in the 32-bit library, surrogate pairs in
//!   UTF-16, `\C`, newlines of one wide unit, callout strings in the
//!   pattern's units, and partial matching that ends before or inside a
//!   pair.
//! - Negative: forged restart workspaces, lone surrogates under
//!   `PCRE2_NO_UTF_CHECK` (the DFA decodes them with the VM's decoder,
//!   steps over them as upstream's DFA does, and never panics), and the workspace-full error at the same workspace size as
//!   8-bit.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used, clippy::unwrap_used)]

use cg_pcre2::dfa::{
    DFA_RESTART, DFA_SHORTEST, DfaCalloutBlock, DfaPattern, MIN_WORKSPACE, dfa_match,
};
use cg_pcre2::options::*;
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::{
    CompileOptions, MatchLimits, MatchOptions, MatchState, MatchStatus, Regex, Width, codes,
    error_message,
};
use cg_pcre2_syntax::utf::Decoded;
use cg_pcre2_testdata::{Block, CompileExpect, Modifier, Piece, SubjectLine, load};

// ---- A pcre2test model for DFA subject lines ----

const COMPILE_BITS: &[(&str, u32)] = &[
    ("allow_empty_class", ALLOW_EMPTY_CLASS),
    ("alt_bsux", ALT_BSUX),
    ("alt_circumflex", ALT_CIRCUMFLEX),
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
    ("python_octal", EXTRA_PYTHON_OCTAL),
    ("turkish_casing", EXTRA_TURKISH_CASING),
];

const MATCH_BITS: &[(&str, u32)] = &[
    ("anchored", ANCHORED),
    ("endanchored", ENDANCHORED),
    ("no_utf_check", NO_UTF_CHECK),
    ("notbol", NOTBOL),
    ("notempty", NOTEMPTY),
    ("notempty_atstart", NOTEMPTY_ATSTART),
    ("noteol", NOTEOL),
    ("partial_hard", PARTIAL_HARD),
    ("partial_soft", PARTIAL_SOFT),
    ("ph", PARTIAL_HARD),
    ("ps", PARTIAL_SOFT),
    ("dfa_shortest", DFA_SHORTEST),
    ("dfa_restart", DFA_RESTART),
];

/// Pattern modifiers that change only what pcre2test prints about the
/// compiled code (or that the parser has applied).
const PATTERN_OUTPUT_ONLY: &[&str] = &[
    "bincode",
    "callout_info",
    "debug",
    "expand",
    "framesize",
    "fullbincode",
    "hex",
    "info",
    "subject_literal",
    "use_length",
];

fn bit(table: &[(&str, u32)], name: &str) -> Option<u32> {
    table.iter().find(|(n, _)| *n == name).map(|&(_, b)| b)
}

/// The output controls the model knows.
#[derive(Clone, Copy, Default)]
struct Controls {
    aftertext: bool,
    allaftertext: bool,
}

impl Controls {
    fn set(&mut self, name: &str, on: bool) -> bool {
        match name {
            "aftertext" => self.aftertext = on,
            "allaftertext" => self.allaftertext = on,
            _ => return false,
        }
        true
    }
}

/// The compile options and controls of a block, or `None` when it uses a
/// modifier the model does not know.
fn setup_pattern(block: &Block, mods: &[Modifier]) -> Option<(CompileOptions, Controls)> {
    let mut co = CompileOptions {
        parens_nest_limit: 220,
        ..CompileOptions::default()
    };
    let mut controls = Controls::default();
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
            let value = m.value.as_deref()?;
            let nl = names.iter().position(|n| n.eq_ignore_ascii_case(value))?;
            newline_set = nl != 0;
            co.newline = if nl == 0 { 2 } else { u32::try_from(nl).ok()? };
        } else if m.name == "bsr" {
            let value = m.value.as_deref()?;
            co.bsr = if value.eq_ignore_ascii_case("anycrlf") {
                2
            } else {
                1
            };
        } else if m.name == "max_varlookbehind" {
            co.max_varlookbehind = u32::try_from(m.number()?).ok()?;
        } else if !controls.set(m.name, !m.off) && !PATTERN_OUTPUT_ONLY.contains(&m.name) {
            return None;
        }
    }
    if !newline_set && block.newline_default != 0 {
        co.newline = block.newline_default;
    }
    if block.forbid_utf && co.options & LITERAL == 0 {
        co.options |= NEVER_UTF | NEVER_UCP;
    }
    Some((co, controls))
}

/// What a subject line asks for.
struct Data {
    options: MatchOptions,
    offset: usize,
    pairs: usize,
    controls: Controls,
}

fn setup_data<'a>(controls: Controls, mods: impl Iterator<Item = &'a Modifier>) -> Option<Data> {
    let mut d = Data {
        options: MatchOptions::default(),
        offset: 0,
        pairs: 15,
        controls,
    };
    let mut limits = MatchLimits::default();
    for m in mods {
        if let Some(b) = bit(MATCH_BITS, m.name) {
            if m.off {
                d.options.options &= !b;
            } else {
                d.options.options |= b;
            }
            continue;
        }
        match m.name {
            "dfa" => {}
            "offset" | "startoffset" => d.offset = usize::try_from(m.number()?).ok()?,
            "ovector" => {
                d.pairs = usize::try_from(m.number()?).ok().filter(|&n| n > 0)?;
            }
            "offset_limit" => limits.offset_limit = usize::try_from(m.number()?).ok()?,
            "match_limit" => limits.match_limit = u32::try_from(m.number()?).ok()?,
            "depth_limit" | "recursion_limit" => {
                limits.depth_limit = u32::try_from(m.number()?).ok()?;
            }
            "heap_limit" => limits.heap_limit = u32::try_from(m.number()?).ok()?,
            name if d.controls.set(name, !m.off) => {}
            _ => return None,
        }
    }
    d.options.limits = limits;
    Some(d)
}

/// `c` as code units of `U`: UTF-encoded, or one unit. `None` where
/// pcre2test would warn or refuse (a value the width cannot hold).
fn push_char<U: CodeUnit>(out: &mut Vec<U>, c: u32, as_utf: bool) -> Option<()> {
    if as_utf && U::WIDTH != Width::W32 {
        match char::from_u32(c) {
            Some(ch) => U::encode_utf(ch, out),
            // A surrogate escape is one unit in UTF-16, as pcre2test stores it.
            None if U::WIDTH == Width::W16 && c <= 0xffff => out.push(U::from_value(c)?),
            None => return None,
        }
    } else {
        out.push(U::from_value(c)?);
    }
    Some(())
}

/// The subject's code units at `U`'s width, as pcre2test builds them
/// (`process_data`): in UTF mode the line's UTF-8 and every escape are
/// characters; otherwise each byte and escape is one unit.
fn encode<U: CodeUnit>(line: &SubjectLine, utf: bool) -> Option<Vec<U>> {
    if U::WIDTH == Width::W8 {
        let bytes = line.encode(utf).ok()?;
        return Some(
            bytes
                .iter()
                .map(|&b| U::from_value(u32::from(b)).unwrap())
                .collect(),
        );
    }
    if utf && !line.utf8_ok {
        return None;
    }
    let mut out = Vec::new();
    encode_pieces(&line.pieces, utf, &mut out)?;
    Some(out)
}

fn encode_pieces<U: CodeUnit>(pieces: &[Piece], utf: bool, out: &mut Vec<U>) -> Option<()> {
    let mut bytes: Vec<u8> = Vec::new();
    let flush = |bytes: &mut Vec<u8>, out: &mut Vec<U>| -> Option<()> {
        if utf {
            for ch in std::str::from_utf8(bytes).ok()?.chars() {
                push_char(out, u32::from(ch), true)?;
            }
        } else {
            for &b in bytes.iter() {
                out.push(U::from_value(u32::from(b))?);
            }
        }
        bytes.clear();
        Some(())
    };
    for piece in pieces {
        match piece {
            Piece::Byte(b) => bytes.push(*b),
            &Piece::Char(c, enc) => {
                flush(&mut bytes, out)?;
                let as_utf = utf || enc == cg_pcre2_testdata::Encoding::Utf;
                push_char(out, c, as_utf)?;
            }
            Piece::Repeat(body, count) => {
                flush(&mut bytes, out)?;
                let mut once = Vec::new();
                encode_pieces(body, utf, &mut once)?;
                for _ in 0..*count {
                    out.extend_from_slice(&once);
                }
            }
        }
    }
    flush(&mut bytes, out)
}

/// The pattern's code units: pcre2test converts the UTF-8 pattern line
/// to UTF-16 or UTF-32 with the `utf` modifier, else byte by byte.
fn pattern_units<U: CodeUnit>(pattern: &[u8], utf: bool) -> Option<Vec<U>> {
    let mut out = Vec::new();
    if U::WIDTH != Width::W8 && utf {
        for ch in std::str::from_utf8(pattern).ok()?.chars() {
            U::encode_utf(ch, &mut out);
        }
    } else {
        for &b in pattern {
            out.push(U::from_value(u32::from(b))?);
        }
    }
    Some(out)
}

/// The characters of `s` as pcre2test's `pchars` reads them.
fn chars_of<U: CodeUnit>(s: &[U], utf: bool) -> Vec<u32> {
    if !utf {
        return s.iter().map(|u| u.value()).collect();
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < s.len() {
        // pcre2test's `utf8_to_ord` also reads an encoded surrogate.
        let (c, n) = match U::decode(s, i) {
            Some((Decoded::Char(c), n)) => (u32::from(c), n),
            _ => U::unchecked_char_at(s, i).unwrap_or((s[i].value(), 1)),
        };
        out.push(c);
        i += n;
    }
    out
}

/// pcre2test's `pchars`.
fn pchars<U: CodeUnit>(out: &mut String, s: &[U], utf: bool) {
    for c in chars_of(s, utf) {
        if (32..127).contains(&c) {
            out.push(char::from_u32(c).unwrap());
        } else if c < 0x100 && !utf {
            out.push_str(&format!("\\x{c:02x}"));
        } else {
            out.push_str(&format!("\\x{{{c:02x}}}"));
        }
    }
}

fn message(code: i32, width: Width) -> String {
    error_message(code, width).map_or_else(|| format!("<unknown error {code}>"), |p| p.concat())
}

/// What pcre2test prints for one DFA match of `subject`.
fn render<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[U],
    data: &Data,
    workspace: &mut [i32],
    utf: bool,
) -> Vec<String> {
    let mut ov = vec![0xdead_beef_usize; 2 * data.pairs];
    let r = dfa_match(
        re,
        subject,
        data.offset,
        &data.options,
        workspace,
        &mut ov,
        None,
    );
    let mut lines = Vec::new();
    let text = |from: usize, to: usize| {
        let mut s = String::new();
        pchars(&mut s, subject.get(from..to).unwrap_or_default(), utf);
        s
    };
    match r {
        Ok(o) if o.status == MatchStatus::Matched => {
            let mut n = o.count as usize;
            if n == 0 {
                lines.push("Matched, but offsets vector is too small to show all matches".into());
                n = data.pairs;
            }
            for i in 0..n {
                let (s, e) = (ov[2 * i], ov[2 * i + 1]);
                lines.push(format!("{i:2}: {}", text(s, e)));
                if data.controls.allaftertext || (i == 0 && data.controls.aftertext) {
                    lines.push(format!("{i:2}+ {}", text(e, subject.len())));
                }
            }
        }
        Ok(o) if o.status == MatchStatus::Partial => {
            lines.push(format!("Partial match: {}", text(ov[0], ov[1])));
        }
        Ok(_) => lines.push("No match".into()),
        Err(e) => {
            let mut l = format!("Failed: error {}: {}", e.code, message(e.code, U::WIDTH));
            if (codes::ERROR_UTF32_ERR2..=codes::ERROR_UTF8_ERR1).contains(&e.code) {
                l.push_str(&format!(" at offset {}", e.offset));
            }
            lines.push(l);
        }
    }
    lines
}

/// The expected lines the model can reproduce: matches, partial matches,
/// no match, the ovector note and errors.
fn modeled(expected: &[Vec<u8>]) -> bool {
    expected.iter().all(|l| {
        let l = String::from_utf8_lossy(l);
        let numbered = l.len() >= 4
            && l.as_bytes()[..2]
                .iter()
                .all(|b| *b == b' ' || b.is_ascii_digit())
            && matches!(&l[2..4], ": " | "+ ");
        numbered
            || l == "No match"
            || l.starts_with("Partial match: ")
            || l == "Matched, but offsets vector is too small to show all matches"
            || l.starts_with("Failed: error ")
    })
}

#[derive(Debug, Default)]
struct Tally {
    passed: usize,
    skipped: usize,
    failures: Vec<String>,
}

/// Runs testinput`n`'s DFA subject lines at `U`'s width.
fn run_file<U: CodeUnit>(n: u32) -> Tally {
    let file = load(n).unwrap_or_else(|e| panic!("testinput{n}: {e}"));
    assert!(file.errors.is_empty(), "{:?}", file.errors);
    let mut tally = Tally::default();
    // pcre2test's one DFA workspace, -1 in word 0 before the first match.
    let mut workspace = vec![0i32; 1000];
    workspace[0] = -1;
    for block in &file.blocks {
        let subjects = &block.subjects;
        let setup = match (&block.modifiers, &block.pattern) {
            (Ok(mods), Ok(p)) if block.compile == CompileExpect::Compiled => {
                setup_pattern(block, mods).map(|s| (s, p))
            }
            _ => None,
        };
        let Some(((co, controls), pattern)) = setup else {
            tally.skipped += subjects.len();
            continue;
        };
        let utf = co.options & UTF != 0;
        let Some(units) = pattern_units::<U>(pattern, utf) else {
            tally.skipped += subjects.len();
            continue;
        };
        let re = match Regex::<U>::new(&units, &co) {
            Ok(re) => re,
            Err(e) => {
                tally.failures.push(format!(
                    "testinput{n}:{} at {:?}: compile error {e:?}",
                    block.line,
                    U::WIDTH
                ));
                continue;
            }
        };
        let utf = re.info().all_options & UTF != 0;
        // A restart continues from the workspace pcre2test's previous match
        // left, so it is checked only after a partial match the model ran.
        let mut restartable = false;
        for s in subjects {
            let prepared = s.parsed.as_ref().ok().and_then(|line| {
                if !modeled(&s.expected) {
                    return None;
                }
                let data = setup_data(controls, s.defaults.iter().chain(&line.modifiers))?;
                if data.options.options & DFA_RESTART != 0 && !restartable {
                    return None;
                }
                Some((encode::<U>(line, utf)?, data))
            });
            let Some((subject, data)) = prepared else {
                tally.skipped += 1;
                restartable = false;
                continue;
            };
            let got = render(&re, &subject, &data, &mut workspace, utf);
            restartable = got
                .first()
                .is_some_and(|l| l.starts_with("Partial match: "));
            let expected: Vec<String> = s
                .expected
                .iter()
                .map(|l| String::from_utf8_lossy(l).into_owned())
                .collect();
            if got == expected {
                tally.passed += 1;
            } else {
                tally.failures.push(format!(
                    "testinput{n}:{} at {:?}: expected {expected:?}, got {got:?}",
                    s.line,
                    U::WIDTH
                ));
            }
        }
    }
    tally
}

fn check_file<U: CodeUnit>(n: u32, at_least: usize) {
    let t = run_file::<U>(n);
    println!(
        "testinput{n} at {:?}: {} passed, {} skipped",
        U::WIDTH,
        t.passed,
        t.skipped
    );
    assert!(
        t.failures.is_empty(),
        "{} failures:\n{}",
        t.failures.len(),
        t.failures.join("\n")
    );
    assert!(
        t.passed >= at_least,
        "testinput{n} at {:?}: only {} subject lines checked",
        U::WIDTH,
        t.passed
    );
}

#[test]
fn testinput13_at_16_and_32_bits() {
    // Every subject line of the file is modeled.
    for t in [run_file::<u16>(13), run_file::<u32>(13)] {
        assert!(t.failures.is_empty(), "{:?}", t.failures);
        assert_eq!((t.passed, t.skipped), (5, 0));
    }
}

#[test]
fn testinput6_at_every_width() {
    check_file::<u8>(6, 1900);
    check_file::<u16>(6, 1900);
    check_file::<u32>(6, 1900);
}

#[test]
fn testinput7_at_every_width() {
    check_file::<u8>(7, 1250);
    check_file::<u16>(7, 1250);
    check_file::<u32>(7, 1250);
}

// ---- Direct cases ----

/// What a DFA match gave: the matches as character strings (longest
/// first), a partial match, no match, or an error code.
#[derive(Debug, PartialEq, Eq)]
enum R {
    M(Vec<Vec<u32>>),
    P(Vec<u32>),
    N,
    E(i32),
}

fn compile<U: CodeUnit>(pattern: &str, options: u32) -> Regex<U> {
    let units = pattern_units::<U>(pattern.as_bytes(), options & UTF != 0).unwrap();
    Regex::new(&units, &CompileOptions::with_options(options))
        .unwrap_or_else(|e| panic!("{pattern:?} at {:?}: {e:?}", U::WIDTH))
}

/// Values as units: characters UTF-encoded in UTF mode (a surrogate or a
/// value above U+10FFFF stays one unit), else one unit each.
fn units<U: CodeUnit>(values: &[u32], utf: bool) -> Vec<U> {
    let mut out = Vec::new();
    for &v in values {
        match char::from_u32(v) {
            Some(c) if utf => U::encode_utf(c, &mut out),
            _ => out.push(U::from_value(v).unwrap_or_else(|| panic!("{v:#x} does not fit"))),
        }
    }
    out
}

fn dfa<U: CodeUnit>(re: &Regex<U>, subject: &[U], options: u32, ws: &mut [i32]) -> R {
    let utf = re.info().all_options & UTF != 0;
    let mut ov = vec![usize::MAX; 30];
    match dfa_match(
        re,
        subject,
        0,
        &MatchOptions::with_options(options),
        ws,
        &mut ov,
        None,
    ) {
        Ok(o) => match o.status {
            MatchStatus::NoMatch => R::N,
            MatchStatus::Partial => R::P(chars_of(&subject[ov[0]..ov[1]], utf)),
            MatchStatus::Matched => {
                let n = if o.count == 0 { 15 } else { o.count as usize };
                R::M(
                    (0..n)
                        .map(|i| chars_of(&subject[ov[2 * i]..ov[2 * i + 1]], utf))
                        .collect(),
                )
            }
        },
        Err(e) => R::E(e.code),
    }
}

fn run<U: CodeUnit>(pattern: &str, options: u32, subject: &[u32], match_options: u32) -> R {
    let re = compile::<U>(pattern, options);
    let s = units::<U>(subject, options & UTF != 0);
    dfa(&re, &s, match_options, &mut vec![0; 1000])
}

fn m(v: &[&[u32]]) -> R {
    R::M(v.iter().map(|s| s.to_vec()).collect())
}

#[test]
fn characters_above_ffff_in_32_bit_non_utf() {
    let big = 0x1234_5678;
    assert_eq!(
        run::<u32>(r"^\x{12345678}+", 0, &[big, big, 0x78], 0),
        m(&[&[big, big]])
    );
    assert_eq!(
        run::<u32>(r"^\x{12345678}+", NO_AUTO_POSSESS, &[big, big, 0x78], 0),
        m(&[&[big, big], &[big]])
    );
    // Caseless: a character above 255 is its own other case outside UTF
    // and UCP mode.
    assert_eq!(
        run::<u32>(r"\x{10000}{2}", CASELESS, &[0x41, 0x10000, 0x10000], 0),
        m(&[&[0x10000, 0x10000]])
    );
    // `.`, `\C`, classes and negated classes take any value.
    for p in [".", r"\C", r"[^a]", r"\D", r"[\x{100}-\x{ffffffff}]"] {
        assert_eq!(
            run::<u32>(p, 0, &[0xffff_ffff], 0),
            m(&[&[0xffff_ffff]]),
            "{p}"
        );
    }
    // \w and \d do not; \p{Any} does, and Unicode properties see a value
    // above U+10FFFF as unassigned.
    for (p, want) in [
        (r"\w", false),
        (r"\d", false),
        (r"\p{Any}", true),
        (r"\p{Cn}", true),
    ] {
        let r = run::<u32>(p, 0, &[0x8000_0000], 0);
        assert_eq!(r != R::N, want, "{p}: {r:?}");
    }
}

#[test]
fn non_utf_wide_units() {
    // A 16-bit unit above 255, repeated and counted.
    let x = 0xffff;
    for p in [r"^\x{ffff}{2,3}", r"^\x{ffff}{2,3}+"] {
        assert_eq!(run::<u16>(p, 0, &[x, x, x, x], 0), m(&[&[x, x, x]]), "{p}");
    }
    // `\C` is one unit: a surrogate is one character outside UTF mode.
    assert_eq!(
        run::<u16>(r"a\C\Cb", 0, &[0x61, 0xd800, 0xdc00, 0x62], 0),
        m(&[&[0x61, 0xd800, 0xdc00, 0x62]])
    );
    // NEL, LS and PS are one-unit newlines under NEWLINE_ANY, UTF or not.
    for utf in [0, UTF] {
        let p = "(*ANY)(?m)^b";
        assert_eq!(run::<u16>(p, utf, &[0x61, 0x2028, 0x62], 0), m(&[&[0x62]]));
        assert_eq!(run::<u32>(p, utf, &[0x61, 0x2029, 0x62], 0), m(&[&[0x62]]));
        assert_eq!(run::<u16>("(*ANY)a.", utf, &[0x61, 0x85], 0), R::N);
        assert_eq!(
            run::<u32>("(*ANY)a$", utf, &[0x61, 0x2028], 0),
            m(&[&[0x61]])
        );
    }
    // A 16-bit pattern cannot hold a value above 0xffff.
    let units = pattern_units::<u16>(br"\x{10000}", false).unwrap();
    assert!(Regex::<u16>::new(&units, &CompileOptions::default()).is_err());
}

#[test]
fn utf16_surrogate_pairs() {
    let g = 0x1_0400; // DESERET CAPITAL LETTER LONG I, lower case U+10428.
    // A pair is one character for `.`, counts and classes.
    assert_eq!(
        run::<u16>("a.b", UTF, &[0x61, g, 0x62], 0),
        m(&[&[0x61, g, 0x62]])
    );
    assert_eq!(run::<u16>(r"^.{2}", UTF, &[g, g, g], 0), m(&[&[g, g]]));
    assert_eq!(
        run::<u16>(
            r"[\x{10000}-\x{10fff}]+",
            UTF | NO_AUTO_POSSESS,
            &[0x61, g, g],
            0
        ),
        m(&[&[g, g], &[g]])
    );
    // Caseless above 0xffff in UTF mode.
    assert_eq!(
        run::<u16>(r"\x{10428}+", UTF | CASELESS, &[g, 0x1_0428], 0),
        m(&[&[g, 0x1_0428]])
    );
    // `\b` and `\X` read the pair before and after.
    assert_eq!(run::<u16>(r"\b\x{10400}", UTF | UCP, &[0x61, g], 0), R::N);
    assert_eq!(
        run::<u16>(r"\b\x{10400}", UTF | UCP, &[0x20, g], 0),
        m(&[&[g]])
    );
    assert_eq!(
        run::<u16>(r"\X", UTF, &[0x1_f1e6, 0x1_f1e8, 0x61], 0),
        m(&[&[0x1_f1e6, 0x1_f1e8]])
    );
    // A lookbehind steps back over a pair as one character.
    assert_eq!(
        run::<u16>(r"(?<=\x{10400})b", UTF, &[g, 0x62], 0),
        m(&[&[0x62]])
    );
    // The same at 32 bits, where each character is one unit.
    assert_eq!(
        run::<u32>(r"(?<=\x{10400}.)b", UTF, &[g, g, 0x62], 0),
        m(&[&[0x62]])
    );
}

#[test]
fn backslash_c_in_utf_mode() {
    // `\C` does not compile in UTF-8 or UTF-16 mode (ABI-031). In the
    // 32-bit library a unit is a whole character, so it compiles there as
    // upstream's `OP_ALLANY`, one character.
    fn refused<U: CodeUnit>(pattern: &str) -> Option<i32> {
        let units = pattern_units::<U>(pattern.as_bytes(), true).unwrap();
        Regex::<U>::new(&units, &CompileOptions::with_options(UTF))
            .err()
            .map(|e| e.code)
    }
    let want = Some(codes::ERROR_BACKSLASH_C_LIBRARY_DISABLED);
    for p in [r"a\Cb", r"a\C?"] {
        assert_eq!(refused::<u8>(p), want, "{p}");
        assert_eq!(refused::<u16>(p), want, "{p}");
        assert_eq!(refused::<u32>(p), None, "{p}");
    }
    assert_eq!(
        run::<u32>(r"a\Cb", UTF, &[0x61, 0x1_0000, 0x62], 0),
        m(&[&[0x61, 0x1_0000, 0x62]])
    );
    // And `\C?` at the end is possessive, as `.?` with DOTALL (#334).
    assert_eq!(
        run::<u32>(r"a\C?", UTF, &[0x61, 0x62], 0),
        m(&[&[0x61, 0x62]])
    );
    // Outside UTF mode it is one code unit, possessive at the end too.
    assert_eq!(
        run::<u32>(r"a\Cb", 0, &[0x61, 0x1_0000, 0x62], 0),
        m(&[&[0x61, 0x1_0000, 0x62]])
    );
    assert_eq!(
        run::<u32>(r"a\C?", 0, &[0x61, 0x62], 0),
        m(&[&[0x61, 0x62]])
    );
}

#[test]
fn partial_matching_around_a_pair() {
    let g = 0x1_0400;
    // The subject ends before the pair.
    for opt in [PARTIAL_SOFT, PARTIAL_HARD] {
        assert_eq!(
            run::<u16>(r"ab\x{10400}", UTF, &[0x61, 0x62], opt),
            R::P(vec![0x61, 0x62])
        );
        assert_eq!(
            run::<u32>(r"ab\x{10400}", UTF, &[0x61, 0x62], opt),
            R::P(vec![0x61, 0x62])
        );
    }
    // The subject ends inside the pair: invalid UTF-16 (a missing low
    // surrogate at the end), refused by the check.
    let re = compile::<u16>(r"ab\x{10400}", UTF);
    let split = [0x61u16, 0x62, 0xd801];
    let mut ws = vec![0; 1000];
    assert_eq!(
        dfa(&re, &split, PARTIAL_HARD, &mut ws),
        R::E(codes::ERROR_UTF16_ERR1)
    );
    // Unchecked, the high surrogate is read alone (design 4.6), as the VM
    // reads it: no character test matches it, and the result is the VM's.
    let got = dfa(&re, &split, PARTIAL_HARD | NO_UTF_CHECK, &mut ws);
    assert_eq!(got, R::N);
    assert_eq!(
        vm_status(&re, &split, PARTIAL_HARD | NO_UTF_CHECK),
        MatchStatus::NoMatch
    );
    // A restart from the partial match before the pair continues it.
    let re = compile::<u16>(r"ab\x{10400}c", UTF);
    let mut ws = vec![0; 1000];
    let first = units::<u16>(&[0x61, 0x62], true);
    assert_eq!(
        dfa(&re, &first, PARTIAL_HARD, &mut ws),
        R::P(vec![0x61, 0x62])
    );
    let rest = units::<u16>(&[g, 0x63], true);
    assert_eq!(dfa(&re, &rest, DFA_RESTART, &mut ws), m(&[&[g, 0x63]]));
}

#[test]
fn utf_check_at_every_width() {
    // A start offset inside a pair, and invalid UTF, at 16 bits; a value
    // above U+10FFFF at 32 bits.
    let re = compile::<u16>("a", UTF);
    let mut ws = vec![0; 1000];
    let mut ov = vec![0; 2];
    let s = units::<u16>(&[0x1_0400, 0x61], true);
    let e = dfa_match(&re, &s, 1, &MatchOptions::default(), &mut ws, &mut ov, None).unwrap_err();
    assert_eq!(e.code, codes::ERROR_BADUTFOFFSET);
    let s = [0x61u16, 0xdc00, 0x61];
    let e = dfa_match(&re, &s, 0, &MatchOptions::default(), &mut ws, &mut ov, None).unwrap_err();
    assert_eq!((e.code, e.offset), (codes::ERROR_UTF16_ERR3, 1));
    let re = compile::<u32>("a", UTF);
    let s = [0x61u32, 0x11_0000];
    let e = dfa_match(&re, &s, 0, &MatchOptions::default(), &mut ws, &mut ov, None).unwrap_err();
    assert_eq!((e.code, e.offset), (codes::ERROR_UTF32_ERR2, 1));
    // The 32-bit library has no "offset inside a character" error.
    let s = [0x61u32, 0x61];
    let r = dfa_match(&re, &s, 1, &MatchOptions::default(), &mut ws, &mut ov, None).unwrap();
    assert_eq!((r.status, ov[0], ov[1]), (MatchStatus::Matched, 1, 2));
}

#[test]
fn callout_strings_are_in_pattern_units() {
    fn strings<U: CodeUnit>() -> Vec<(u32, Vec<u32>, usize, usize)> {
        let re = compile::<U>(r#"a(?C"\x{10400}é")b(?C7)"#, UTF);
        let s = units::<U>(&[0x61, 0x62], true);
        let mut seen = Vec::new();
        let mut cb = |b: &DfaCalloutBlock<'_, U>| {
            let text = b.string.map(|s| chars_of(s, true)).unwrap_or_default();
            seen.push((b.number, text, b.current_position, b.pattern_position));
            0
        };
        let mut ws = vec![0; 1000];
        let mut ov = vec![0; 2];
        let r = dfa_match(
            &re,
            &s,
            0,
            &MatchOptions::default(),
            &mut ws,
            &mut ov,
            Some(&mut cb),
        )
        .unwrap();
        assert_eq!(r.status, MatchStatus::Matched);
        seen
    }
    // The string holds the pattern's text (here `\x{10400}é`, escapes
    // not interpreted), and the positions are in each width's units.
    let text: Vec<u32> = r"\x{10400}é".chars().map(u32::from).collect();
    assert_eq!(
        strings::<u8>(),
        vec![(0, text.clone(), 1, 18), (7, vec![], 2, 24)]
    );
    assert_eq!(
        strings::<u16>(),
        vec![(0, text.clone(), 1, 17), (7, vec![], 2, 23)]
    );
    assert_eq!(strings::<u32>(), vec![(0, text, 1, 17), (7, vec![], 2, 23)]);
}

/// The VM's status for the same match, for the cases the DFA must agree
/// on.
fn vm_status<U: CodeUnit>(re: &Regex<U>, subject: &[U], options: u32) -> MatchStatus {
    let mut st = MatchState::new();
    let mut ov = vec![usize::MAX; 2 * (re.capture_count() as usize + 1)];
    re.match_at(
        subject,
        0,
        &MatchOptions::with_options(options),
        &mut st,
        &mut ov,
    )
    .map_or(MatchStatus::NoMatch, |o| o.status)
}

// Negative: a lone surrogate under NO_UTF_CHECK is read as the VM reads it
// (its own code point, one unit), never as part of another character, and
// nothing panics on any unit sequence.
#[test]
fn lone_surrogates_unchecked() {
    let opts = NO_UTF_CHECK;
    // No literal, class or property that excludes it matches it.
    for p in [
        "a",
        r"\x{10400}",
        r"\p{L}",
        r"[a-z\x{10000}-\x{10ffff}]",
        r"\w",
        r"\d",
    ] {
        for s in [&[0xd801u32][..], &[0xdc00], &[0xdc00, 0xd801]] {
            assert_eq!(run::<u16>(p, UTF, s, opts), R::N, "{p} {s:x?}");
        }
    }
    // A high surrogate followed by a non-low unit is not paired with it.
    assert_eq!(
        run::<u16>("^.a", UTF, &[0xd801, 0x61], opts),
        m(&[&[0xd801, 0x61]])
    );
    assert_eq!(
        run::<u16>("^..", UTF, &[0xdc00, 0xd801], opts),
        m(&[&[0xdc00, 0xd801]])
    );
    // The 32-bit library reads a surrogate and a value above U+10FFFF as
    // their values.
    assert_eq!(
        run::<u32>("^.b", UTF, &[0xd800, 0x62], opts),
        m(&[&[0xd800, 0x62]])
    );
    assert_eq!(run::<u32>(r"\p{L}", UTF, &[0x11_0000], opts), R::N);

    // A lone low surrogate after another character is a character of its
    // own: upstream's DFA reads each character with `GETCHARLENTEST`,
    // which pairs only a high surrogate. (`pcre2_match`'s `.` steps with
    // `ACROSSCHAR`, which skips one low surrogate, so the VM differs here
    // as upstream's two matchers do; design 4.5.)
    assert_eq!(
        run::<u16>("^..", UTF, &[0x62, 0xdfff], opts),
        m(&[&[0x62, 0xdfff]])
    );
    assert_eq!(
        run::<u16>("a.b", UTF, &[0x61, 0x62, 0xdfff, 0x62], opts),
        R::N
    );
    assert_eq!(
        run::<u16>(r"^.\p{Cs}", UTF, &[0x62, 0xdfff], opts),
        m(&[&[0x62, 0xdfff]])
    );

    // The DFA agrees with the VM on whether there is a match, on random
    // short sequences of surrogates, pairs and ASCII. Partial matching
    // differs between upstream's two matchers, and so does a lookbehind
    // that steps back onto a lone low surrogate (both matchers step back
    // one unit and start there, but the DFA's nested match does not check
    // where the branch ends): those are only run.
    // So are subjects with a lone low surrogate after another unit, which
    // upstream's two matchers step over differently (above).
    let agree = 8;
    let patterns = [
        "^.+$",
        "a.b",
        r"\X",
        r"\b",
        r"\p{Cs}",
        r"[^a]+",
        r"\Ra",
        "^.{2}",
        r"(?<=.)a",
        r"(?<!\x{10400})a",
    ];
    let res: Vec<Regex<u16>> = patterns.iter().map(|p| compile::<u16>(p, UTF)).collect();
    let alphabet = [0x61u16, 0x62, 0xd801, 0xdc00, 0xdfff, 0x0a, 0x0d];
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut ws = vec![0; 1000];
    for _ in 0..3000 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let pick = |v: u64, n: usize| usize::try_from(v % n as u64).unwrap();
        let s: Vec<u16> = (0..pick(seed, 6))
            .map(|k| alphabet[pick(seed >> (8 + 5 * k), alphabet.len())])
            .collect();
        for (k, (re, p)) in res.iter().zip(patterns).enumerate() {
            for mo in [opts | PARTIAL_HARD, opts | PARTIAL_SOFT] {
                if let R::E(e) = dfa(re, &s, mo, &mut ws) {
                    panic!("{p} {s:x?} {mo:#x}: error {e}");
                }
            }
            let dfa_status = match dfa(re, &s, opts, &mut ws) {
                R::M(_) => MatchStatus::Matched,
                R::N => MatchStatus::NoMatch,
                r => panic!("{p} {s:x?}: {r:?}"),
            };
            let lone_low_after = s
                .windows(2)
                .any(|w| (0xdc00..0xe000).contains(&w[1]) && !(0xd800..0xdc00).contains(&w[0]));
            if k < agree && !lone_low_after {
                assert_eq!(dfa_status, vm_status(re, &s, opts), "{p} {s:x?}");
            }
        }
    }
}

/// `DfaPattern::dfa_match` with a workspace of `size` words.
fn with_workspace<U: CodeUnit>(p: &DfaPattern<U>, subject: &[U], size: usize, options: u32) -> R {
    let mut ws = vec![0; size];
    let mut ov = vec![0; 30];
    match p.dfa_match(
        subject,
        0,
        &MatchOptions::with_options(options),
        &mut ws,
        &mut ov,
        None,
    ) {
        Ok(o) => match o.status {
            MatchStatus::Matched => R::M(vec![vec![o.count]]),
            MatchStatus::Partial => R::P(vec![]),
            MatchStatus::NoMatch => R::N,
        },
        Err(e) => R::E(e.code),
    }
}

fn dfa_pattern<U: CodeUnit>(p: &str, options: u32) -> DfaPattern<U> {
    let units = pattern_units::<U>(p.as_bytes(), options & UTF != 0).unwrap();
    DfaPattern::new(&units, &CompileOptions::with_options(options)).unwrap()
}

// Negative: the workspace is counted in ints, not code units, so it runs
// out at the same size at every width for the same pattern and ASCII
// subject.
#[test]
fn workspace_full_at_the_same_point() {
    let cases = [
        ("a|b|c|d|e|f|g|h", "h"),
        ("(?:a|ab|abc|abcd)*x", "abcdabcabx"),
        ("word (?:[a-z]+ ){0,30}end", "word a b c d e f g h i end"),
    ];
    for (p, s) in cases {
        let p8 = dfa_pattern::<u8>(p, NO_AUTO_POSSESS);
        let p16 = dfa_pattern::<u16>(p, NO_AUTO_POSSESS);
        let p32 = dfa_pattern::<u32>(p, NO_AUTO_POSSESS | UTF);
        let s8 = s.as_bytes().to_vec();
        let s16: Vec<u16> = s.bytes().map(u16::from).collect();
        let s32: Vec<u32> = s.bytes().map(u32::from).collect();
        let mut first_ok = None;
        for size in MIN_WORKSPACE..400 {
            let r8 = with_workspace(&p8, &s8, size, 0);
            assert_eq!(with_workspace(&p16, &s16, size, 0), r8, "{p} {size}");
            assert_eq!(with_workspace(&p32, &s32, size, 0), r8, "{p} {size}");
            if r8 != R::E(codes::ERROR_DFA_WSSIZE) && first_ok.is_none() {
                first_ok = Some(size);
            }
        }
        // The smallest workspace runs out on every case.
        assert_eq!(
            with_workspace(&p16, &s16, MIN_WORKSPACE, 0),
            R::E(codes::ERROR_DFA_WSSIZE),
            "{p}"
        );
        assert!(first_ok.is_some(), "{p}");
    }
    // Below the minimum is refused before anything runs.
    let p = dfa_pattern::<u16>("a", 0);
    assert_eq!(
        with_workspace(&p, &[0x61], MIN_WORKSPACE - 1, 0),
        R::E(codes::ERROR_DFA_WSSIZE)
    );
}

// Negative: a forged restart workspace is refused at every width.
#[test]
fn forged_restart_is_refused() {
    fn check<U: CodeUnit>() {
        let re = compile::<U>("abcdef", 0);
        let s = |t: &str| -> Vec<U> {
            t.bytes()
                .map(|b| U::from_value(u32::from(b)).unwrap())
                .collect()
        };
        let bad = R::E(codes::ERROR_DFA_BADRESTART);
        let mut ws = vec![0i32; 1000];
        ws[0] = -1;
        assert_eq!(dfa(&re, &s("abc"), DFA_RESTART, &mut ws), bad);
        let mut ws = vec![0i32; 1000];
        assert_eq!(dfa(&re, &s("abc"), DFA_RESTART, &mut ws), bad);
        ws[1] = 500;
        assert_eq!(dfa(&re, &s("abc"), DFA_RESTART, &mut ws), bad);
        assert_eq!(
            dfa(&re, &s("abc"), PARTIAL_SOFT, &mut ws),
            R::P(vec![0x61, 0x62, 0x63])
        );
        let which = usize::try_from(ws[0]).unwrap();
        let base = 2 + which * 3 * 166;
        for off in [0, i32::MAX, -i32::MAX, 10_000] {
            let mut w = ws.clone();
            w[base] = off;
            assert_eq!(dfa(&re, &s("def"), DFA_RESTART, &mut w), bad, "{off}");
        }
        let mut w = ws.clone();
        w[base + 1] = -1;
        assert_eq!(dfa(&re, &s("def"), DFA_RESTART, &mut w), bad);
        assert_eq!(
            dfa(&re, &s("def"), DFA_RESTART, &mut ws),
            m(&[&[0x64, 0x65, 0x66]])
        );
    }
    check::<u8>();
    check::<u16>();
    check::<u32>();
}

#[test]
fn start_of_match_optimizations_at_every_width() {
    // A first code unit above 255, a caseless one, a start bitmap and a
    // required unit, in long subjects, give the results without the
    // optimizations.
    let x = 0x1234u32;
    let mut s = vec![0x61u32; 200];
    s.extend([x, 0x62, 0x63]);
    for p in [
        r"\x{1234}bc",
        r"(?i)\x{1234}BC",
        r"[\x{1234}\x{1235}]b",
        r"a*\x{1234}b",
    ] {
        for opt in [0, NO_START_OPTIMIZE] {
            let r16 = run::<u16>(p, opt, &s, 0);
            let r32 = run::<u32>(p, opt, &s, 0);
            assert_ne!(r16, R::N, "{p}");
            assert_eq!(r16, r32, "{p}");
            assert_eq!(r16, run::<u16>(p, NO_START_OPTIMIZE, &s, 0), "{p}");
        }
    }
}

// #375: `pcre2_dfa_match` runs `\p{Any}` and a class of every character
// as OP_ALLANY in UTF mode, as `.` with DOTALL, so a repeat of one takes
// the stray units of an unchecked subject. The spans are libpcre2
// 10.49's (pcre2test dfa, no_utf_check); a single one takes the stray
// unit as a character of its own there, so `\p{Any}\x{100}` fails where
// `pcre2_match` gives 0..4.
#[test]
fn unchecked_allany_takes_stray_units() {
    fn span<U: CodeUnit>(pattern: &str, subject: &[U]) -> Option<[usize; 2]> {
        let re = compile::<U>(pattern, UTF);
        let mut ws = vec![0; 1000];
        let mut ov = vec![usize::MAX; 2];
        let mo = MatchOptions::with_options(NO_UTF_CHECK);
        let r = dfa_match(&re, subject, 0, &mo, &mut ws, &mut ov, None).unwrap();
        (r.status == MatchStatus::Matched).then_some([ov[0], ov[1]])
    }
    let stray = b"#\x80\xc4\x80";
    for (p, s, want) in [
        ("\\p{Any}*\\x{100}", &stray[..], Some([0, 4])),
        ("\\p{Any}*\\x{100}", &stray[1..], Some([0, 3])),
        ("[\\x00-\\x{10ffff}]*\\x{100}", &stray[..], Some([0, 4])),
        ("[\\p{Any}\\p{Lu}]*\\x{100}", &stray[..], Some([0, 4])),
        ("\\p{Any}\\x{100}", &stray[..], None),
        ("\\p{Any}\\x{100}", &stray[1..], Some([0, 3])),
        ("(?s).\\x{100}", &stray[..], None),
    ] {
        assert_eq!(span::<u8>(p, s), want, "{p} {s:x?}");
    }
    let s16 = [0x23u16, 0xdc00, 0xd800, 0xdc00];
    assert_eq!(span::<u16>("\\p{Any}*\\x{10000}", &s16), Some([0, 4]));
    let s32 = [0x23u32, 0x11_0000, 0x100];
    assert_eq!(span::<u32>("\\p{Any}*\\x{100}", &s32), Some([0, 3]));
}

/// A repeated negated escape class (`[^\W]*`) is an `OP_CLASS` at every
/// width, so it is possessified before a repeat it cannot overlap and the
/// DFA lists only the longest match there, as libpcre2 10.49's
/// `pcre2_dfa_match` does; without auto-possessification, or under UCP
/// (where it is a property class), every shorter match is listed too
/// (#673).
#[test]
fn negated_escape_class_possessified_at_every_width() {
    fn all<U: CodeUnit>() {
        let (a, sp) = (0x61, 0x20);
        let w = U::WIDTH;
        for utf in [0, UTF] {
            assert_eq!(
                run::<U>(r"[^\W]*\s*", utf, &[a, a], 0),
                m(&[&[a, a]]),
                "{w:?} {utf:#x}"
            );
            assert_eq!(
                run::<U>(r"[^\S]*\w*", utf, &[sp, sp], 0),
                m(&[&[sp, sp]]),
                "{w:?} {utf:#x}"
            );
            assert_eq!(
                run::<U>(r"[^\W]*\s*", utf | NO_AUTO_POSSESS, &[a, a], 0),
                m(&[&[a, a], &[a], &[]]),
                "{w:?} {utf:#x}"
            );
            assert_eq!(
                run::<U>(r"[^\W]*\s*", utf | UCP, &[a, a], 0),
                m(&[&[a, a], &[a], &[]]),
                "{w:?} {utf:#x}"
            );
        }
    }
    all::<u8>();
    all::<u16>();
    all::<u32>();
}

// ABI-032 (#670): at 32 bits libpcre2 10.49's DFA takes the subject unit
// 0xffffffff as the character of a single-character repeat (its other
// case is NOTACHAR when the item is not caseless), so `R*` matches
// `\x{ffffffff}` at 0..1 and `[^R]+` does not match it. cg-pcre2 matches the
// unit only where the item says so, as `pcre2_match` does.
#[test]
fn dfa_repeat_never_takes_notachar_as_the_character() {
    fn span(pattern: &str, options: u32, subject: &[u32]) -> Option<[usize; 2]> {
        let re = compile::<u32>(pattern, options);
        let mut ws = vec![0; 1000];
        let mut ov = vec![usize::MAX; 2];
        let mo = MatchOptions::with_options(0);
        let r = dfa_match(&re, subject, 0, &mo, &mut ws, &mut ov, None).unwrap();
        (r.status == MatchStatus::Matched).then_some([ov[0], ov[1]])
    }
    let f = 0xffff_ffffu32;
    for p in ["R*", "R?", "R*?", r"\x{100}*"] {
        assert_eq!(span(p, 0, &[f]), Some([0, 0]), "{p}");
    }
    assert_eq!(span(r"\x{0}+", NO_START_OPTIMIZE, &[f]), None);
    assert_eq!(span("[^R]*", 0, &[f]), Some([0, 1]));
    assert_eq!(span("[^R]+", 0, &[f]), Some([0, 1]));
    // Where libpcre2 agrees: the unit itself, `.`, a caseless letter and
    // the unit 0xfffffffe.
    assert_eq!(span(r"\x{ffffffff}*", 0, &[f]), Some([0, 1]));
    assert_eq!(span(".*", 0, &[f]), Some([0, 1]));
    assert_eq!(span("(?i)k*", 0, &[f]), Some([0, 0]));
    assert_eq!(span("R*", 0, &[0xffff_fffe]), Some([0, 0]));
}

/// `\X` repeated `{n,n+1}` for `n >= 2` is upstream's EXACT of `n` then a
/// `?`, whose `\X` at the end of the subject under PARTIAL_HARD does not
/// ask for more characters, as `{n,m}`'s UPTO does (#2042). Expected
/// answers are libpcre2 10.49's.
#[test]
fn extuni_counted_partial_hard_follows_upstream_opcodes() {
    fn case<U: CodeUnit>() {
        let a = 0x61;
        for (p, n, partial) in [
            (r"^\X{2,3}^", 2, true),
            (r"^\X{2,3}^", 3, false),
            (r"^\X{2,3}+^", 3, false),
            (r"^\X{2,3}?^", 3, false),
            (r"^\X{2,4}^", 3, true),
            (r"^\X{2,4}^", 4, true),
            (r"^\X{3,4}^", 3, true),
            (r"^\X{3,4}^", 4, false),
            (r"^\X{1,2}^", 2, true),
            (r"^\X{1,3}^", 3, true),
            (r"^\X{3}^", 3, true),
            (r"^\X{2,}^", 4, true),
        ] {
            let got = run::<U>(p, UTF, &vec![a; n], PARTIAL_HARD);
            let want = if partial { R::P(vec![a; n]) } else { R::N };
            assert_eq!(got, want, "{p} on {n} at {:?}", U::WIDTH);
        }
        // The fuzz-diff input of #2042.
        let s = [0x7b, 0x300, 0x301, 0x42, 0x300, 0x43, 0x300, 0x301];
        let mo = NOTEOL | NOTEMPTY_ATSTART | PARTIAL_HARD;
        assert_eq!(run::<U>(r"^\X{2,3}^\X", UTF, &s, mo), R::N);
    }
    case::<u8>();
    case::<u16>();
    case::<u32>();
}

// #2072: upstream compiles `(?n){min,}+` (min >= 2) as `min` bare calls
// and a possessive group that may match nothing, so an empty first
// iteration of that group does not fail the match, as it does for a
// written-out group. Every answer is libpcre2 10.49's pcre2_dfa_match.
#[test]
fn possessive_unbounded_call_repeat_follows_upstream() {
    fn case<U: CodeUnit>() {
        let s = |t: &str| t.chars().map(u32::from).collect::<Vec<u32>>();
        let w = U::WIDTH;
        let rows: &[(&str, u32, &str, u32, R)] = &[
            (r"^(\s*)x(?1){2,}+$", 0, "x", 0, m(&[&s("x")])),
            (r"^(\s*)x(?1){2,}+$", NO_AUTO_POSSESS, "x", 0, m(&[&s("x")])),
            (
                r"^(\s*)x(?1){2,}+$",
                NO_START_OPTIMIZE,
                "x",
                0,
                m(&[&s("x")]),
            ),
            (r"()(?1){2,}+", 0, "", 0, m(&[&[]])),
            (r"^(q?)z(?1){4,}+!", 0, "z!", 0, m(&[&s("z!")])),
            (r"^(a|)b(?1){2,}+c", 0, "bc", 0, m(&[&s("bc")])),
            (r"^(?<n>a?)b(?&n){2,}+c", 0, "bc", 0, m(&[&s("bc")])),
            // Controls: both libraries agreed before the fix.
            (r"^(\s*)x(?1){2,}$", 0, "x", 0, m(&[&s("x")])),
            (r"^(\s*)x(?:\s*){2,}+$", 0, "x", 0, R::N),
            (r"^(\s*)x(?1){2,5}+$", 0, "x", 0, m(&[&s("x")])),
            (r"^(\s*)x(?1){2}+$", 0, "x", 0, m(&[&s("x")])),
            (r"^(\s*)x(?1)*+$", 0, "x", 0, m(&[&s("x")])),
            (r"^(\s*)x(?1)++$", 0, "x", 0, R::N),
            (r"^(a*)b(?1){3,}+c", 0, "baac", 0, m(&[&s("baac")])),
            (r"^(q?)z(?1){4,}+!", 0, "zqqqq!", 0, m(&[&s("zqqqq!")])),
            // The calls are not atomic: the possessive group follows them.
            (
                r"(?(DEFINE)(a?))(?1){2,}+",
                0,
                "aab",
                0,
                m(&[&s("aab"), &s("aa")]),
            ),
            (
                r"(?(DEFINE)(a?))(?1){2,}+",
                0,
                "aab",
                ENDANCHORED,
                m(&[&[]]),
            ),
            (
                r"(?(DEFINE)(a?))(?1){2,}+",
                0,
                "aab",
                DFA_SHORTEST,
                m(&[&[]]),
            ),
            (r"^(a?)x(?1){2,}+$", 0, "xaa", 0, m(&[&s("xaa"), &s("xaa")])),
            (r"^(a?)x(?1){2,}+$", 0, "xaa", ENDANCHORED, R::N),
            (r"^(a?)x(?1){2,}+$", 0, "xaa", PARTIAL_HARD, R::P(s("xaa"))),
            (r"^(a?)x(?1){2,}+a", 0, "xaa", PARTIAL_SOFT, R::P(s("xaa"))),
            (r"^(a?)x(?1){2,}+a", 0, "xaa", DFA_SHORTEST, m(&[&s("xa")])),
        ];
        for (p, co, subject, mo, want) in rows {
            assert_eq!(
                &run::<U>(p, *co, &s(subject), *mo),
                want,
                "{p} on {subject:?} {mo:#x} at {w:?}"
            );
        }
    }
    case::<u8>();
    case::<u16>();
    case::<u32>();
}
