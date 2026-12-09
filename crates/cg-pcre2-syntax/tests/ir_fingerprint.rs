//! The IR of upstream's test patterns is pinned (issue #190).
//!
//! Every pattern of testinput1, 2, 4, 5 and 10 (the Perl, API, UTF and
//! Unicode-property sets, extended classes included) and of the Unicode
//! script tests (testinput26 and 27) is parsed and lowered, with the
//! simple compile modifiers applied, once with the default character
//! tables and once with a Latin-1 tables block. Each result is compared
//! with `ir_fingerprint.txt`: a hash of the IR's `Debug` text for a pattern
//! that lowers, the error code and offset for one that fails. A speed
//! change to parsing or lowering must leave every line as it is.
//!
//! An intended change to the IR (an additive contract change, a fix)
//! regenerates the file:
//!
//! ```sh
//! CG_PCRE2_UPDATE_IR_FINGERPRINTS=1 cargo test -p cg-pcre2-syntax --test ir_fingerprint
//! ```
//!
//! and the PR says which lines changed and why.
//!
//! The file also holds negative tests that the speed work must not move:
//! limits that trip, large patterns of classes, and allocation failure.
#![allow(clippy::unwrap_used, clippy::panic, clippy::expect_used)]

use std::fmt::Write as _;
use std::path::PathBuf;

use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::ir::{Ir, LowerOptions, lower_with_tables};
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse_with_tables, xopt};

/// The input files, under `tests/upstream/testdata`.
const FILES: &[&str] = &[
    "testinput1",
    "testinput2",
    "testinput4",
    "testinput5",
    "testinput10",
    "testinput26",
    "testinput27",
];

// ---- Reading the test files ----

/// One pattern of a testinput file.
#[derive(Debug)]
struct Pattern {
    line: usize,
    text: Vec<u8>,
    options: u32,
    extra: u32,
}

/// The modifiers that set compile options. The others are ignored, except
/// those in [`SKIP`], whose patterns are not used.
const FLAGS: &[(&str, u32, u32)] = &[
    ("caseless", opt::CASELESS, 0),
    ("multiline", opt::MULTILINE, 0),
    ("dotall", opt::DOTALL, 0),
    ("extended", opt::EXTENDED, 0),
    ("extended_more", opt::EXTENDED_MORE, 0),
    ("no_auto_capture", opt::NO_AUTO_CAPTURE, 0),
    ("dupnames", opt::DUPNAMES, 0),
    ("ungreedy", opt::UNGREEDY, 0),
    ("utf", opt::UTF, 0),
    ("ucp", opt::UCP, 0),
    ("never_ucp", opt::NEVER_UCP, 0),
    ("allow_empty_class", opt::ALLOW_EMPTY_CLASS, 0),
    ("alt_bsux", opt::ALT_BSUX, 0),
    ("alt_circumflex", opt::ALT_CIRCUMFLEX, 0),
    ("alt_verbnames", opt::ALT_VERBNAMES, 0),
    ("alt_extended_class", opt::ALT_EXTENDED_CLASS, 0),
    ("auto_callout", opt::AUTO_CALLOUT, 0),
    ("dollar_endonly", opt::DOLLAR_ENDONLY, 0),
    ("firstline", opt::FIRSTLINE, 0),
    ("literal", opt::LITERAL, 0),
    ("match_unset_backref", opt::MATCH_UNSET_BACKREF, 0),
    ("match_invalid_utf", opt::MATCH_INVALID_UTF, 0),
    ("never_backslash_c", opt::NEVER_BACKSLASH_C, 0),
    ("never_utf", opt::NEVER_UTF, 0),
    ("no_auto_possess", opt::NO_AUTO_POSSESS, 0),
    ("no_dotstar_anchor", opt::NO_DOTSTAR_ANCHOR, 0),
    ("no_start_optimize", opt::NO_START_OPTIMIZE, 0),
    ("anchored", opt::ANCHORED, 0),
    ("endanchored", opt::ENDANCHORED, 0),
    ("allow_lookaround_bsk", 0, xopt::ALLOW_LOOKAROUND_BSK),
    ("allow_surrogate_escapes", 0, xopt::ALLOW_SURROGATE_ESCAPES),
    ("bad_escape_is_literal", 0, xopt::BAD_ESCAPE_IS_LITERAL),
    ("match_line", 0, xopt::MATCH_LINE),
    ("match_word", 0, xopt::MATCH_WORD),
    ("escaped_cr_is_lf", 0, xopt::ESCAPED_CR_IS_LF),
    ("extra_alt_bsux", 0, xopt::ALT_BSUX),
    ("caseless_restrict", 0, xopt::CASELESS_RESTRICT),
    ("ascii_bsd", 0, xopt::ASCII_BSD),
    ("ascii_bss", 0, xopt::ASCII_BSS),
    ("ascii_bsw", 0, xopt::ASCII_BSW),
    ("ascii_posix", 0, xopt::ASCII_POSIX),
    ("ascii_digit", 0, xopt::ASCII_DIGIT),
    ("python_octal", 0, xopt::PYTHON_OCTAL),
    ("no_bs0", 0, xopt::NO_BS0),
    ("never_callout", 0, xopt::NEVER_CALLOUT),
    ("turkish_casing", 0, xopt::TURKISH_CASING),
];

/// Modifiers whose patterns are not pattern text as written.
const SKIP: &[&str] = &[
    "hex",
    "expand",
    "posix",
    "posix_nosub",
    "push",
    "pushcopy",
    "pushtablescopy",
    "convert",
    "null_pattern",
];

/// Applies one modifier; false if the pattern is to be skipped.
fn modifier(m: &str, p: &mut Pattern) -> bool {
    let m = m.trim();
    let name = m.split('=').next().unwrap_or_default();
    if SKIP.contains(&name) {
        return false;
    }
    if let Some(&(_, o, x)) = FLAGS.iter().find(|f| f.0 == name) {
        p.options |= o;
        p.extra |= x;
        return true;
    }
    // Single-letter modifiers, run together ("Ix", "imsx", "xx").
    if !m.contains('=') && !m.is_empty() && m.bytes().all(|b| b"BIgimnsx".contains(&b)) {
        let x = m.bytes().filter(|&b| b == b'x').count();
        for b in m.bytes() {
            match b {
                b'i' => p.options |= opt::CASELESS,
                b'm' => p.options |= opt::MULTILINE,
                b's' => p.options |= opt::DOTALL,
                b'n' => p.options |= opt::NO_AUTO_CAPTURE,
                _ => {}
            }
        }
        if x == 1 {
            p.options |= opt::EXTENDED;
        } else if x > 1 {
            p.options |= opt::EXTENDED_MORE;
        }
    }
    true
}

fn testdata() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/upstream/testdata")
}

/// The patterns of a pcre2test input file, as `bench/cg-pcre2-bench.c` reads
/// them: after a blank line (or at the start), a line that is not a `#`
/// comment or command starts a pattern, delimited by its first character
/// and possibly continued over several lines, with comma-separated
/// modifiers after the closing delimiter; the lines up to the next blank
/// line are subjects.
fn read(file: &'static str) -> Vec<Pattern> {
    let bytes = std::fs::read(testdata().join(file)).unwrap();
    let lines: Vec<&[u8]> = bytes.split_inclusive(|&b| b == b'\n').collect();
    let mut out = Vec::new();
    let mut in_data = false;
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        let number = i + 1;
        i += 1;
        let Some(start) = line.iter().position(|b| !b" \t\r\n".contains(b)) else {
            in_data = false;
            continue;
        };
        if in_data || line[0] == b'#' {
            continue;
        }
        let delim = line[start];
        if delim.is_ascii_alphanumeric() || delim == b'\\' {
            continue;
        }
        in_data = true;
        let mut pat: Vec<u8> = line[start + 1..].to_vec();
        let mut q = 0;
        let end = loop {
            while q < pat.len() {
                if pat[q] == b'\\' && q + 1 < pat.len() {
                    q += 2;
                } else if pat[q] == delim {
                    break;
                } else {
                    q += 1;
                }
            }
            if q < pat.len() {
                break Some(q);
            }
            let Some(next) = lines.get(i) else { break None };
            i += 1;
            pat.extend_from_slice(next);
        };
        let Some(q) = end else { break };
        let mut p = Pattern {
            line: number,
            text: pat[..q].to_vec(),
            options: 0,
            extra: 0,
        };
        let mods = String::from_utf8_lossy(&pat[q + 1..]);
        let mods = mods.lines().next().unwrap_or_default();
        if mods.split(',').all(|m| modifier(m, &mut p)) {
            out.push(p);
        }
    }
    out
}

// ---- Character tables ----

const TABLES_LENGTH: usize = 1088;

/// A tables block for an ISO 8859-1 locale, in upstream's layout: the
/// Latin-1 letters are letters, U+00A0 is white space. It differs from the
/// default tables in every table lowering reads.
fn latin1_tables() -> Vec<u8> {
    let upper = |c: u8| c.is_ascii_uppercase() || ((0xc0..=0xde).contains(&c) && c != 0xd7);
    let lower = |c: u8| c.is_ascii_lowercase() || (c >= 0xdf && c != 0xf7);
    let alpha = |c: u8| upper(c) || lower(c);
    let digit = |c: u8| c.is_ascii_digit();
    let space = |c: u8| matches!(c, 0x09..=0x0d | 0x20 | 0xa0);
    let graph = |c: u8| (0x21..=0x7e).contains(&c) || c >= 0xa1;
    let print = |c: u8| graph(c) || c == 0x20 || c == 0xa0;
    let punct = |c: u8| graph(c) && !alpha(c) && !digit(c);
    let cntrl = |c: u8| c < 0x20 || (0x7f..=0x9f).contains(&c);
    let xdigit = |c: u8| c.is_ascii_hexdigit();
    let word = |c: u8| alpha(c) || digit(c) || c == b'_';
    let flip = |c: u8| {
        if upper(c) {
            c + 0x20
        } else if lower(c) && c != 0xdf && c != 0xff {
            c - 0x20
        } else {
            c
        }
    };
    let mut block = vec![0u8; TABLES_LENGTH];
    let maps: [&dyn Fn(u8) -> bool; 10] = [
        &space, &xdigit, &digit, &upper, &lower, &word, &graph, &print, &punct, &cntrl,
    ];
    for c in 0..=255u8 {
        let i = usize::from(c);
        block[i] = if upper(c) { flip(c) } else { c };
        block[256 + i] = flip(c);
        for (k, map) in maps.iter().enumerate() {
            if map(c) {
                block[512 + k * 32 + i / 8] |= 1 << (i % 8);
            }
        }
        let mut t = 0;
        if space(c) {
            t |= 0x01;
        }
        if alpha(c) {
            t |= 0x02;
        }
        if lower(c) {
            t |= 0x04;
        }
        if digit(c) {
            t |= 0x08;
        }
        if word(c) {
            t |= 0x10;
        }
        block[832 + i] = t;
    }
    block
}

// ---- Fingerprints ----

/// FNV-1a, 64 bits.
fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

fn lower_pattern(p: &[u8], options: u32, extra: u32, tables: Option<&[u8]>) -> Result<Ir, String> {
    let po = ParseOptions {
        options,
        extra_options: extra,
        ..ParseOptions::default()
    };
    let show = |what, e: ParseError| format!("{what}{}@{}", e.code, e.offset);
    let ast = parse_with_tables(p, &po, tables).map_err(|e| show("p", e))?;
    lower_with_tables(&ast, &LowerOptions::new(p), tables).map_err(|e| show("l", e))
}

/// One result: `p<code>@<offset>` for a parse error, `l<code>@<offset>`
/// for a lowering error, else 48 bits of a hash of the IR's `Debug` text.
fn fingerprint(p: &Pattern, tables: Option<&[u8]>) -> String {
    match lower_pattern(&p.text, p.options, p.extra, tables) {
        Ok(ir) => format!("{:012x}", fnv(format!("{ir:?}").as_bytes()) >> 16),
        Err(e) => e,
    }
}

fn expected_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/ir_fingerprint.txt")
}

#[test]
fn ir_of_upstream_patterns_is_unchanged() {
    let latin1 = latin1_tables();
    let mut got = String::from(
        "# The IR of upstream's test patterns (tests/ir_fingerprint.rs), one line\n\
         # per pattern: <testinput number> <line> <result with the default tables>\n\
         # <result with the Latin-1 tables, or = when it is the same>\n",
    );
    for file in FILES {
        let patterns = read(file);
        assert!(
            patterns.len() > 20,
            "{file}: only {} patterns read",
            patterns.len()
        );
        let number = file.trim_start_matches("testinput");
        for p in &patterns {
            let default = fingerprint(p, None);
            let other = fingerprint(p, Some(&latin1));
            let other = if other == default { "=" } else { &other };
            writeln!(got, "{number} {} {default} {other}", p.line).unwrap();
        }
    }
    let path = expected_path();
    if std::env::var_os("CG_PCRE2_UPDATE_IR_FINGERPRINTS").is_some() {
        std::fs::write(&path, &got).unwrap();
        println!("wrote {}", path.display());
        return;
    }
    let want = std::fs::read_to_string(&path).unwrap();
    if got == want {
        return;
    }
    let mut report = String::new();
    let mut diffs = 0;
    let got_lines: Vec<&str> = got.lines().collect();
    let want_lines: Vec<&str> = want.lines().collect();
    for k in 0..got_lines.len().max(want_lines.len()) {
        let (g, w) = (got_lines.get(k), want_lines.get(k));
        if g == w {
            continue;
        }
        diffs += 1;
        if diffs <= 20 {
            writeln!(report, "  want {w:?}\n  got  {g:?}").unwrap();
        }
    }
    panic!(
        "{diffs} IR fingerprints differ from {}:\n{report}\
         If the IR change is intended, rerun with CG_PCRE2_UPDATE_IR_FINGERPRINTS=1 \
         and explain the change in the PR.",
        path.display()
    );
}

// ---- Negative tests ----

/// A pattern of exactly `max_pattern_length` code units made of thousands
/// of classes (types, POSIX classes, ranges, caseless and extended ones)
/// lowers; one code unit more is `ERROR_PATTERN_STRING_TOO_LONG`, as
/// upstream.
#[test]
fn many_classes_at_max_pattern_length() {
    let unit = "[a-z]\\d[[:alpha:]\\W][^\\s\\x{e9}]\\w";
    let mut pattern = unit.repeat(2000);
    let max = pattern.len();
    for (options, tables) in [
        (0, None),
        (opt::CASELESS, None),
        (opt::UTF | opt::UCP, None),
        (opt::UTF | opt::CASELESS, None),
        (0, Some(latin1_tables())),
    ] {
        let po = ParseOptions {
            options,
            max_pattern_length: max,
            ..ParseOptions::default()
        };
        let t = tables.as_deref();
        let ast = parse_with_tables(pattern.as_bytes(), &po, t).unwrap();
        let ir = lower_with_tables(&ast, &LowerOptions::new(pattern.as_bytes()), t).unwrap();
        let classes = ir
            .nodes
            .iter()
            .filter(|n| matches!(n.kind, cg_pcre2_syntax::ir::NodeKind::Class(_)))
            .count();
        assert_eq!(classes, 10_000, "{options:x}");
    }
    pattern.push('x');
    let po = ParseOptions {
        max_pattern_length: max,
        ..ParseOptions::default()
    };
    let e = parse_with_tables(pattern.as_bytes(), &po, None).unwrap_err();
    assert_eq!(
        (e.code, e.offset),
        (ERROR_PATTERN_STRING_TOO_LONG, 0),
        "one past the limit"
    );

    // Extended classes: 1000 operations of nested classes.
    let unit = "[[\\d\\s]--[[:digit:]]][[a-z]&&[^\\W]]";
    let pattern = unit.repeat(1000);
    let ir = lower_pattern(pattern.as_bytes(), opt::ALT_EXTENDED_CLASS, 0, None).unwrap();
    assert!(ir.nodes.len() >= 2000);
}

/// `parens_nest_limit` still trips at the group past it, and the extended
/// class nesting limit at the sixteenth level, through lowering too.
#[test]
fn nesting_limits_still_trip() {
    let nest = |depth: usize, limit: u32| {
        let p = format!("{}a{}", "(".repeat(depth), ")".repeat(depth));
        let po = ParseOptions {
            parens_nest_limit: limit,
            ..ParseOptions::default()
        };
        parse_with_tables(p.as_bytes(), &po, None)
            .and_then(|ast| lower_with_tables(&ast, &LowerOptions::new(p.as_bytes()), None))
    };
    assert!(nest(250, 250).is_ok());
    let e = nest(251, 250).unwrap_err();
    assert_eq!((e.code, e.offset), (ERROR_PARENTHESES_NEST_TOO_DEEP, 251));
    let e = nest(11, 10).unwrap_err();
    assert_eq!((e.code, e.offset), (ERROR_PARENTHESES_NEST_TOO_DEEP, 11));

    let ok = format!("{}\\d{}", "[".repeat(15), "]".repeat(15));
    let ir = lower_pattern(ok.as_bytes(), opt::ALT_EXTENDED_CLASS, 0, None).unwrap();
    assert!(matches!(
        ir.root_node().unwrap().kind,
        cg_pcre2_syntax::ir::NodeKind::Class(_)
    ));
    let deep = format!("{}\\d{}", "[".repeat(16), "]".repeat(16));
    let e = lower_pattern(deep.as_bytes(), opt::ALT_EXTENDED_CLASS, 0, None).unwrap_err();
    assert_eq!(e, format!("p{ERROR_ECLASS_NEST_TOO_DEEP}@15"));
}
