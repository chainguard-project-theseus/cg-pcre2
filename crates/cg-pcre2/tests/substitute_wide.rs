//! `cg_pcre2::substitute` at the 16- and 32-bit widths (#194, design 4.5 and
//! 4.9): the replacement language, case forcing, the callouts and the
//! output protocol over `u16` and `u32` code units.
//!
//! First the substitute blocks of upstream's `testinput2` and `testinput5`,
//! run through `Regex<U>` the way `pcre2test -16` and `-32` run them, and
//! compared with `testoutput2` and `testoutput5`, which `RunTest` uses for
//! every width. The same run at 8 bits checks the harness. Then the
//! width-specific rules the files do not reach: case forcing above 0xffff
//! in UTF-16, `\x{}` and octal limits per width, short buffers counted in
//! code units, and invalid UTF-16 and UTF-32 replacements.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]
// Unit values in this file are checked to fit before they are narrowed.
#![allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]

use core::ops::Range;

use cg_pcre2::codes;
use cg_pcre2::options::*;
use cg_pcre2::substitute::{
    CASE_LOWER, CASE_TITLE_FIRST, CASE_UPPER, CalloutBlock, Callouts, CaseInput, Matcher, Request,
    SUBSTITUTE_EXTENDED, SUBSTITUTE_GLOBAL, SUBSTITUTE_LITERAL, SUBSTITUTE_MATCHED,
    SUBSTITUTE_OVERFLOW_LENGTH, SUBSTITUTE_REPLACEMENT_ONLY, SUBSTITUTE_UNKNOWN_UNSET,
    SUBSTITUTE_UNSET_EMPTY, Substituted, bumpalong, substitute,
};
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::{CompileOptions, MatchLimits, MatchOptions, MatchState, MatchStatus, Regex, Width};
use cg_pcre2_testdata::{
    Block, COMPILE_BITS, CompileExpect, EXTRA_BITS, Modifier, Piece, TestFile, bit, load, parse,
    utf8_values,
};

// ---- The matcher ----

/// `pcre2_match` into a match data block of `pairs` pairs, over a
/// `Regex<U>`.
struct RegexMatcher<'a, U: CodeUnit> {
    re: &'a Regex<U>,
    subject: &'a [U],
    limits: MatchLimits,
    state: MatchState,
    ovector: Vec<usize>,
    mark: Option<Vec<U>>,
}

impl<'a, U: CodeUnit> RegexMatcher<'a, U> {
    fn new(re: &'a Regex<U>, subject: &'a [U], pairs: usize) -> Self {
        RegexMatcher {
            re,
            subject,
            limits: MatchLimits::default(),
            state: MatchState::new(),
            ovector: vec![UNSET; pairs * 2],
            mark: None,
        }
    }
}

impl<U: CodeUnit> Matcher<U> for RegexMatcher<'_, U> {
    fn run(&mut self, start: usize, options: u32) -> i32 {
        self.ovector.fill(UNSET);
        let opts = MatchOptions {
            options,
            limits: self.limits,
        };
        match self.re.match_at(
            self.subject,
            start,
            &opts,
            &mut self.state,
            &mut self.ovector,
        ) {
            Ok(o) => {
                self.mark = o.mark.and_then(|m| self.re.mark(m)).map(<[U]>::to_vec);
                match o.status {
                    MatchStatus::Matched => {
                        let pairs = self.ovector.len() / 2;
                        let set = o.captures as usize;
                        if set > pairs { 0 } else { set as i32 }
                    }
                    MatchStatus::Partial => codes::ERROR_PARTIAL,
                    MatchStatus::NoMatch => codes::ERROR_NOMATCH,
                }
            }
            Err(e) => e.code,
        }
    }
    fn ovector(&self) -> &[usize] {
        &self.ovector
    }
    fn mark(&self) -> Option<&[U]> {
        self.mark.as_deref()
    }
}

// ---- Code units ----

/// `c` as UTF-8 by RFC 2279 (surrogates and values up to 31 bits too), as
/// pcre2test's `ord_to_utf8` and the library's `ord2utf`.
fn utf8_of(c: u32) -> Vec<u8> {
    if c < 0x80 {
        return vec![c as u8];
    }
    let len = match c {
        0..=0x7ff => 2,
        0x800..=0xffff => 3,
        0x1_0000..=0x1f_ffff => 4,
        0x20_0000..=0x3ff_ffff => 5,
        _ => 6,
    };
    let lead = [0, 0, 0xc0u8, 0xe0, 0xf0, 0xf8, 0xfc][len];
    let mut out = vec![0u8; len];
    let mut v = c;
    for slot in out.iter_mut().skip(1).rev() {
        *slot = 0x80 | (v & 0x3f) as u8;
        v >>= 6;
    }
    out[0] = lead | v as u8;
    out
}

/// Character values as `U` units: in UTF mode a character is encoded
/// (UTF-8 by RFC 2279, a surrogate pair above 0xffff in UTF-16); outside
/// it, or when the value has no encoding, a value is one unit. `None` when
/// a value does not fit.
fn encode<U: CodeUnit>(values: &[u32], utf: bool) -> Option<Vec<U>> {
    let mut out = Vec::new();
    for &c in values {
        match U::WIDTH {
            Width::W8 if utf => {
                for b in utf8_of(c) {
                    out.push(U::from_value(u32::from(b))?);
                }
            }
            Width::W16 if utf && c > 0xffff => {
                let v = c.checked_sub(0x1_0000).filter(|&v| v < 0x10_0000)?;
                out.push(U::from_value(0xd800 | (v >> 10))?);
                out.push(U::from_value(0xdc00 | (v & 0x3ff))?);
            }
            _ => out.push(U::from_value(c)?),
        }
    }
    Some(out)
}

/// Text written in ASCII (or UTF-8 in UTF mode) as `U` units.
fn units<U: CodeUnit>(text: &str, utf: bool) -> Vec<U> {
    let values: Vec<u32> = if utf {
        text.chars().map(u32::from).collect()
    } else {
        text.bytes().map(u32::from).collect()
    };
    encode(&values, utf).expect("text fits the width")
}

fn values<U: CodeUnit>(s: &[U]) -> Vec<u32> {
    s.iter().map(|u| u.value()).collect()
}

/// pcre2test's copy of a replacement or substitute string to the width
/// (`copy_substitute_string`): valid UTF-8 is decoded in UTF mode;
/// otherwise each byte is a unit.
fn replacement_units<U: CodeUnit>(text: &[u8], utf: bool) -> Option<Vec<U>> {
    match utf8_values(text) {
        Some(values) if utf => encode(&values, true),
        _ => text.iter().map(|&b| U::from_value(u32::from(b))).collect(),
    }
}

/// A subject line as pcre2test passes it to the library of `U`'s width:
/// the line's UTF-8 decoded in UTF mode, else a unit a byte, and escaped
/// values as units (one byte for `\x` in 8-bit UTF mode). `None` for a
/// repeat or a value that does not fit.
fn subject_units<U: CodeUnit>(pieces: &[Piece], utf: bool) -> Option<Vec<U>> {
    let mut out = Vec::new();
    let mut bytes = Vec::new();
    let flush = |bytes: &mut Vec<u8>, out: &mut Vec<U>| -> Option<()> {
        let values = if utf {
            utf8_values(bytes)?
        } else {
            bytes.iter().map(|&b| u32::from(b)).collect()
        };
        out.extend(encode::<U>(&values, utf)?);
        bytes.clear();
        Some(())
    };
    for piece in pieces {
        match piece {
            Piece::Byte(b) => bytes.push(*b),
            Piece::Char(c, enc) => {
                flush(&mut bytes, &mut out)?;
                let raw = U::WIDTH == Width::W8
                    && match enc {
                        cg_pcre2_testdata::Encoding::Raw => true,
                        cg_pcre2_testdata::Encoding::Utf => false,
                        cg_pcre2_testdata::Encoding::Mode => !utf,
                        cg_pcre2_testdata::Encoding::Octal => !utf || *c <= 0xff,
                    };
                if raw {
                    out.push(U::from_value(*c)?);
                } else {
                    out.extend(encode::<U>(&[*c], utf || U::WIDTH == Width::W8)?);
                }
            }
            Piece::Repeat(..) => return None,
        }
    }
    flush(&mut bytes, &mut out)?;
    Some(out)
}

// ---- pcre2test's printing ----

/// pcre2test's `pchar`.
fn pchar(c: u32, utf: bool, out: &mut Vec<u8>) {
    if (32..127).contains(&c) {
        out.push(c as u8);
    } else if c < 0x100 && !utf {
        out.extend(format!("\\x{c:02x}").bytes());
    } else {
        out.extend(format!("\\x{{{c:02x}}}").bytes());
    }
}

/// pcre2test's character decoding for printing (`utf_to_ord`): RFC 2279
/// UTF-8, a UTF-16 surrogate pair, or one unit. Returns the value and its
/// length, or `None` where pcre2test prints a unit by itself.
fn print_char<U: CodeUnit>(s: &[U]) -> Option<(u32, usize)> {
    let v: Vec<u32> = s.iter().take(6).map(|u| u.value()).collect();
    match U::WIDTH {
        Width::W8 => {
            let b = *v.first()?;
            let extra = match b {
                0xc0..=0xdf => 1,
                0xe0..=0xef => 2,
                0xf0..=0xf7 => 3,
                0xf8..=0xfb => 4,
                0xfc..=0xfd => 5,
                _ => return None,
            };
            let bytes: Vec<u8> = v.get(..=extra)?.iter().map(|&x| x as u8).collect();
            utf8_values(&bytes).map(|c| (c[0], extra + 1))
        }
        Width::W16 => match v.as_slice() {
            [hi @ 0xd800..=0xdbff, lo @ 0xdc00..=0xdfff, ..] => {
                Some((0x1_0000 + ((hi - 0xd800) << 10) + (lo - 0xdc00), 2))
            }
            _ => None,
        },
        Width::W32 => None,
    }
}

/// pcre2test's `pchars`.
fn pchars<U: CodeUnit>(s: &[U], utf: bool, out: &mut Vec<u8>) {
    let mut i = 0;
    while let Some(u) = s.get(i) {
        if utf && let Some((c, len)) = print_char(&s[i..]) {
            pchar(c, utf, out);
            i += len;
            continue;
        }
        pchar(u.value(), utf, out);
        i += 1;
    }
}

/// pcre2test's `ptrunc_8`, `_16` and `_32`: up to ten characters of `p`
/// left of `offset` (with `...` before when there are more), or right of
/// it (with `...` after).
fn ptrunc<U: CodeUnit>(p: &[U], offset: usize, left: bool, utf: bool, out: &mut Vec<u8>) {
    let cont = |u: &U| {
        utf && match U::WIDTH {
            Width::W8 => u.value() & 0xc0 == 0x80,
            Width::W16 => u.value() & 0xfc00 == 0xdc00,
            Width::W32 => false,
        }
    };
    let (mut start, mut end) = (offset, offset);
    let mut printed = 0;
    if left {
        while start > 0 && printed < 10 {
            printed += 1;
            start -= 1;
            while start > 0 && cont(&p[start]) {
                start -= 1;
            }
        }
        if start > 0 {
            out.extend_from_slice(b"...");
        }
    } else {
        while end < p.len() && printed < 10 {
            printed += 1;
            end += 1;
            while end < p.len() && cont(&p[end]) {
                end += 1;
            }
        }
    }
    let mut i = start;
    while i < end {
        if U::WIDTH == Width::W8 {
            out.push(p[i].value() as u8);
            i += 1;
            continue;
        }
        let (c, len) = print_char(&p[i..end]).unwrap_or((p[i].value(), 1));
        i += len;
        if c > 0xff || (utf && c > 0x7f) {
            out.extend(utf8_of(c));
        } else {
            out.push(c as u8);
        }
    }
    if !left && end < p.len() {
        out.extend_from_slice(b"...");
    }
}

fn error_text(rc: i32, width: Width) -> String {
    cg_pcre2::error_message(rc, width)
        .map(|p| p.concat())
        .unwrap_or_default()
}

// ---- pcre2test's case callout ----

/// pcre2test's `case_transform`: a made-up case mapping that exercises
/// growing, shrinking and context-dependent results. `None` fails the
/// callout (on `!`); otherwise the units read, and the units written.
fn case_transform(to_case: i32, c1: u32, c2: Option<u32>) -> Option<(usize, Vec<u32>)> {
    let ch = |b: u8| u32::from(b);
    if c1 == ch(b'!') {
        return None;
    }
    let lower = to_case == CASE_LOWER;
    let title = to_case == CASE_TITLE_FIRST;
    let upper = to_case == CASE_UPPER;
    let one = |c: u8| Some((1, vec![ch(c)]));
    let two = |a: u8, b: u8| Some((1, vec![ch(a), ch(b)]));
    let c = u8::try_from(c1).unwrap_or(0);
    let c2b = c2.and_then(|v| u8::try_from(v).ok());
    match c {
        b'a' if !lower => one(b'B'),
        b'B' if lower => one(b'a'),
        b'd' if !lower => one(if title { b'D' } else { b'Z' }),
        b'D' if !title => one(if lower { b'd' } else { b'Z' }),
        b'Z' if !upper => one(if lower { b'd' } else { b'D' }),
        b'f' if !lower => two(b'S', b'S'),
        b's' if !lower => one(b'S'),
        b'S' if lower => one(b's'),
        b'O' if c2b == Some(b'O') && lower => Some((2, vec![ch(b'o')])),
        b'o' if !lower => two(b'O', b'O'),
        b'p' if c2b == Some(b'p') && !lower => Some((2, vec![ch(b'P')])),
        b'P' if lower => two(b'p', b'p'),
        b'l' if !lower => two(b'M', if title { b'n' } else { b'N' }),
        b'M' if lower => one(b'm'),
        b'm' if !lower => one(b'M'),
        b'N' if lower => one(b'n'),
        b'n' if !lower => one(b'N'),
        b'c' | b'k' if !lower => one(b'K'),
        b'K' if lower => one(if c2.is_none() || c2b == Some(b' ') {
            b'c'
        } else {
            b'k'
        }),
        b'i' | b'I' if matches!(c2b, Some(b'j' | b'J')) && title => {
            Some((2, vec![ch(b'I'), ch(b'J')]))
        }
        b'i' if !lower => one(b'I'),
        b'I' if lower => one(b'i'),
        b'j' if !lower => one(b'J'),
        b'J' if lower => one(b'j'),
        _ => Some((1, vec![c1])),
    }
}

/// pcre2test's `substitute_case_callout_function`.
fn case_callout<U: CodeUnit>(
    buf: &mut [U],
    input: CaseInput<'_, U>,
    output: Range<usize>,
    mut to_case: i32,
) -> usize {
    let src: Vec<u32> = match input {
        CaseInput::InPlace { start, len } => values(&buf[start..start + len]),
        CaseInput::Copy(s) => values(s),
    };
    let cap = output.len();
    let mut written = 0usize;
    let mut i = 0;
    while i < src.len() {
        let Some((read, write)) = case_transform(to_case, src[i], src.get(i + 1).copied()) else {
            return usize::MAX;
        };
        i += read;
        if to_case == CASE_TITLE_FIRST {
            to_case = CASE_LOWER;
        }
        if written + write.len() > cap {
            written += write.len();
        } else {
            for c in write {
                buf[output.start + written] = U::from_value(c).expect("ASCII");
                written += 1;
            }
        }
    }
    // As pcre2test, leave garbage in an output that did not fit.
    if written > cap {
        buf[output].fill(U::from_value(0xcd).expect("fits"));
    }
    written
}

// ---- Running the substitute blocks ----

/// Pattern modifiers this test does not model: other tables and APIs,
/// callouts that print, limits, NULL arguments and subject rewriting.
const UNMODELLED: &[&str] = &[
    "tables",
    "locale",
    "posix",
    "posix_nosub",
    "convert",
    "push",
    "pushcopy",
    "pushtablescopy",
    "altglobal",
    "dfa",
    "allvector",
    "heapframes_size",
    "memory",
    "find_limits",
    "find_limits_noheap",
    "match_limit",
    "depth_limit",
    "heap_limit",
    "null_replacement",
    "null_subject",
    "null_substitute_match_data",
    "substitute_subject",
    "callout_capture",
    "callout_data",
    "callout_error",
    "callout_extra",
    "callout_fail",
];

/// Subject modifiers this test models (match options, the substitute
/// controls, and ones that do not change a substitution's output).
const DATA_MODELLED: &[&str] = &[
    "replace",
    "global",
    "substitute_callout",
    "substitute_case_callout",
    "substitute_extended",
    "substitute_literal",
    "substitute_matched",
    "substitute_overflow_length",
    "substitute_replacement_only",
    "substitute_skip",
    "substitute_stop",
    "substitute_unknown_unset",
    "substitute_unset_empty",
    "anchored",
    "endanchored",
    "notbol",
    "noteol",
    "notempty",
    "notempty_atstart",
    "no_utf_check",
    "partial_hard",
    "partial_soft",
    "ph",
    "ps",
    "null_context",
    "zero_terminate",
    "offset",
    "offset_limit",
    "ovector",
    "mark",
    "aftertext",
    "allaftertext",
    "allcaptures",
    "allusedtext",
    "startchar",
    "copy_matched_subject",
    "no_jit",
];

const MATCH_BITS: &[(&str, u32)] = &[
    ("anchored", ANCHORED),
    ("endanchored", ENDANCHORED),
    ("notbol", NOTBOL),
    ("noteol", NOTEOL),
    ("notempty", NOTEMPTY),
    ("notempty_atstart", NOTEMPTY_ATSTART),
    ("no_utf_check", NO_UTF_CHECK),
    ("partial_hard", PARTIAL_HARD),
    ("partial_soft", PARTIAL_SOFT),
    ("ph", PARTIAL_HARD),
    ("ps", PARTIAL_SOFT),
];

const SUBSTITUTE_BITS: &[(&str, u32)] = &[
    ("global", SUBSTITUTE_GLOBAL),
    ("substitute_extended", SUBSTITUTE_EXTENDED),
    ("substitute_literal", SUBSTITUTE_LITERAL),
    ("substitute_matched", SUBSTITUTE_MATCHED),
    ("substitute_overflow_length", SUBSTITUTE_OVERFLOW_LENGTH),
    ("substitute_replacement_only", SUBSTITUTE_REPLACEMENT_ONLY),
    ("substitute_unknown_unset", SUBSTITUTE_UNKNOWN_UNSET),
    ("substitute_unset_empty", SUBSTITUTE_UNSET_EMPTY),
];

fn last<'m>(mods: &'m [&'m Modifier], name: &str) -> Option<&'m Modifier> {
    mods.iter().rev().find(|m| m.name == name).copied()
}

fn flag(mods: &[&Modifier], name: &str) -> bool {
    last(mods, name).is_some_and(|m| !m.off)
}

/// The compile options of a block, or `None` when it needs a modifier
/// this test does not model.
fn compile_options(block: &Block, mods: &[Modifier]) -> Option<CompileOptions> {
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
        }
    }
    if !newline_set && block.newline_default != 0 {
        co.newline = block.newline_default;
    }
    if block.forbid_utf && co.options & LITERAL == 0 {
        co.options |= NEVER_UTF | NEVER_UCP;
    }
    Some(co)
}

/// The pattern as pcre2test passes it to the library of `U`'s width:
/// UTF-8 decoded in UTF mode or with `utf8_input`, otherwise one unit a
/// byte.
fn pattern_units<U: CodeUnit>(pattern: &[u8], utf_input: bool, utf: bool) -> Option<Vec<U>> {
    if !utf_input || U::WIDTH == Width::W8 {
        return pattern
            .iter()
            .map(|&b| U::from_value(u32::from(b)))
            .collect();
    }
    let values = utf8_values(pattern)?;
    if utf && values.iter().any(|&c| c > 0x10_ffff) {
        return None;
    }
    encode(&values, utf)
}

/// One subject's substitution as pcre2test runs it: its output lines, or
/// `None` when the subject needs what this test does not model.
fn run_subject<U: CodeUnit>(
    re: &Regex<U>,
    utf: bool,
    line: &[U],
    mods: &[&Modifier],
) -> Option<Vec<Vec<u8>>> {
    let replace = last(mods, "replace")?.value.as_deref()?;
    if replace.contains('\u{fffd}') {
        return None;
    }
    let mut options = 0;
    let mut start = 0;
    let mut limits = MatchLimits::default();
    let mut pairs = re.capture_count() as usize + 1;
    for m in mods {
        if !DATA_MODELLED.contains(&m.name) {
            return None;
        }
    }
    for &(name, b) in MATCH_BITS.iter().chain(SUBSTITUTE_BITS) {
        if flag(mods, name) {
            options |= b;
        }
    }
    if let Some(m) = last(mods, "offset") {
        start = usize::try_from(m.number()?).ok()?;
    }
    if let Some(m) = last(mods, "offset_limit") {
        limits.offset_limit = usize::try_from(m.number()?).ok()?;
    }
    if let Some(m) = last(mods, "ovector") {
        pairs = usize::try_from(m.number()?).ok().filter(|&n| n > 0)?;
    }
    let number = |name: &str| last(mods, name).and_then(Modifier::number);
    let (skip, stop) = (number("substitute_skip"), number("substitute_stop"));

    // `[n]` at the start sets the output buffer size.
    let mut rep = replace.as_bytes();
    let mut size = 256;
    if let Some(rest) = rep.strip_prefix(b"[") {
        let digits = rest.iter().take_while(|b| b.is_ascii_digit()).count();
        if rest.get(digits) != Some(&b']') {
            return None;
        }
        size = std::str::from_utf8(&rest[..digits]).ok()?.parse().ok()?;
        if size > 256 {
            return None;
        }
        rep = &rest[digits + 1..];
    }
    let mut replacement = replacement_units::<U>(rep, utf)?;
    // zero_terminate passes both strings as PCRE2_ZERO_TERMINATED.
    let mut line = line;
    if flag(mods, "zero_terminate") {
        let nul = |s: &[U]| s.iter().position(|u| u.value() == 0).unwrap_or(s.len());
        replacement.truncate(nul(&replacement));
        line = &line[..nul(line)];
    }
    // null_context: no callouts, no limits.
    let context = !flag(mods, "null_context");

    let mut lines: Vec<Vec<u8>> = Vec::new();
    let mut callout_lines: Vec<Vec<u8>> = Vec::new();
    let mut matcher = RegexMatcher::new(re, line, pairs);
    if context {
        matcher.limits = limits;
    }
    let mut existing = None;
    if options & SUBSTITUTE_MATCHED != 0 {
        let match_options = options & (MATCH_BITS.iter().fold(0, |a, &(_, b)| a | b));
        // A failed match is the substitution's error (after its option
        // checks), as the C layer's check of the match data.
        existing = Some(matcher.run(start, match_options));
    }

    let mut sub_callout = |b: &CalloutBlock<'_, U>| -> i32 {
        let mut l = format!(
            "{:2}({}) Old {} {} \"",
            b.subscount, b.oveccount, b.ovector[0], b.ovector[1]
        )
        .into_bytes();
        pchars(&b.input[b.ovector[0]..b.ovector[1]], utf, &mut l);
        l.extend(format!("\" New {} {} \"", b.output_offsets[0], b.output_offsets[1]).bytes());
        pchars(
            &b.output[b.output_offsets[0]..b.output_offsets[1]],
            utf,
            &mut l,
        );
        let n = u64::from(b.subscount);
        let rc = if stop == Some(n) {
            l.extend_from_slice(b" STOPPED");
            -1
        } else if skip == Some(n) {
            l.extend_from_slice(b" SKIPPED");
            1
        } else {
            0
        };
        l.push(b'"');
        callout_lines.push(l);
        rc
    };
    let mut case_fn = case_callout::<U>;
    let mut callouts = Callouts::default();
    // pcre2test sets the callout for substitute_skip and _stop too.
    let skip_or_stop = skip.is_some_and(|n| n != 0) || stop.is_some_and(|n| n != 0);
    if context && (flag(mods, "substitute_callout") || skip_or_stop) {
        callouts.substitute = Some(&mut sub_callout);
    }
    if context && flag(mods, "substitute_case_callout") {
        callouts.case = Some(&mut case_fn);
    }
    let nul = U::from_value(0).expect("zero");
    let mut buffer = vec![nul; size];
    let req = Request {
        subject: line,
        start_offset: start,
        options,
        replacement: &replacement,
        existing,
    };
    let r: Substituted = substitute(re, &req, &mut buffer, &mut matcher, &mut callouts);
    lines.extend(callout_lines);

    let mut l = Vec::new();
    if r.rc < 0 {
        l.extend(format!("Failed: error {}", r.rc).bytes());
        let at = r.rc != codes::ERROR_NOMEMORY && r.length != UNSET;
        if at {
            l.extend(format!(" at offset {} in replacement", r.length).bytes());
        }
        l.extend(format!(": {}", error_text(r.rc, U::WIDTH)).bytes());
        if r.rc == codes::ERROR_NOMEMORY && options & SUBSTITUTE_OVERFLOW_LENGTH != 0 {
            l.extend(format!(": {} code units are needed", r.length).bytes());
        }
        lines.push(l);
        if at {
            let mut here = b"        here: ".to_vec();
            if r.length > 0 {
                ptrunc(&replacement, r.length, true, utf, &mut here);
                here.push(b' ');
            }
            here.extend_from_slice(b"|<--|");
            if r.length < replacement.len() {
                here.push(b' ');
                ptrunc(&replacement, r.length, false, utf, &mut here);
            }
            lines.push(here);
        }
    } else {
        l.extend(format!("{:2}: ", r.rc).bytes());
        pchars(&buffer[..r.length], utf, &mut l);
        lines.push(l);
    }
    Some(lines)
}

/// The results of one test file at one width.
#[derive(Default)]
struct Tally {
    compared: usize,
    skipped: usize,
    failures: Vec<String>,
}

/// Runs every substitution of `tf` that this test models at `U`'s width
/// and compares its output lines with the expected ones.
fn check_file<U: CodeUnit>(tf: &TestFile) -> Tally {
    assert!(tf.errors.is_empty(), "{}: {:?}", tf.name, tf.errors);
    let mut tally = Tally::default();
    for block in &tf.blocks {
        let (Ok(pattern), Ok(pmods), CompileExpect::Compiled) =
            (&block.pattern, &block.modifiers, &block.compile)
        else {
            continue;
        };
        let wants_replace = |mods: &[Modifier]| mods.iter().any(|m| m.name == "replace");
        let any_replace = wants_replace(pmods)
            || block.subjects.iter().any(|s| {
                wants_replace(&s.defaults)
                    || s.parsed.as_ref().is_ok_and(|l| wants_replace(&l.modifiers))
            });
        if !any_replace {
            continue;
        }
        let at = format!("{}:{}", tf.name, block.line);
        let Some(co) = compile_options(block, pmods) else {
            tally.skipped += 1;
            continue;
        };
        let utf_mode = co.options & UTF != 0;
        let utf8_input = pmods.iter().any(|m| m.name == "utf8_input" && !m.off);
        let Some(units) = pattern_units::<U>(pattern, utf_mode || utf8_input, utf_mode) else {
            tally.skipped += 1;
            continue;
        };
        let re = match Regex::<U>::new(&units, &co) {
            Ok(re) => re,
            Err(e) => {
                tally
                    .failures
                    .push(format!("{at}: upstream compiles it, cg-pcre2 gives {e:?}"));
                continue;
            }
        };
        // Callouts in the pattern print; this test does not model them.
        if !re.callouts().is_empty() {
            tally.skipped += 1;
            continue;
        }
        let utf = re.info().all_options & UTF != 0;
        for subject in &block.subjects {
            let Ok(parsed) = &subject.parsed else {
                continue;
            };
            let mods: Vec<&Modifier> = pmods
                .iter()
                .filter(|m| {
                    m.name == "replace" || m.name == "global" || m.name.starts_with("substitute_")
                })
                .chain(&subject.defaults)
                .chain(&parsed.modifiers)
                .collect();
            if last(&mods, "replace").is_none() {
                continue;
            }
            if subject.expected.iter().any(|l| l.starts_with(b"** ")) {
                tally.skipped += 1;
                continue;
            }
            let Some(line) = subject_units::<U>(&parsed.pieces, utf) else {
                tally.skipped += 1;
                continue;
            };
            let Some(got) = run_subject(&re, utf, &line, &mods) else {
                tally.skipped += 1;
                continue;
            };
            tally.compared += 1;
            if got != subject.expected {
                let show = |v: &[Vec<u8>]| -> Vec<String> {
                    v.iter()
                        .map(|l| String::from_utf8_lossy(l).into_owned())
                        .collect()
                };
                tally.failures.push(format!(
                    "{at} subject line {}\n  want {:?}\n  got  {:?}",
                    subject.line,
                    show(&subject.expected),
                    show(&got)
                ));
            }
        }
    }
    tally
}

fn check<U: CodeUnit>() {
    let mut files = Vec::new();
    for (n, min) in [(2, 600), (5, 13)] {
        files.push((load(n).expect("testdata"), min));
    }
    check_files::<U>(&files);
}

fn check_files<U: CodeUnit>(files: &[(TestFile, usize)]) {
    let mut failures = Vec::new();
    for (tf, min) in files {
        let t = check_file::<U>(tf);
        println!(
            "{} at {:?}: {} substitutions compared, {} skipped, {} differ",
            tf.name,
            U::WIDTH,
            t.compared,
            t.skipped,
            t.failures.len()
        );
        assert!(
            t.compared >= *min,
            "{}: only {} compared",
            tf.name,
            t.compared
        );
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
fn substitute_blocks_8() {
    check::<u8>();
}

#[test]
fn substitute_blocks_16() {
    check::<u16>();
}

#[test]
fn substitute_blocks_32() {
    check::<u32>();
}

// ---- The width rules, against pcre2test -8, -16 and -32 ----

/// Substitutions for the per-width rules the upstream files do not reach,
/// in pcre2test's input format.
const WIDTH_RULES: &str = r#"# Limits of \x{}, \o{} and octal escapes per width, and their error offsets.

/(.)/substitute_extended
    a\=replace=\x{ff}
    a\=replace=\x{ffff}
    a\=replace=\x{10000}
    a\=replace=\o{177777}
    a\=replace=\o{200000}
    a\=replace=\400
    a\=replace=\x{ffffffff}
    a\=replace=\x{100000000}
    a\=replace=\o{37777777777}
    a\=replace=\o{40000000000}
    a\=replace=\x{  fffff  }

/(.)/substitute_extended,utf
    a\=replace=\x{10ffff}
    a\=replace=\x{110000}
    a\=replace=\x{d800}
    a\=replace=\o{4200000}
    a\=replace=\N{U+10000}
    a\=replace=\N{U+110000}
    a\=replace=\777
    a\=replace=\cŁ

/(.)/substitute_extended,utf,allow_surrogate_escapes
    a\=replace=<\x{d800}>

# Case forcing above 0xffff, and non-UTF UCP results per width.

/(.)(.)/substitute_extended,utf
    \x{10428}x\=replace=\U$1|\u$1|\l$1|$2
    \x{10400}x\=replace=\L$1\E|\l\U$1$2|\u\L$1$2
    \x{10428}\x{10429}\=replace=\U$1$2

/(.)/substitute_extended,ucp
    \x{b5}\x{ff}\=global,replace=\U$1
    \x{10428}\=replace=\U$1

/(.)(.)/substitute_extended,utf,substitute_case_callout
    \x{10428}x\=replace=\u$1$2
    \x{10428}a\=replace=\l\U$1$2
    \x{10428}o\=replace=\U$1$2

# Callout offsets and overflow lengths in code units.

/(.)/g,utf,substitute_callout,replace=<$1>
    \x{10428}a\x{10428}

/b/utf
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,replace=[0]<\x{10400}>
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,replace=[12]<\x{10400}>
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,substitute_extended,replace=[12]<\x{10400}>
    a\x{10428}bc\x{10428}bd\=global,substitute_extended,replace=[11]<\x{10400}>
    a\x{10428}bc\x{10428}bd\=global,substitute_extended,replace=<\x{10400}>

# Stepping over a whole character after an error, and UTF-16 names.

/(?<=\K\x{10428})/g,utf,allow_lookaround_bsk,replace=-
    \x{10428}\x{10428}

/(.)/substitute_extended,utf
    a\=replace=\x{41𐐨}
    a\=replace=\c𐐨x
    a\=replace=\o{7𐐨}

/(?<n𐐨>a)/utf
    a\=replace=<${n𐐨}>
    a\=replace=<$n𐐨>
    a\=replace=<${n𐐨𐐨}>
"#;

/// `pcre2test -8` (PCRE2 10.49) on [`WIDTH_RULES`].
const WIDTH_RULES_OUT_8: &str = r#"PCRE2 version 10.49 2026-09-28 (8-bit)
# Limits of \x{}, \o{} and octal escapes per width, and their error offsets.

/(.)/substitute_extended
    a\=replace=\x{ff}
 1: \xff
    a\=replace=\x{ffff}
Failed: error -57 at offset 7 in replacement: bad escape sequence in replacement string
        here: \x{ffff |<--| }
    a\=replace=\x{10000}
Failed: error -57 at offset 8 in replacement: bad escape sequence in replacement string
        here: \x{10000 |<--| }
    a\=replace=\o{177777}
Failed: error -57 at offset 9 in replacement: bad escape sequence in replacement string
        here: \o{177777 |<--| }
    a\=replace=\o{200000}
Failed: error -57 at offset 9 in replacement: bad escape sequence in replacement string
        here: \o{200000 |<--| }
    a\=replace=\400
Failed: error -57 at offset 4 in replacement: bad escape sequence in replacement string
        here: \400 |<--|
    a\=replace=\x{ffffffff}
Failed: error -57 at offset 11 in replacement: bad escape sequence in replacement string
        here: ...x{ffffffff |<--| }
    a\=replace=\x{100000000}
Failed: error -57 at offset 12 in replacement: bad escape sequence in replacement string
        here: ...{100000000 |<--| }
    a\=replace=\o{37777777777}
Failed: error -57 at offset 14 in replacement: bad escape sequence in replacement string
        here: ...7777777777 |<--| }
    a\=replace=\o{40000000000}
Failed: error -57 at offset 14 in replacement: bad escape sequence in replacement string
        here: ...0000000000 |<--| }
    a\=replace=\x{  fffff  }
Failed: error -57 at offset 10 in replacement: bad escape sequence in replacement string
        here: \x{  fffff |<--|   }

/(.)/substitute_extended,utf
    a\=replace=\x{10ffff}
 1: \x{10ffff}
    a\=replace=\x{110000}
Failed: error -57 at offset 9 in replacement: bad escape sequence in replacement string
        here: \x{110000 |<--| }
    a\=replace=\x{d800}
Failed: error -57 at offset 7 in replacement: bad escape sequence in replacement string
        here: \x{d800 |<--| }
    a\=replace=\o{4200000}
Failed: error -57 at offset 10 in replacement: bad escape sequence in replacement string
        here: \o{4200000 |<--| }
    a\=replace=\N{U+10000}
 1: \x{10000}
    a\=replace=\N{U+110000}
Failed: error -57 at offset 11 in replacement: bad escape sequence in replacement string
        here: ...N{U+110000 |<--| }
    a\=replace=\777
 1: \x{1ff}
    a\=replace=\cŁ
Failed: error -57 at offset 4 in replacement: bad escape sequence in replacement string
        here: \cŁ |<--|

/(.)/substitute_extended,utf,allow_surrogate_escapes
    a\=replace=<\x{d800}>
 1: <\x{d800}>

# Case forcing above 0xffff, and non-UTF UCP results per width.

/(.)(.)/substitute_extended,utf
    \x{10428}x\=replace=\U$1|\u$1|\l$1|$2
 1: \x{10400}|\x{10400}|\x{10428}|x
    \x{10400}x\=replace=\L$1\E|\l\U$1$2|\u\L$1$2
 1: \x{10428}|\x{10428}X|\x{10400}x
    \x{10428}\x{10429}\=replace=\U$1$2
 1: \x{10400}\x{10401}

/(.)/substitute_extended,ucp
    \x{b5}\x{ff}\=global,replace=\U$1
 2: \xbcx
    \x{10428}\=replace=\U$1
** Character \x{10428} is greater than 255 and UTF-8 mode is not enabled.
** Truncation will probably give the wrong result.
 1: (

/(.)(.)/substitute_extended,utf,substitute_case_callout
    \x{10428}x\=replace=\u$1$2
 1: \x{10428}x
    \x{10428}a\=replace=\l\U$1$2
 1: \x{10428}B
    \x{10428}o\=replace=\U$1$2
 1: \x{10428}OO

# Callout offsets and overflow lengths in code units.

/(.)/g,utf,substitute_callout,replace=<$1>
    \x{10428}a\x{10428}
 1(2) Old 0 4 "\x{10428}" New 0 6 "<\x{10428}>"
 2(2) Old 4 5 "a" New 6 9 "<a>"
 3(2) Old 5 9 "\x{10428}" New 9 15 "<\x{10428}>"
 3: <\x{10428}><a><\x{10428}>

/b/utf
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,replace=[0]<\x{10400}>
Failed: error -48: no more memory: 34 code units are needed
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,replace=[12]<\x{10400}>
Failed: error -48: no more memory: 34 code units are needed
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,substitute_extended,replace=[12]<\x{10400}>
Failed: error -48: no more memory: 24 code units are needed
    a\x{10428}bc\x{10428}bd\=global,substitute_extended,replace=[11]<\x{10400}>
Failed: error -48: no more memory
    a\x{10428}bc\x{10428}bd\=global,substitute_extended,replace=<\x{10400}>
 2: a\x{10428}<\x{10400}>c\x{10428}<\x{10400}>d

# Stepping over a whole character after an error, and UTF-16 names.

/(?<=\K\x{10428})/g,utf,allow_lookaround_bsk,replace=-
    \x{10428}\x{10428}
Failed: error -60: match with end before start or start moved backwards is not supported

/(.)/substitute_extended,utf
    a\=replace=\x{41𐐨}
Failed: error -57 at offset 9 in replacement: bad escape sequence in replacement string
        here: \x{41𐐨 |<--| }
    a\=replace=\c𐐨x
Failed: error -57 at offset 6 in replacement: bad escape sequence in replacement string
        here: \c𐐨 |<--| x
    a\=replace=\o{7𐐨}
Failed: error -57 at offset 8 in replacement: bad escape sequence in replacement string
        here: \o{7𐐨 |<--| }

/(?<n𐐨>a)/utf
    a\=replace=<${n𐐨}>
 1: <a>
    a\=replace=<$n𐐨>
 1: <a>
    a\=replace=<${n𐐨𐐨}>
Failed: error -49 at offset 13 in replacement: unknown substring
        here: <${n𐐨𐐨} |<--| >
"#;

/// `pcre2test -16` (PCRE2 10.49) on [`WIDTH_RULES`].
const WIDTH_RULES_OUT_16: &str = r#"PCRE2 version 10.49 2026-09-28 (16-bit)
# Limits of \x{}, \o{} and octal escapes per width, and their error offsets.

/(.)/substitute_extended
    a\=replace=\x{ff}
 1: \xff
    a\=replace=\x{ffff}
 1: \x{ffff}
    a\=replace=\x{10000}
Failed: error -57 at offset 8 in replacement: bad escape sequence in replacement string
        here: \x{10000 |<--| }
    a\=replace=\o{177777}
 1: \x{ffff}
    a\=replace=\o{200000}
Failed: error -57 at offset 9 in replacement: bad escape sequence in replacement string
        here: \o{200000 |<--| }
    a\=replace=\400
 1: \x{100}
    a\=replace=\x{ffffffff}
Failed: error -57 at offset 11 in replacement: bad escape sequence in replacement string
        here: ...x{ffffffff |<--| }
    a\=replace=\x{100000000}
Failed: error -57 at offset 12 in replacement: bad escape sequence in replacement string
        here: ...{100000000 |<--| }
    a\=replace=\o{37777777777}
Failed: error -57 at offset 14 in replacement: bad escape sequence in replacement string
        here: ...7777777777 |<--| }
    a\=replace=\o{40000000000}
Failed: error -57 at offset 14 in replacement: bad escape sequence in replacement string
        here: ...0000000000 |<--| }
    a\=replace=\x{  fffff  }
Failed: error -57 at offset 12 in replacement: bad escape sequence in replacement string
        here: ...{  fffff   |<--| }

/(.)/substitute_extended,utf
    a\=replace=\x{10ffff}
 1: \x{10ffff}
    a\=replace=\x{110000}
Failed: error -57 at offset 9 in replacement: bad escape sequence in replacement string
        here: \x{110000 |<--| }
    a\=replace=\x{d800}
Failed: error -57 at offset 7 in replacement: bad escape sequence in replacement string
        here: \x{d800 |<--| }
    a\=replace=\o{4200000}
Failed: error -57 at offset 10 in replacement: bad escape sequence in replacement string
        here: \o{4200000 |<--| }
    a\=replace=\N{U+10000}
 1: \x{10000}
    a\=replace=\N{U+110000}
Failed: error -57 at offset 11 in replacement: bad escape sequence in replacement string
        here: ...N{U+110000 |<--| }
    a\=replace=\777
 1: \x{1ff}
    a\=replace=\cŁ
Failed: error -57 at offset 3 in replacement: bad escape sequence in replacement string
        here: \cŁ |<--|

/(.)/substitute_extended,utf,allow_surrogate_escapes
Failed: error 191 at offset 0: PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES is not allowed in UTF-16 mode
    a\=replace=<\x{d800}>

# Case forcing above 0xffff, and non-UTF UCP results per width.

/(.)(.)/substitute_extended,utf
    \x{10428}x\=replace=\U$1|\u$1|\l$1|$2
 1: \x{10400}|\x{10400}|\x{10428}|x
    \x{10400}x\=replace=\L$1\E|\l\U$1$2|\u\L$1$2
 1: \x{10428}|\x{10428}X|\x{10400}x
    \x{10428}\x{10429}\=replace=\U$1$2
 1: \x{10400}\x{10401}

/(.)/substitute_extended,ucp
    \x{b5}\x{ff}\=global,replace=\U$1
 2: \x{3bc}\x{178}
    \x{10428}\=replace=\U$1
** Character \x{10428} is greater than 0xffff and UTF-16 mode is not enabled.
** Truncation will probably give the wrong result.
 1: \x{428}

/(.)(.)/substitute_extended,utf,substitute_case_callout
    \x{10428}x\=replace=\u$1$2
 1: \x{10428}x
    \x{10428}a\=replace=\l\U$1$2
 1: \x{10428}B
    \x{10428}o\=replace=\U$1$2
 1: \x{10428}OO

# Callout offsets and overflow lengths in code units.

/(.)/g,utf,substitute_callout,replace=<$1>
    \x{10428}a\x{10428}
 1(2) Old 0 2 "\x{10428}" New 0 4 "<\x{10428}>"
 2(2) Old 2 3 "a" New 4 7 "<a>"
 3(2) Old 3 5 "\x{10428}" New 7 11 "<\x{10428}>"
 3: <\x{10428}><a><\x{10428}>

/b/utf
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,replace=[0]<\x{10400}>
Failed: error -48: no more memory: 30 code units are needed
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,replace=[12]<\x{10400}>
Failed: error -48: no more memory: 30 code units are needed
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,substitute_extended,replace=[12]<\x{10400}>
Failed: error -48: no more memory: 16 code units are needed
    a\x{10428}bc\x{10428}bd\=global,substitute_extended,replace=[11]<\x{10400}>
Failed: error -48: no more memory
    a\x{10428}bc\x{10428}bd\=global,substitute_extended,replace=<\x{10400}>
 2: a\x{10428}<\x{10400}>c\x{10428}<\x{10400}>d

# Stepping over a whole character after an error, and UTF-16 names.

/(?<=\K\x{10428})/g,utf,allow_lookaround_bsk,replace=-
    \x{10428}\x{10428}
Failed: error -60: match with end before start or start moved backwards is not supported

/(.)/substitute_extended,utf
    a\=replace=\x{41𐐨}
Failed: error -57 at offset 7 in replacement: bad escape sequence in replacement string
        here: \x{41𐐨 |<--| }
    a\=replace=\c𐐨x
Failed: error -57 at offset 4 in replacement: bad escape sequence in replacement string
        here: \c𐐨 |<--| x
    a\=replace=\o{7𐐨}
Failed: error -57 at offset 6 in replacement: bad escape sequence in replacement string
        here: \o{7𐐨 |<--| }

/(?<n𐐨>a)/utf
    a\=replace=<${n𐐨}>
 1: <a>
    a\=replace=<$n𐐨>
 1: <a>
    a\=replace=<${n𐐨𐐨}>
Failed: error -49 at offset 9 in replacement: unknown substring
        here: <${n𐐨𐐨} |<--| >
"#;

/// `pcre2test -32` (PCRE2 10.49) on [`WIDTH_RULES`].
const WIDTH_RULES_OUT_32: &str = r#"PCRE2 version 10.49 2026-09-28 (32-bit)
# Limits of \x{}, \o{} and octal escapes per width, and their error offsets.

/(.)/substitute_extended
    a\=replace=\x{ff}
 1: \xff
    a\=replace=\x{ffff}
 1: \x{ffff}
    a\=replace=\x{10000}
 1: \x{10000}
    a\=replace=\o{177777}
 1: \x{ffff}
    a\=replace=\o{200000}
 1: \x{10000}
    a\=replace=\400
 1: \x{100}
    a\=replace=\x{ffffffff}
 1: \x{ffffffff}
    a\=replace=\x{100000000}
Failed: error -57 at offset 12 in replacement: bad escape sequence in replacement string
        here: ...{100000000 |<--| }
    a\=replace=\o{37777777777}
 1: \x{ffffffff}
    a\=replace=\o{40000000000}
Failed: error -57 at offset 14 in replacement: bad escape sequence in replacement string
        here: ...0000000000 |<--| }
    a\=replace=\x{  fffff  }
 1: \x{fffff}

/(.)/substitute_extended,utf
    a\=replace=\x{10ffff}
 1: \x{10ffff}
    a\=replace=\x{110000}
Failed: error -57 at offset 9 in replacement: bad escape sequence in replacement string
        here: \x{110000 |<--| }
    a\=replace=\x{d800}
Failed: error -57 at offset 7 in replacement: bad escape sequence in replacement string
        here: \x{d800 |<--| }
    a\=replace=\o{4200000}
Failed: error -57 at offset 10 in replacement: bad escape sequence in replacement string
        here: \o{4200000 |<--| }
    a\=replace=\N{U+10000}
 1: \x{10000}
    a\=replace=\N{U+110000}
Failed: error -57 at offset 11 in replacement: bad escape sequence in replacement string
        here: ...N{U+110000 |<--| }
    a\=replace=\777
 1: \x{1ff}
    a\=replace=\cŁ
Failed: error -57 at offset 3 in replacement: bad escape sequence in replacement string
        here: \cŁ |<--|

/(.)/substitute_extended,utf,allow_surrogate_escapes
    a\=replace=<\x{d800}>
 1: <\x{d800}>

# Case forcing above 0xffff, and non-UTF UCP results per width.

/(.)(.)/substitute_extended,utf
    \x{10428}x\=replace=\U$1|\u$1|\l$1|$2
 1: \x{10400}|\x{10400}|\x{10428}|x
    \x{10400}x\=replace=\L$1\E|\l\U$1$2|\u\L$1$2
 1: \x{10428}|\x{10428}X|\x{10400}x
    \x{10428}\x{10429}\=replace=\U$1$2
 1: \x{10400}\x{10401}

/(.)/substitute_extended,ucp
    \x{b5}\x{ff}\=global,replace=\U$1
 2: \x{3bc}\x{178}
    \x{10428}\=replace=\U$1
 1: \x{10400}

/(.)(.)/substitute_extended,utf,substitute_case_callout
    \x{10428}x\=replace=\u$1$2
 1: \x{10428}x
    \x{10428}a\=replace=\l\U$1$2
 1: \x{10428}B
    \x{10428}o\=replace=\U$1$2
 1: \x{10428}OO

# Callout offsets and overflow lengths in code units.

/(.)/g,utf,substitute_callout,replace=<$1>
    \x{10428}a\x{10428}
 1(2) Old 0 1 "\x{10428}" New 0 3 "<\x{10428}>"
 2(2) Old 1 2 "a" New 3 6 "<a>"
 3(2) Old 2 3 "\x{10428}" New 6 9 "<\x{10428}>"
 3: <\x{10428}><a><\x{10428}>

/b/utf
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,replace=[0]<\x{10400}>
Failed: error -48: no more memory: 28 code units are needed
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,replace=[12]<\x{10400}>
Failed: error -48: no more memory: 28 code units are needed
    a\x{10428}bc\x{10428}bd\=global,substitute_overflow_length,substitute_extended,replace=[12]<\x{10400}>
 2: a\x{10428}<\x{10400}>c\x{10428}<\x{10400}>d
    a\x{10428}bc\x{10428}bd\=global,substitute_extended,replace=[11]<\x{10400}>
Failed: error -48: no more memory
    a\x{10428}bc\x{10428}bd\=global,substitute_extended,replace=<\x{10400}>
 2: a\x{10428}<\x{10400}>c\x{10428}<\x{10400}>d

# Stepping over a whole character after an error, and UTF-16 names.

/(?<=\K\x{10428})/g,utf,allow_lookaround_bsk,replace=-
    \x{10428}\x{10428}
Failed: error -60: match with end before start or start moved backwards is not supported

/(.)/substitute_extended,utf
    a\=replace=\x{41𐐨}
Failed: error -57 at offset 6 in replacement: bad escape sequence in replacement string
        here: \x{41𐐨 |<--| }
    a\=replace=\c𐐨x
Failed: error -57 at offset 3 in replacement: bad escape sequence in replacement string
        here: \c𐐨 |<--| x
    a\=replace=\o{7𐐨}
Failed: error -57 at offset 5 in replacement: bad escape sequence in replacement string
        here: \o{7𐐨 |<--| }

/(?<n𐐨>a)/utf
    a\=replace=<${n𐐨}>
 1: <a>
    a\=replace=<$n𐐨>
 1: <a>
    a\=replace=<${n𐐨𐐨}>
Failed: error -49 at offset 7 in replacement: unknown substring
        here: <${n𐐨𐐨} |<--| >
"#;

fn check_width_rules<U: CodeUnit>(output: &str) {
    let tf = parse("width_rules", WIDTH_RULES.as_bytes(), output.as_bytes());
    check_files::<U>(&[(tf, 38)]);
}

// Negative: \x{} and \o{} above the width's largest unit, and octal
// escapes above 0xff in the 8-bit library, are PCRE2_ERROR_BADREPESCAPE
// at upstream's offset.
#[test]
fn width_rules_8() {
    check_width_rules::<u8>(WIDTH_RULES_OUT_8);
}

#[test]
fn width_rules_16() {
    check_width_rules::<u16>(WIDTH_RULES_OUT_16);
}

#[test]
fn width_rules_32() {
    check_width_rules::<u32>(WIDTH_RULES_OUT_32);
}

// ---- Buffers, invalid UTF and the callouts' units ----

/// Compiles an ASCII (or, in UTF mode, UTF-8) pattern at `U`'s width.
fn compile<U: CodeUnit>(pattern: &str, options: u32) -> Regex<U> {
    let utf = options & UTF != 0;
    Regex::new(
        &units::<U>(pattern, utf),
        &CompileOptions::with_options(options),
    )
    .unwrap_or_else(|e| panic!("{pattern:?} at {:?}: {e:?}", U::WIDTH))
}

/// Substitutes into a buffer of `size` units followed by sentinels, which
/// must survive; returns the result and the output.
fn run_sized<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[U],
    options: u32,
    replacement: &[U],
    size: usize,
    callouts: &mut Callouts<'_, U>,
) -> (Substituted, Vec<U>) {
    let sentinel = U::from_value(0x5a).expect("fits");
    let mut storage = vec![sentinel; size + 16];
    let pairs = re.capture_count() as usize + 1;
    let mut m = RegexMatcher::new(re, subject, pairs);
    let req = Request {
        subject,
        start_offset: 0,
        options,
        replacement,
        existing: None,
    };
    let r = substitute(re, &req, &mut storage[..size], &mut m, callouts);
    assert!(
        storage[size..].iter().all(|&u| u == sentinel),
        "{:?}: wrote past a buffer of {size}",
        U::WIDTH
    );
    let out = if r.rc >= 0 {
        assert_eq!(storage[r.length].value(), 0, "no NUL");
        storage[..r.length].to_vec()
    } else {
        Vec::new()
    };
    (r, out)
}

// Negative: every buffer shorter than the result is PCRE2_ERROR_NOMEMORY,
// with the exact length in code units under OVERFLOW_LENGTH and
// PCRE2_UNSET without, and nothing is written past it. Surrogate pairs
// and case forcing above 0xffff make the lengths differ per width.
fn every_short_buffer<U: CodeUnit>() {
    let re = compile::<U>("b", UTF);
    let subject = units::<U>("a\u{10428}bc\u{10428}bd", true);
    for (rep, want) in [
        ("<\u{10400}>", "a\u{10428}<\u{10400}>c\u{10428}<\u{10400}>d"),
        (
            r"\U<$`>",
            "a\u{10428}<A\u{10400}>c\u{10428}<A\u{10400}BC\u{10400}>d",
        ),
        (
            r"\u\L$`",
            "a\u{10428}A\u{10428}c\u{10428}A\u{10428}bc\u{10428}d",
        ),
    ] {
        let rep = units::<U>(rep, true);
        let want = units::<U>(want, true);
        let opts = SUBSTITUTE_GLOBAL | SUBSTITUTE_EXTENDED;
        let needed = want.len() + 1;
        let (r, out) = run_sized(&re, &subject, opts, &rep, needed, &mut Callouts::default());
        assert_eq!((r.rc, &out), (2, &want), "{:?}", U::WIDTH);
        for size in 0..needed {
            let o = opts | SUBSTITUTE_OVERFLOW_LENGTH;
            let (r, _) = run_sized(&re, &subject, o, &rep, size, &mut Callouts::default());
            assert_eq!(
                (r.rc, r.length),
                (codes::ERROR_NOMEMORY, needed),
                "size {size}"
            );
            let (r, _) = run_sized(&re, &subject, opts, &rep, size, &mut Callouts::default());
            assert_eq!(
                (r.rc, r.length),
                (codes::ERROR_NOMEMORY, UNSET),
                "size {size}"
            );
        }
    }
}

#[test]
fn every_short_buffer_16() {
    every_short_buffer::<u16>();
}

#[test]
fn every_short_buffer_32() {
    every_short_buffer::<u32>();
}

// Negative: an invalid UTF-16 or UTF-32 replacement is refused before any
// matching, with upstream's code and offset, and nothing is written.
#[test]
fn invalid_utf_replacements() {
    fn refused<U: CodeUnit>(rep: &[u32], code: i32, offset: usize) {
        let re = compile::<U>("a", UTF);
        let subject = units::<U>("a", true);
        let rep: Vec<U> = rep
            .iter()
            .map(|&v| U::from_value(v).expect("fits"))
            .collect();
        let (r, _) = run_sized(&re, &subject, 0, &rep, 16, &mut Callouts::default());
        assert_eq!(
            (r.rc, r.length, r.utf_error_offset),
            (code, UNSET, Some(offset)),
            "{:?} {rep:x?}",
            U::WIDTH
        );
        // PCRE2_NO_UTF_CHECK skips the check; the result is still bounded.
        let (r, _) = run_sized(
            &re,
            &subject,
            NO_UTF_CHECK,
            &rep,
            16,
            &mut Callouts::default(),
        );
        assert_eq!(r.rc, 1);
    }
    refused::<u16>(&[0x78, 0xd800], codes::ERROR_UTF16_ERR1, 1);
    refused::<u16>(&[0xd800, 0x41], codes::ERROR_UTF16_ERR2, 0);
    refused::<u16>(&[0x78, 0x79, 0xdc00], codes::ERROR_UTF16_ERR3, 2);
    refused::<u32>(&[0xd800], codes::ERROR_UTF32_ERR1, 0);
    refused::<u32>(&[0x78, 0x11_0000], codes::ERROR_UTF32_ERR2, 1);
}

// The one-character step after a non-advancing match (`pcre2_next_match`)
// keeps a UTF-16 surrogate pair whole, and steps one unit outside UTF
// mode; CRLF is one step when the newline convention includes it.
#[test]
fn bumpalong_steps_whole_characters() {
    let s16 = units::<u16>("\u{10428}\u{10428}\r\n", true);
    assert_eq!(bumpalong(&s16, 0, 2, true), 2);
    assert_eq!(bumpalong(&s16, 0, 2, false), 1);
    assert_eq!(bumpalong(&s16, 4, 3, true), 6);
    assert_eq!(bumpalong(&s16, 4, 2, true), 5);
    // Negative: a lone high surrogate at the end is one unit, never past.
    assert_eq!(bumpalong(&[0xd801u16], 0, 2, true), 1);
    let s32 = units::<u32>("\u{10428}\u{10428}", true);
    assert_eq!(bumpalong(&s32, 0, 2, true), 1);
}

// The case callout sees UTF-16 units, with a surrogate pair kept whole
// when one character is copied out (`\u`, and `\l` before `\U`).
#[test]
fn case_callout_sees_whole_surrogate_pairs() {
    let re = compile::<u16>("(.)(.)", UTF);
    let subject = units::<u16>("\u{10428}x", true);
    let mut seen: Vec<(Vec<u16>, i32)> = Vec::new();
    let mut f = |buf: &mut [u16], input: CaseInput<'_, u16>, out: Range<usize>, to_case: i32| {
        let src = match input {
            CaseInput::InPlace { start, len } => buf[start..start + len].to_vec(),
            CaseInput::Copy(s) => s.to_vec(),
        };
        seen.push((src.clone(), to_case));
        // Upper-cases ASCII and maps U+10428 to U+10400.
        let mut result = Vec::new();
        let mut i = 0;
        while i < src.len() {
            if to_case != CASE_LOWER && src[i..].starts_with(&[0xd801, 0xdc28]) {
                result.extend([0xd801, 0xdc00]);
                i += 2;
                continue;
            }
            let c = src[i];
            result.push(if to_case == CASE_UPPER && (0x61..=0x7a).contains(&c) {
                c - 0x20
            } else {
                c
            });
            i += 1;
        }
        if result.len() <= out.len() {
            buf[out.start..out.start + result.len()].copy_from_slice(&result);
        }
        result.len()
    };
    let mut callouts = Callouts {
        substitute: None,
        case: Some(&mut f),
    };
    let rep = units::<u16>(r"\u$1$2|\l\U$1$2", true);
    let (r, out) = run_sized(&re, &subject, SUBSTITUTE_EXTENDED, &rep, 32, &mut callouts);
    assert_eq!(r.rc, 1);
    assert_eq!(out, units::<u16>("\u{10400}x|\u{10428}X", true));
    assert_eq!(seen[0], (vec![0xd801, 0xdc28], CASE_TITLE_FIRST));
    assert_eq!(seen[1], (vec![0xd801, 0xdc28], CASE_LOWER));
    assert_eq!(seen[2], (vec![0x78], CASE_UPPER));
}

// Case forcing of invalid UTF under PCRE2_MATCH_INVALID_UTF (#411,
// ABI-025) reads a lead unit's followers where they stay inside the
// copied text. The positive cases' expected outputs are libpcre2 10.49's.
#[test]
fn invalid_utf_case_forcing_reads_as_upstream() {
    fn run<U: CodeUnit>(
        pattern: &str,
        compile_options: u32,
        subject: &[u32],
        rep: &str,
        options: u32,
    ) -> Vec<u32> {
        let re = compile::<U>(pattern, MATCH_INVALID_UTF | compile_options);
        let subject: Vec<U> = subject
            .iter()
            .map(|&v| U::from_value(v).expect("fits"))
            .collect();
        let rep = units::<U>(rep, true);
        let (r, out) = run_sized(&re, &subject, options, &rep, 64, &mut Callouts::default());
        assert!(r.rc >= 1, "{:?} {pattern:?} {rep:?}: {}", U::WIDTH, r.rc);
        values(&out)
    }
    // `$\`` is everything before the final `x`, which the match drops.
    fn before_x<U: CodeUnit>(subject: &[u32], rep: &str) -> Vec<u32> {
        let mut s = subject.to_vec();
        s.push(0x78);
        run::<U>("x$", 0, &s, rep, SUBSTITUTE_EXTENDED)
    }
    // The issue's reproducer: D5 74 decodes as U+0574, lower-cased in
    // place to D5 B4 (cg-pcre2 used to convert D5 alone, C3 B5 74).
    let opts = SUBSTITUTE_GLOBAL
        | SUBSTITUTE_EXTENDED
        | SUBSTITUTE_UNKNOWN_UNSET
        | SUBSTITUTE_OVERFLOW_LENGTH;
    assert_eq!(
        run::<u8>("", ENDANCHORED, &[0xd5, 0x74], r"\L$`", opts),
        [0xd5, 0x74, 0xd5, 0xb4]
    );
    // An overlong C1 81 is U+0041, lower-cased to `a`.
    assert_eq!(before_x::<u8>(&[0xc1, 0x81], r"\L$`"), [0xc1, 0x81, 0x61]);
    // A surrogate ED A0 80 has no case and is written back as it was.
    assert_eq!(
        before_x::<u8>(&[0xed, 0xa0, 0x80], r"\U$`"),
        [0xed, 0xa0, 0x80, 0xed, 0xa0, 0x80]
    );
    // `\u`'s first character is the whole sequence too: U+0574 becomes
    // U+0544 (D5 84).
    assert_eq!(
        before_x::<u8>(&[0xd5, 0x74, 0x61], r"\u$`"),
        [0xd5, 0x74, 0x61, 0xd5, 0x84, 0x61]
    );
    // Five- and six-byte leads take four and five followers: F8 80 90 90
    // 80 and FC 80 80 90 90 80 are both U+10400, lower-cased to U+10428.
    assert_eq!(
        before_x::<u8>(&[0xf8, 0x80, 0x90, 0x90, 0x80], r"\L$`"),
        [0xf8, 0x80, 0x90, 0x90, 0x80, 0xf0, 0x90, 0x90, 0xa8]
    );
    assert_eq!(
        before_x::<u8>(&[0xfc, 0x80, 0x80, 0x90, 0x90, 0x80], r"\L$`"),
        [0xfc, 0x80, 0x80, 0x90, 0x90, 0x80, 0xf0, 0x90, 0x90, 0xa8]
    );
    // UTF-16: a high surrogate takes the next unit as its low half, so
    // D801 0028 is U+10428, upper-cased to U+10400.
    assert_eq!(
        before_x::<u16>(&[0xd801, 0x28], r"\U$`"),
        [0xd801, 0x28, 0xd801, 0xdc00]
    );
    // Negative (ABI-025): a value above 0x10ffff leaves the lead on its own
    // as well: F7 BF BF BF is U+00F7 then three U+00BF.
    assert_eq!(
        before_x::<u8>(&[0xf7, 0xbf, 0xbf, 0xbf], r"\U$`"),
        [
            0xf7, 0xbf, 0xbf, 0xbf, 0xc3, 0xb7, 0xc2, 0xbf, 0xc2, 0xbf, 0xc2, 0xbf
        ]
    );
}

// With a case callout, `\u`'s copied-out first character is the whole
// sequence on invalid UTF under PCRE2_MATCH_INVALID_UTF (#411, ABI-025),
// up to the six units of a six-byte lead.
#[test]
fn case_callout_first_character_of_invalid_utf() {
    fn first_seen<U: CodeUnit>(subject: &[u32]) -> (Vec<u32>, i32) {
        let re = compile::<U>("x$", MATCH_INVALID_UTF);
        let subject: Vec<U> = subject
            .iter()
            .map(|&v| U::from_value(v).expect("fits"))
            .collect();
        let mut seen: Vec<(Vec<u32>, i32)> = Vec::new();
        // Records its input and copies it out unchanged.
        let mut f = |buf: &mut [U], input: CaseInput<'_, U>, out: Range<usize>, to_case: i32| {
            let src: Vec<U> = match input {
                CaseInput::InPlace { start, len } => buf[start..start + len].to_vec(),
                CaseInput::Copy(s) => s.to_vec(),
            };
            seen.push((values(&src), to_case));
            if src.len() <= out.len() {
                buf[out.start..out.start + src.len()].copy_from_slice(&src);
            }
            src.len()
        };
        let mut callouts = Callouts {
            substitute: None,
            case: Some(&mut f),
        };
        let rep = units::<U>(r"\u$`", true);
        let (r, out) = run_sized(&re, &subject, SUBSTITUTE_EXTENDED, &rep, 64, &mut callouts);
        assert_eq!(r.rc, 1, "{:?} {subject:x?}", U::WIDTH);
        // The identity callout leaves `$\`` as it was.
        let text = &subject[..subject.len() - 1];
        assert_eq!(values(&out), [values(text), values(text)].concat());
        seen.into_iter().next().expect("a callout")
    }
    assert_eq!(
        first_seen::<u8>(&[0xd5, 0x74, 0x61, 0x78]),
        (vec![0xd5, 0x74], CASE_TITLE_FIRST)
    );
    assert_eq!(
        first_seen::<u8>(&[0xfc, 0x80, 0x80, 0x90, 0x90, 0x80, 0x61, 0x78]),
        (vec![0xfc, 0x80, 0x80, 0x90, 0x90, 0x80], CASE_TITLE_FIRST)
    );
    assert_eq!(
        first_seen::<u16>(&[0xd801, 0x28, 0x61, 0x78]),
        (vec![0xd801, 0x28], CASE_TITLE_FIRST)
    );
}

// A global substitution with an offset limit on a PCRE2_MATCH_INVALID_UTF
// subject (#674): after the empty match at 0, the search that steps past
// `a` stops at the first fragment's end, the invalid unit, and finds the
// empty match there, within the limit. cg-pcre2 used to step over the
// unvalidated unit as a continuation (a lone UTF-16 low surrogate, a stray
// UTF-8 continuation byte), past the limit, and lose that match. Expected
// counts and outputs are libpcre2 10.49's (pcre2test, each width).
#[test]
fn global_offset_limit_keeps_the_match_before_an_invalid_unit() {
    fn run<U: CodeUnit>(subject: &[u32], limit: usize) -> (i32, Vec<u32>) {
        let re = compile::<U>("", MATCH_INVALID_UTF | USE_OFFSET_LIMIT);
        let subject: Vec<U> = subject
            .iter()
            .map(|&v| U::from_value(v).expect("fits"))
            .collect();
        let rep = units::<U>("<>", true);
        let mut storage = vec![U::from_value(0x5a).expect("fits"); 64];
        let mut m = RegexMatcher::new(&re, &subject, 1);
        m.limits.offset_limit = limit;
        let req = Request {
            subject: &subject,
            start_offset: 0,
            options: SUBSTITUTE_GLOBAL,
            replacement: &rep,
            existing: None,
        };
        let r = substitute(&re, &req, &mut storage, &mut m, &mut Callouts::default());
        assert!(r.rc >= 0, "{:?} {subject:x?}: {}", U::WIDTH, r.rc);
        (r.rc, values(&storage[..r.length]))
    }
    const L: u32 = 0x3c;
    const G: u32 = 0x3e;
    // The issue's shape at 16 bits, and the stray continuation byte at 8.
    assert_eq!(
        run::<u16>(&[0x61, 0xdfff], 1),
        (2, vec![L, G, 0x61, L, G, 0xdfff])
    );
    assert_eq!(
        run::<u16>(&[0x61, 0xdfff, 0x62], 1),
        (2, vec![L, G, 0x61, L, G, 0xdfff, 0x62])
    );
    assert_eq!(
        run::<u8>(&[0x61, 0x80], 1),
        (2, vec![L, G, 0x61, L, G, 0x80])
    );
    assert_eq!(
        run::<u8>(&[0x61, 0x80, 0x62], 1),
        (2, vec![L, G, 0x61, L, G, 0x80, 0x62])
    );
    // Look-alikes that already agreed: an invalid unit that is not a
    // continuation, a valid subject, and no limit.
    assert_eq!(
        run::<u8>(&[0x61, 0xff], 1),
        (2, vec![L, G, 0x61, L, G, 0xff])
    );
    assert_eq!(
        run::<u32>(&[0x61, 0x11_0000], 1),
        (2, vec![L, G, 0x61, L, G, 0x11_0000])
    );
    assert_eq!(
        run::<u16>(&[0x61, 0x62], 1),
        (2, vec![L, G, 0x61, L, G, 0x62])
    );
    assert_eq!(
        run::<u16>(&[0x61, 0xdfff], UNSET),
        (3, vec![L, G, 0x61, L, G, 0xdfff, L, G])
    );
    assert_eq!(
        run::<u8>(&[0x61, 0x80], UNSET),
        (3, vec![L, G, 0x61, L, G, 0x80, L, G])
    );
    // The single match the global loop makes after the first: from 0 with
    // PCRE2_NOTEMPTY_ATSTART, at the fragment's end.
    fn notempty_atstart<U: CodeUnit>(subject: &[u32]) -> Vec<usize> {
        let re = compile::<U>("", MATCH_INVALID_UTF | USE_OFFSET_LIMIT);
        let subject: Vec<U> = subject
            .iter()
            .map(|&v| U::from_value(v).expect("fits"))
            .collect();
        let opts = MatchOptions {
            options: NOTEMPTY_ATSTART,
            limits: MatchLimits {
                offset_limit: 1,
                ..MatchLimits::default()
            },
        };
        let mut ovector = vec![UNSET; 2];
        let o = re
            .match_at(&subject, 0, &opts, &mut MatchState::new(), &mut ovector)
            .expect("no error");
        assert_eq!(o.status, MatchStatus::Matched, "{:?}", U::WIDTH);
        ovector
    }
    assert_eq!(notempty_atstart::<u16>(&[0x61, 0xdfff]), [1, 1]);
    assert_eq!(notempty_atstart::<u8>(&[0x61, 0x80]), [1, 1]);
    assert_eq!(notempty_atstart::<u32>(&[0x61, 0x11_0000]), [1, 1]);
}
