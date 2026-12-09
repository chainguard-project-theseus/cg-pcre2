//! Runs a parsed [`TestFile`] against [`cg_pcre2::Regex`] and compares what
//! pcre2test would print with the expected output.
//!
//! A case is one pattern (its compile result) or one subject line that
//! pcre2test matched. The match loop, the `/g` and `altglobal` iteration
//! and the printing follow 10.49's `process_data`. The parts of the output
//! that only describe the compiled code (`/I`, `/B`) and the `here:` line
//! after a compile error are not compared; the pcre2test route (design 8)
//! checks those.

use std::collections::BTreeMap;

use cg_pcre2::options::{
    ALLOW_EMPTY_CLASS, ALT_BSUX, ALT_CIRCUMFLEX, ALT_EXTENDED_CLASS, ALT_VERBNAMES, ANCHORED,
    AUTO_CALLOUT, CASELESS, COPY_MATCHED_SUBJECT, DISABLE_RECURSELOOP_CHECK, DOLLAR_ENDONLY,
    DOTALL, DUPNAMES, ENDANCHORED, EXTENDED, EXTENDED_MORE, EXTRA_ALLOW_LOOKAROUND_BSK,
    EXTRA_ALLOW_SURROGATE_ESCAPES, EXTRA_ALT_BSUX, EXTRA_ASCII_BSD, EXTRA_ASCII_BSS,
    EXTRA_ASCII_BSW, EXTRA_ASCII_DIGIT, EXTRA_ASCII_POSIX, EXTRA_BAD_ESCAPE_IS_LITERAL,
    EXTRA_CASELESS_RESTRICT, EXTRA_ESCAPED_CR_IS_LF, EXTRA_MATCH_LINE, EXTRA_MATCH_WORD,
    EXTRA_NEVER_CALLOUT, EXTRA_NO_BS0, EXTRA_PYTHON_OCTAL, EXTRA_TURKISH_CASING, FIRSTLINE,
    LITERAL, MATCH_INVALID_UTF, MATCH_UNSET_BACKREF, MULTILINE, NEVER_BACKSLASH_C, NEVER_UCP,
    NEVER_UTF, NO_AUTO_CAPTURE, NO_AUTO_POSSESS, NO_DOTSTAR_ANCHOR, NO_JIT, NO_START_OPTIMIZE,
    NO_UTF_CHECK, NOTBOL, NOTEMPTY, NOTEMPTY_ATSTART, NOTEOL, OPTIM_AUTO_POSSESS,
    OPTIM_DOTSTAR_ANCHOR, OPTIM_START_OPTIMIZE, OPTIMIZATION_ALL, PARTIAL_HARD, PARTIAL_SOFT, UCP,
    UNGREEDY, UNSET, USE_OFFSET_LIMIT, UTF,
};
use cg_pcre2::{
    CompileOptions, MatchError, MatchLimits, MatchOptions, MatchOutcome, MatchState, MatchStatus,
    Regex, Width, codes, defaults, error_message,
};

use crate::modifiers::{Modifier, NEWLINES, lossy};
use crate::parse::{Block, CompileExpect, Subject, TestFile};
use crate::subject::{SubjectLine, pchars};

/// pcre2test's `PARENS_NEST_DEFAULT`.
const PARENS_NEST_DEFAULT: u32 = 220;
/// pcre2test's `DEFAULT_OVECCOUNT`.
const DEFAULT_OVECCOUNT: u32 = 15;
/// The most ovector pairs a match data block holds upstream.
const MAX_OVECCOUNT: usize = 65535;
/// pcre2test's `JUNK_OFFSET`, written to the ovector before each match.
const JUNK: usize = 0xdead_beef;

/// pcre2test's pattern modifiers that set a compile option bit.
pub const COMPILE_BITS: &[(&str, u32)] = &[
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

/// pcre2test's pattern modifiers that set an extra compile option bit.
pub const EXTRA_BITS: &[(&str, u32)] = &[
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

/// pcre2test's subject modifiers that set a match option bit.
pub const MATCH_BITS: &[(&str, u32)] = &[
    ("anchored", ANCHORED),
    ("copy_matched_subject", COPY_MATCHED_SUBJECT),
    ("disable_recurseloop_check", DISABLE_RECURSELOOP_CHECK),
    ("endanchored", ENDANCHORED),
    ("no_jit", NO_JIT),
    ("no_utf_check", NO_UTF_CHECK),
    ("notbol", NOTBOL),
    ("notempty", NOTEMPTY),
    ("notempty_atstart", NOTEMPTY_ATSTART),
    ("noteol", NOTEOL),
    ("partial_hard", PARTIAL_HARD),
    ("partial_soft", PARTIAL_SOFT),
    ("ph", PARTIAL_HARD),
    ("ps", PARTIAL_SOFT),
];

/// Pattern modifiers that only change what pcre2test prints about the
/// compiled code, or that the parser has already applied.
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

/// The result of one case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// cg-pcre2 gives the expected result.
    Pass,
    /// cg-pcre2 differs; the text says how.
    Fail(String),
    /// The runner cannot check this case; the text is the reason.
    Skip(String),
}

/// One case and its outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    /// The 1-based testinput line of the pattern or subject.
    pub line: usize,
    /// What happened.
    pub outcome: Outcome,
}

/// The cases of one file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    /// The file name.
    pub name: String,
    /// Every case, in file order.
    pub cases: Vec<Case>,
}

impl Report {
    /// Cases that pass.
    pub fn passed(&self) -> usize {
        self.cases
            .iter()
            .filter(|c| c.outcome == Outcome::Pass)
            .count()
    }

    /// Cases that were run (passed or failed).
    pub fn total(&self) -> usize {
        self.cases
            .iter()
            .filter(|c| !matches!(c.outcome, Outcome::Skip(_)))
            .count()
    }

    /// Skipped cases, counted per reason.
    pub fn skipped(&self) -> BTreeMap<&str, usize> {
        let mut out = BTreeMap::new();
        for c in &self.cases {
            if let Outcome::Skip(reason) = &c.outcome {
                *out.entry(reason.as_str()).or_insert(0) += 1;
            }
        }
        out
    }

    /// The failing cases, as (line, reason).
    pub fn failures(&self) -> impl Iterator<Item = (usize, &str)> {
        self.cases.iter().filter_map(|c| match &c.outcome {
            Outcome::Fail(why) => Some((c.line, why.as_str())),
            _ => None,
        })
    }
}

/// Runs every case of `file`.
pub fn run(file: &TestFile) -> Report {
    let mut cases = Vec::new();
    for block in &file.blocks {
        run_block(block, &mut cases);
    }
    Report {
        name: file.name.clone(),
        cases,
    }
}

/// The match-time controls pcre2test copies from pattern to subject lines.
#[derive(Clone, Copy, Debug, Default)]
struct Controls {
    aftertext: bool,
    allaftertext: bool,
    allcaptures: bool,
    allusedtext: bool,
    altglobal: bool,
    global: bool,
    mark: bool,
    startchar: bool,
}

impl Controls {
    /// Sets the control `name`; false if it is not one.
    fn set(&mut self, name: &str, on: bool) -> bool {
        let field = match name {
            "aftertext" => &mut self.aftertext,
            "allaftertext" => &mut self.allaftertext,
            "allcaptures" => &mut self.allcaptures,
            "allusedtext" => &mut self.allusedtext,
            "altglobal" => &mut self.altglobal,
            "global" => &mut self.global,
            "mark" => &mut self.mark,
            "startchar" => &mut self.startchar,
            _ => return false,
        };
        *field = on;
        true
    }
}

/// The bit `name` sets in `table` (one of [`COMPILE_BITS`],
/// [`EXTRA_BITS`] or [`MATCH_BITS`]), if it is there.
pub fn bit(table: &[(&str, u32)], name: &str) -> Option<u32> {
    table.iter().find(|(n, _)| *n == name).map(|&(_, b)| b)
}

fn number<T: TryFrom<u64>>(m: &Modifier) -> Result<T, String> {
    m.number()
        .and_then(|n| T::try_from(n).ok())
        .ok_or_else(|| format!("bad value for {}", m.name))
}

/// The compile options and controls a block's modifiers give, or why the
/// runner cannot run it.
fn setup_pattern(block: &Block, mods: &[Modifier]) -> Result<(CompileOptions, Controls), String> {
    let mut co = CompileOptions {
        parens_nest_limit: PARENS_NEST_DEFAULT,
        ..CompileOptions::default()
    };
    let mut controls = Controls::default();
    let mut newline_set = false;
    let mut null_context = false;
    for m in mods {
        if let Some(b) = bit(COMPILE_BITS, m.name) {
            if m.name == "extended" && m.short && co.options & EXTENDED != 0 {
                co.options = (co.options & !EXTENDED) | EXTENDED_MORE;
            } else if m.off {
                co.options &= !b;
            } else {
                co.options |= b;
            }
            continue;
        }
        if let Some(b) = bit(EXTRA_BITS, m.name) {
            if m.off {
                co.extra_options &= !b;
            } else {
                co.extra_options |= b;
            }
            continue;
        }
        let value = m.value.as_deref().unwrap_or_default();
        // pcre2_set_optimize directives ignore a leading '-'.
        match m.name {
            "auto_possess" => co.optimization_flags |= OPTIM_AUTO_POSSESS,
            "auto_possess_off" => co.optimization_flags &= !OPTIM_AUTO_POSSESS,
            "dotstar_anchor" => co.optimization_flags |= OPTIM_DOTSTAR_ANCHOR,
            "dotstar_anchor_off" => co.optimization_flags &= !OPTIM_DOTSTAR_ANCHOR,
            "start_optimize" => co.optimization_flags |= OPTIM_START_OPTIMIZE,
            "start_optimize_off" => co.optimization_flags &= !OPTIM_START_OPTIMIZE,
            "optimization_full" => co.optimization_flags = OPTIMIZATION_ALL,
            "optimization_none" => co.optimization_flags = 0,
            "newline" => {
                let nl = NEWLINES
                    .iter()
                    .position(|n| n.eq_ignore_ascii_case(value))
                    .and_then(|i| u32::try_from(i).ok())
                    .ok_or("bad value for newline")?;
                newline_set = nl != 0;
                co.newline = if nl == 0 { defaults::NEWLINE } else { nl };
            }
            "bsr" => {
                co.bsr = if value.eq_ignore_ascii_case("anycrlf") {
                    2
                } else if value.eq_ignore_ascii_case("unicode") {
                    1
                } else {
                    defaults::BSR
                };
            }
            "parens_nest_limit" => co.parens_nest_limit = number(m)?,
            "max_pattern_length" => co.max_pattern_length = number(m)?,
            "max_pattern_compiled_length" => co.max_pattern_compiled_length = number(m)?,
            "max_varlookbehind" => co.max_varlookbehind = number(m)?,
            "tables" if m.number() == Some(0) => {}
            // A JIT stack changes nothing: there is no JIT (design 4.7).
            "jitstack" => {}
            "null_context" => null_context = !m.off,
            name if controls.set(name, !m.off) => {}
            name if PATTERN_OUTPUT_ONLY.contains(&name) => {}
            name => return Err(format!("modifier {name}")),
        }
    }
    if !newline_set && block.newline_default != 0 {
        co.newline = block.newline_default;
    }
    if null_context {
        co = CompileOptions::with_options(co.options);
    }
    // #forbid_utf adds NEVER_UTF and NEVER_UCP, which LITERAL does not allow.
    if block.forbid_utf && co.options & LITERAL == 0 {
        co.options |= NEVER_UTF | NEVER_UCP;
    }
    Ok((co, controls))
}

/// What one subject line asks for.
#[derive(Clone, Copy, Debug)]
struct Data {
    options: u32,
    limits: MatchLimits,
    controls: Controls,
    oveccount: u32,
    offset: usize,
    zero_terminate: bool,
}

fn setup_data<'a>(
    controls: Controls,
    mods: impl Iterator<Item = &'a Modifier>,
) -> Result<Data, String> {
    let mut d = Data {
        options: 0,
        limits: MatchLimits::default(),
        controls,
        oveccount: DEFAULT_OVECCOUNT,
        offset: 0,
        zero_terminate: false,
    };
    let mut null_context = false;
    for m in mods {
        if let Some(b) = bit(MATCH_BITS, m.name) {
            if m.off {
                d.options &= !b;
            } else {
                d.options |= b;
            }
            continue;
        }
        match m.name {
            "ovector" => d.oveccount = number(m)?,
            "offset" | "startoffset" => d.offset = number(m)?,
            "offset_limit" => d.limits.offset_limit = number(m)?,
            "match_limit" => d.limits.match_limit = number(m)?,
            "depth_limit" | "recursion_limit" => d.limits.depth_limit = number(m)?,
            "heap_limit" => d.limits.heap_limit = number(m)?,
            "zero_terminate" => d.zero_terminate = !m.off,
            "null_context" => null_context = !m.off,
            // The runner sets up no callouts and there is no JIT, so these
            // change nothing.
            "callout_none" | "jitstack" => {}
            name if d.controls.set(name, !m.off) => {}
            name => return Err(format!("modifier {name}")),
        }
    }
    if null_context {
        d.limits = MatchLimits::default();
    }
    Ok(d)
}

fn run_block(block: &Block, cases: &mut Vec<Case>) {
    let subjects: &[Subject] = if block.compile == CompileExpect::Compiled {
        &block.subjects
    } else {
        &[]
    };
    let skip_all = |cases: &mut Vec<Case>, reason: &str| {
        cases.push(Case {
            line: block.line,
            outcome: Outcome::Skip(reason.to_string()),
        });
        cases.extend(subjects.iter().map(|s| Case {
            line: s.line,
            outcome: Outcome::Skip(reason.to_string()),
        }));
    };
    let (Ok(mods), Ok(pattern)) = (&block.modifiers, &block.pattern) else {
        return skip_all(cases, "pcre2test diagnostic");
    };
    if matches!(block.compile, CompileExpect::Diagnostic(_)) {
        return skip_all(cases, "pcre2test diagnostic");
    }
    let (co, controls) = match setup_pattern(block, mods) {
        Ok(s) => s,
        Err(reason) => return skip_all(cases, &reason),
    };
    let compiled = Regex::new(pattern, &co);
    let outcome = match (&block.compile, &compiled) {
        (
            CompileExpect::Error {
                code,
                offset,
                message,
            },
            Err(e),
        ) => {
            let got = message_text(e.code);
            if (e.code, e.offset) == (*code, *offset) && got.as_bytes() == message.as_slice() {
                Outcome::Pass
            } else {
                Outcome::Fail(format!(
                    "expected compile error {code} at offset {offset}: {}, got {} at offset {}: {got}",
                    lossy(message),
                    e.code,
                    e.offset
                ))
            }
        }
        (CompileExpect::Error { code, offset, .. }, Ok(_)) => Outcome::Fail(format!(
            "compiled, expected compile error {code} at offset {offset}"
        )),
        (_, Err(e)) => Outcome::Fail(format!(
            "compile error {} at offset {}: {}",
            e.code,
            e.offset,
            message_text(e.code)
        )),
        (_, Ok(_)) => Outcome::Pass,
    };
    cases.push(Case {
        line: block.line,
        outcome,
    });
    // Subjects the runner cannot check are skipped whatever the engine
    // does, so the totals do not move as the engine grows.
    for s in subjects {
        let outcome = match (prepare_subject(controls, s), &compiled) {
            (Err(reason), _) => Outcome::Skip(reason),
            (Ok(_), Err(_)) => Outcome::Fail("the pattern did not compile".into()),
            (Ok((line, data)), Ok(re)) => run_subject(re, line, &data, &s.expected),
        };
        cases.push(Case {
            line: s.line,
            outcome,
        });
    }
}

fn message_text(code: i32) -> String {
    error_message(code, Width::W8).map_or_else(|| format!("<unknown error {code}>"), |p| p.concat())
}

/// The parsed line and match settings of a subject, or why the runner
/// skips it.
fn prepare_subject(controls: Controls, s: &Subject) -> Result<(&SubjectLine, Data), String> {
    let Ok(line) = &s.parsed else {
        return Err("pcre2test diagnostic".into());
    };
    if s.expected.iter().any(|l| l.starts_with(b"** ")) {
        return Err("pcre2test diagnostic".into());
    }
    if s.expected
        .iter()
        .any(|l| l.starts_with(b"--->") || l.starts_with(b"Callout "))
    {
        return Err("callout output".into());
    }
    let data = setup_data(controls, s.defaults.iter().chain(&line.modifiers))?;
    Ok((line, data))
}

fn run_subject(re: &Regex, line: &SubjectLine, data: &Data, expected: &[Vec<u8>]) -> Outcome {
    let utf = re.info().all_options & UTF != 0;
    match line.encode(utf) {
        Ok(subject) => compare(expected, &render(re, &subject, data, utf)),
        Err(e) => Outcome::Fail(format!("subject: {e}")),
    }
}

fn compare(expected: &[Vec<u8>], got: &[Vec<u8>]) -> Outcome {
    if expected == got {
        return Outcome::Pass;
    }
    let i = expected
        .iter()
        .zip(got)
        .position(|(e, g)| e != g)
        .unwrap_or(expected.len().min(got.len()));
    let show =
        |l: Option<&Vec<u8>>| l.map_or("<nothing>".to_string(), |l| format!("`{}`", lossy(l)));
    Outcome::Fail(format!(
        "output line {}: expected {}, got {}",
        i + 1,
        show(expected.get(i)),
        show(got.get(i))
    ))
}

fn text(out: &mut Vec<u8>, s: &[u8], from: usize, to: usize, utf: bool) -> usize {
    pchars(out, s.get(from..to).unwrap_or_default(), utf)
}

fn repeat(out: &mut Vec<u8>, b: u8, n: usize) {
    out.extend(std::iter::repeat_n(b, n));
}

/// What the runner needs from a compiled pattern. [`Regex`] is the real
/// one; the tests script others.
trait Engine {
    fn capture_count(&self) -> u32;
    fn mark(&self, index: usize) -> Option<&[u8]>;
    fn exec(
        &self,
        subject: &[u8],
        start: usize,
        options: &MatchOptions,
        state: &mut MatchState,
        ovector: &mut [usize],
    ) -> Result<MatchOutcome, MatchError>;
}

impl Engine for Regex {
    fn capture_count(&self) -> u32 {
        Regex::capture_count(self)
    }

    fn mark(&self, index: usize) -> Option<&[u8]> {
        Regex::mark(self, index)
    }

    fn exec(
        &self,
        subject: &[u8],
        start: usize,
        options: &MatchOptions,
        state: &mut MatchState,
        ovector: &mut [usize],
    ) -> Result<MatchOutcome, MatchError> {
        self.match_at(subject, start, options, state, ovector)
    }
}

fn mark_name<E: Engine>(re: &E, o: &MatchOutcome) -> Option<Vec<u8>> {
    o.mark.and_then(|i| re.mark(i)).map(<[u8]>::to_vec)
}

/// pcre2_next_match: where the next `/g` match starts and with which extra
/// option, or `None` when the iteration is over.
fn next_match(ov0: usize, ov1: usize, start: usize, s: &[u8], utf: bool) -> Option<(usize, u32)> {
    if ov0 == ov1 {
        // After an empty match, look for a non-empty one at the same place.
        return (ov1 < s.len()).then_some((ov1, NOTEMPTY_ATSTART));
    }
    if ov1 > start {
        return Some((ov1, 0));
    }
    // `\K` in a lookaround can end a match before the start: advance one
    // character instead.
    if start >= s.len() {
        return None;
    }
    let mut next = start + 1;
    while utf && s.get(next).is_some_and(|b| b & 0xc0 == 0x80) {
        next += 1;
    }
    Some((next, 0))
}

/// What pcre2test prints for one subject line.
fn render<E: Engine>(re: &E, subject: &[u8], d: &Data, utf: bool) -> Vec<Vec<u8>> {
    let mut lines = Vec::new();
    let maxcap = usize::try_from(re.capture_count()).unwrap_or(usize::MAX);
    let requested = usize::try_from(d.oveccount).unwrap_or(MAX_OVECCOUNT);
    let oveccount = if requested == 0 {
        maxcap.saturating_add(1)
    } else {
        requested
    }
    .min(MAX_OVECCOUNT);
    let haystack = if d.zero_terminate {
        let end = subject
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(subject.len());
        subject.get(..end).unwrap_or_default()
    } else {
        subject
    };
    let mut state = MatchState::new();
    let mut base = 0;
    let mut offset = d.offset;
    let mut notempty = 0;
    let mut saved: Option<(usize, usize)> = None;
    // Every /g step advances, so this only stops a misbehaving engine.
    let max_steps = subject.len().saturating_mul(2).saturating_add(16);
    for gmatched in 0.. {
        if gmatched > max_steps {
            lines.push(b"** runner: the global loop did not end".to_vec());
            break;
        }
        let hay = haystack.get(base..).unwrap_or_default();
        let shown = subject.get(base..).unwrap_or_default();
        let ulen = shown.len();
        let mut ov = vec![JUNK; oveccount * 2];
        let options = MatchOptions {
            options: d.options | notempty,
            limits: d.limits,
        };
        let o = match re.exec(hay, offset, &options, &mut state, &mut ov) {
            Ok(o) => o,
            Err(e) => {
                let line = if e.code == codes::ERROR_BADUTFOFFSET {
                    format!("Error {} (bad UTF-8 offset)", e.code)
                } else if (codes::ERROR_UTF32_ERR2..=codes::ERROR_UTF8_ERR1).contains(&e.code) {
                    format!(
                        "Failed: error {}: {} at offset {}",
                        e.code,
                        message_text(e.code),
                        e.offset
                    )
                } else {
                    format!("Failed: error {}: {}", e.code, message_text(e.code))
                };
                lines.push(line.into_bytes());
                break;
            }
        };
        let ov0 = ov.first().copied().unwrap_or(JUNK);
        let ov1 = ov.get(1).copied().unwrap_or(JUNK);
        match o.status {
            MatchStatus::NoMatch => {
                if gmatched == 0 {
                    let mut line = b"No match".to_vec();
                    if let Some(m) = mark_name(re, &o).filter(|_| d.controls.mark) {
                        line.extend_from_slice(b", mark = ");
                        pchars(&mut line, &m, utf);
                    }
                    lines.push(line);
                }
                break;
            }
            MatchStatus::Partial => {
                let left = if d.controls.allusedtext {
                    o.leftchar
                } else {
                    ov0
                };
                let mut line = b"Partial match".to_vec();
                let mut rubric = 15;
                if let Some(m) = mark_name(re, &o).filter(|_| d.controls.mark) {
                    line.extend_from_slice(b", mark=");
                    rubric += pchars(&mut line, &m, utf) + 7;
                }
                line.extend_from_slice(b": ");
                let back = text(&mut line, shown, left, ov0, utf);
                text(&mut line, shown, ov0, ov1, utf);
                lines.push(line);
                if back != 0 {
                    let mut marks = Vec::new();
                    repeat(&mut marks, b' ', rubric);
                    repeat(&mut marks, b'<', back);
                    lines.push(marks);
                }
                if ov1 != ulen {
                    lines.push(
                        format!(
                            "** ovector[1] is not equal to the subject length: {ov1} != {ulen}"
                        )
                        .into_bytes(),
                    );
                }
                break;
            }
            MatchStatus::Matched => {
                let here = (base.saturating_add(ov0), base.saturating_add(ov1));
                let well_behaved = offset <= ov0 && ov0 <= ov1;
                if gmatched > 0 && !well_behaved && saved == Some(here) {
                    lines.push(b"global repeat returned the same match as previous".to_vec());
                } else {
                    if let Some((s0, s1)) = saved.filter(|_| gmatched > 0 && well_behaved)
                        && !(here.1 > s1 || (ov1 == ov0 && s1 != s0 && here.1 == s1))
                    {
                        lines.push(b"** PCRE2 error: global repeat did not make progress".to_vec());
                        return lines;
                    }
                    saved = Some(here);
                    show_match(&mut lines, re, &o, &ov, shown, d, utf, oveccount, maxcap);
                }
                if !(d.controls.global || d.controls.altglobal) {
                    break;
                }
                let Some((next, opts)) = next_match(ov0, ov1, offset, hay, utf) else {
                    break;
                };
                notempty = opts;
                if d.controls.global {
                    offset = next;
                } else {
                    base += next;
                }
            }
        }
    }
    lines
}

/// The lines for a successful match: the captured strings, then the mark.
#[allow(clippy::too_many_arguments)]
fn show_match<E: Engine>(
    lines: &mut Vec<Vec<u8>>,
    re: &E,
    o: &MatchOutcome,
    ov: &[usize],
    shown: &[u8],
    d: &Data,
    utf: bool,
    oveccount: usize,
    maxcap: usize,
) {
    let ulen = shown.len();
    let mut capcount = usize::try_from(o.captures).unwrap_or(usize::MAX);
    if capcount > oveccount {
        lines.push(b"Matched, but too many substrings".to_vec());
        capcount = oveccount;
    }
    if d.controls.allcaptures {
        capcount = maxcap.saturating_add(1).min(oveccount);
    }
    for i in 0..capcount {
        let mut start = ov.get(2 * i).copied().unwrap_or(JUNK);
        let mut end = ov.get(2 * i + 1).copied().unwrap_or(JUNK);
        if start > end {
            std::mem::swap(&mut start, &mut end);
            lines.push(
                b"Start of matched string is beyond its end - displaying from end to start."
                    .to_vec(),
            );
        }
        let mut line = format!("{i:2}: ").into_bytes();
        if start == UNSET && end == UNSET {
            line.extend_from_slice(b"<unset>");
            lines.push(line);
            continue;
        }
        if start > ulen || end > ulen {
            if i > maxcap && start == JUNK && end == JUNK {
                line.extend_from_slice(b"<unchanged>");
            } else {
                line.extend_from_slice(
                    format!("** ERROR: bad value(s) for offset(s): 0x{start:x} 0x{end:x}")
                        .as_bytes(),
                );
            }
            lines.push(line);
            continue;
        }
        let mut marker = None;
        if i == 0 && d.controls.allusedtext && (o.leftchar < start || o.rightchar > end) {
            let left = text(&mut line, shown, o.leftchar, start, utf);
            let middle = text(&mut line, shown, start, end, utf);
            let right = text(&mut line, shown, end, o.rightchar, utf);
            let mut m = b"    ".to_vec();
            repeat(&mut m, b'<', left);
            repeat(&mut m, b' ', middle);
            repeat(&mut m, b'>', right);
            marker = Some(m);
        } else if i == 0 && d.controls.startchar {
            let left = text(&mut line, shown, o.startchar, start, utf);
            text(&mut line, shown, start, end, utf);
            if o.startchar != start {
                let mut m = b"    ".to_vec();
                repeat(&mut m, b'^', left);
                marker = Some(m);
            }
        } else {
            text(&mut line, shown, start, end, utf);
        }
        lines.push(line);
        lines.extend(marker);
        if d.controls.allaftertext || (i == 0 && d.controls.aftertext) {
            let mut after = format!("{i:2}+ ").into_bytes();
            let from = ov.get(2 * i + 1).copied().unwrap_or(ulen);
            text(&mut after, shown, from, ulen, utf);
            lines.push(after);
        }
    }
    if let Some(m) = mark_name(re, o).filter(|_| d.controls.mark) {
        let mut line = b"MK: ".to_vec();
        pchars(&mut line, &m, utf);
        lines.push(line);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;

    type Script = Box<dyn Fn(&[u8], usize, u32, &mut [usize]) -> Result<MatchOutcome, MatchError>>;

    /// An engine scripted by `f(subject, start, options, ovector)`, with
    /// one mark name at index 1.
    struct Fake {
        caps: u32,
        mark: &'static [u8],
        f: Script,
    }

    impl Engine for Fake {
        fn capture_count(&self) -> u32 {
            self.caps
        }

        fn mark(&self, index: usize) -> Option<&[u8]> {
            (index == 1).then_some(self.mark)
        }

        fn exec(
            &self,
            subject: &[u8],
            start: usize,
            options: &MatchOptions,
            _: &mut MatchState,
            ovector: &mut [usize],
        ) -> Result<MatchOutcome, MatchError> {
            (self.f)(subject, start, options.options, ovector)
        }
    }

    fn outcome(status: MatchStatus, captures: u32) -> MatchOutcome {
        MatchOutcome {
            status,
            captures,
            mark: None,
            startchar: 0,
            leftchar: 0,
            rightchar: 0,
        }
    }

    fn data(mods: &str) -> Data {
        let mods = crate::modifiers::parse_modifiers(mods.as_bytes()).unwrap();
        setup_data(Controls::default(), mods.iter()).unwrap()
    }

    fn show<E: Engine>(re: &E, subject: &[u8], mods: &str, utf: bool) -> Vec<String> {
        render(re, subject, &data(mods), utf)
            .into_iter()
            .map(|l| String::from_utf8(l).unwrap())
            .collect()
    }

    /// `/a*/`: the longest run of `a` at the first position that allows it.
    fn a_star() -> Fake {
        Fake {
            caps: 0,
            mark: b"",
            f: Box::new(|s: &[u8], start: usize, opts: u32, ov: &mut [usize]| {
                for pos in start..=s.len() {
                    let len = s[pos..].iter().take_while(|&&b| b == b'a').count();
                    if len == 0 && pos == start && opts & NOTEMPTY_ATSTART != 0 {
                        continue;
                    }
                    ov[0] = pos;
                    ov[1] = pos + len;
                    return Ok(MatchOutcome {
                        startchar: pos,
                        ..outcome(MatchStatus::Matched, 1)
                    });
                }
                Ok(outcome(MatchStatus::NoMatch, 0))
            }),
        }
    }

    // What pcre2test prints for /a*/g on "baaab" (empty matches at 0, 4
    // and 5 around "aaa").
    #[test]
    fn global_iteration() {
        let re = a_star();
        assert_eq!(show(&re, b"baaab", "", false), [" 0: "]);
        assert_eq!(
            show(&re, b"baaab", "g", false),
            [" 0: ", " 0: aaa", " 0: ", " 0: "]
        );
        assert_eq!(
            show(&re, b"baaab", "altglobal", false),
            [" 0: ", " 0: aaa", " 0: ", " 0: "]
        );
        assert_eq!(
            show(&re, b"ba", "g,aftertext", false),
            [" 0: ", " 0+ ba", " 0: a", " 0+ ", " 0: ", " 0+ "]
        );
        assert_eq!(show(&re, b"b", "g,offset=1", false), [" 0: "]);
    }

    #[test]
    fn captures_marks_and_markers() {
        let re = Fake {
            caps: 3,
            mark: b"X",
            f: Box::new(|_: &[u8], _: usize, _: u32, ov: &mut [usize]| {
                // Only the pairs that fit, as the engine contract says.
                for (o, v) in ov.iter_mut().zip([1, 4, UNSET, UNSET, 2, 3, UNSET, UNSET]) {
                    *o = v;
                }
                Ok(MatchOutcome {
                    mark: Some(1),
                    startchar: 0,
                    leftchar: 0,
                    rightchar: 5,
                    ..outcome(MatchStatus::Matched, 3)
                })
            }),
        };
        assert_eq!(
            show(
                &re,
                b"xa
bz",
                "mark,aftertext",
                false
            ),
            [" 0: a\\x0ab", " 0+ z", " 1: <unset>", " 2: \\x0a", "MK: X"]
        );
        assert_eq!(
            show(
                &re,
                b"xa
bz",
                "allcaptures,allaftertext",
                true
            ),
            [
                " 0: a\\x{0a}b",
                " 0+ z",
                " 1: <unset>",
                " 2: \\x{0a}",
                " 2+ bz",
                " 3: <unset>"
            ]
        );
        assert_eq!(
            show(
                &re,
                b"xa
bz",
                "startchar",
                false
            ),
            [" 0: xa\\x0ab", "    ^", " 1: <unset>", " 2: \\x0a"]
        );
        assert_eq!(
            show(
                &re,
                b"xa
bz",
                "allusedtext",
                false
            ),
            [" 0: xa\\x0abz", "    <      >", " 1: <unset>", " 2: \\x0a"]
        );
        assert_eq!(
            show(
                &re,
                b"xa
bz",
                "ovector=2",
                false
            ),
            [
                "Matched, but too many substrings",
                " 0: a\\x0ab",
                " 1: <unset>"
            ]
        );
    }

    #[test]
    fn partial_no_match_and_errors() {
        let partial = Fake {
            caps: 0,
            mark: b"M",
            f: Box::new(|_: &[u8], _: usize, _: u32, ov: &mut [usize]| {
                ov[..2].copy_from_slice(&[1, 3]);
                Ok(MatchOutcome {
                    mark: Some(1),
                    ..outcome(MatchStatus::Partial, 0)
                })
            }),
        };
        assert_eq!(show(&partial, b"xab", "ps", false), ["Partial match: ab"]);
        assert_eq!(
            show(&partial, b"xab", "ps,mark,allusedtext", false),
            ["Partial match, mark=M: xab", "                       <"]
        );
        assert_eq!(
            show(&partial, b"xabc", "ps", false),
            [
                "Partial match: ab",
                "** ovector[1] is not equal to the subject length: 3 != 4"
            ]
        );

        let none = Fake {
            caps: 0,
            mark: b"N",
            f: Box::new(|_: &[u8], _: usize, _: u32, _: &mut [usize]| {
                Ok(MatchOutcome {
                    mark: Some(1),
                    ..outcome(MatchStatus::NoMatch, 0)
                })
            }),
        };
        assert_eq!(show(&none, b"x", "", false), ["No match"]);
        assert_eq!(show(&none, b"x", "mark", false), ["No match, mark = N"]);

        let fail = |code, offset| Fake {
            caps: 0,
            mark: b"",
            f: Box::new(move |_: &[u8], _: usize, _: u32, _: &mut [usize]| {
                Err(MatchError { code, offset })
            }),
        };
        assert_eq!(
            show(&fail(codes::ERROR_BADOFFSET, 0), b"x", "offset=9", false),
            ["Failed: error -33: bad offset value"]
        );
        assert_eq!(
            show(&fail(codes::ERROR_UTF8_ERR1, 2), b"x", "", true),
            ["Failed: error -3: UTF-8 error: 1 byte missing at end at offset 2"]
        );
        assert_eq!(
            show(&fail(codes::ERROR_BADUTFOFFSET, 0), b"x", "", true),
            ["Error -36 (bad UTF-8 offset)"]
        );
    }

    #[test]
    fn next_match_rules() {
        assert_eq!(next_match(1, 3, 0, b"abcd", false), Some((3, 0)));
        assert_eq!(
            next_match(2, 2, 0, b"abcd", false),
            Some((2, NOTEMPTY_ATSTART))
        );
        assert_eq!(next_match(4, 4, 0, b"abcd", false), None);
        // A match ending at or before the start advances one character.
        assert_eq!(next_match(0, 1, 1, b"abcd", false), Some((2, 0)));
        assert_eq!(
            next_match(0, 1, 1, "a\u{e9}b".as_bytes(), true),
            Some((3, 0))
        );
        assert_eq!(next_match(0, 1, 4, b"abcd", false), None);
    }

    #[test]
    fn compare_reports_the_first_difference() {
        let e = vec![b" 0: a".to_vec(), b" 1: b".to_vec()];
        assert_eq!(compare(&e, &e), Outcome::Pass);
        let Outcome::Fail(why) = compare(&e, &e[..1]) else {
            panic!()
        };
        assert_eq!(why, "output line 2: expected ` 1: b`, got <nothing>");
    }

    #[test]
    fn modifier_setup() {
        let f = parse(
            "t",
            b"#forbid_utf\n/a/ixx,newline=crlf,mark,ascii_all,-dotall\n",
            b"#forbid_utf\n/a/ixx,newline=crlf,mark,ascii_all,-dotall\n",
        );
        let block = &f.blocks[0];
        let (co, ctl) = setup_pattern(block, block.modifiers.as_ref().unwrap()).unwrap();
        // A second `x` in a letter group turns EXTENDED into EXTENDED_MORE.
        assert_eq!(co.options, CASELESS | EXTENDED_MORE | NEVER_UTF | NEVER_UCP);
        assert_eq!(co.newline, 3);
        assert_eq!(co.parens_nest_limit, PARENS_NEST_DEFAULT);
        assert_eq!(co.extra_options, 0xf00);
        assert!(ctl.mark);

        let f = parse("t", b"/a/xx,literal\n", b"/a/xx,literal\n");
        let block = &f.blocks[0];
        let (co, _) = setup_pattern(block, block.modifiers.as_ref().unwrap()).unwrap();
        assert_eq!(co.options, EXTENDED_MORE | LITERAL);

        let f = parse("t", b"/a/push\n", b"/a/push\n");
        let block = &f.blocks[0];
        assert_eq!(
            setup_pattern(block, block.modifiers.as_ref().unwrap()).unwrap_err(),
            "modifier push"
        );

        let mods = crate::modifiers::parse_modifiers(b"ps,offset=2,ovector=0,g,-mark").unwrap();
        let ctl = Controls {
            mark: true,
            ..Controls::default()
        };
        let d = setup_data(ctl, mods.iter()).unwrap();
        assert_eq!(d.options, PARTIAL_SOFT);
        assert_eq!((d.offset, d.oveccount), (2, 0));
        assert!(d.controls.global && !d.controls.mark);
        let mods = crate::modifiers::parse_modifiers(b"replace=x").unwrap();
        assert!(setup_data(ctl, mods.iter()).is_err());
    }

    // The engine compiles and matches the core language (#26), and
    // argument-check errors that Regex::new gives pass.
    #[test]
    fn runs_against_the_current_engine() {
        let input = b"/a/\n    a\n\n/a/max_pattern_length=0\n\n/b/posix\n    b\n";
        let output = b"/a/\n    a\n 0: a\n\n/a/max_pattern_length=0\n\
Failed: error 188 at offset 0: pattern string is longer than the limit set by the application\n\
\n/b/posix\n    b\n 0: b\n";
        let f = parse("t", input, output);
        assert_eq!(f.errors, vec![]);
        let r = run(&f);
        assert_eq!(r.cases.len(), 5);
        assert_eq!(r.cases[0].outcome, Outcome::Pass);
        assert_eq!(r.cases[1].outcome, Outcome::Pass);
        assert_eq!(r.cases[2].outcome, Outcome::Pass);
        assert_eq!(r.cases[3].outcome, Outcome::Skip("modifier posix".into()));
        assert_eq!((r.passed(), r.total()), (3, 3));
        assert_eq!(r.skipped().get("modifier posix"), Some(&2));
        assert_eq!(r.failures().next(), None);
    }
}
