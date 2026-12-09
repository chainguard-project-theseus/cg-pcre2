//! A testinput file read the way pcre2test's main loop reads it (10.49
//! `src/pcre2test.c`), with each line's results taken from testoutput.
//!
//! pcre2test echoes every input line it reads to its output, so the
//! expected results of a pattern or subject line are the output lines
//! between its echo and the next input line's echo.

use std::fmt;

use crate::modifiers::{Modifier, NEWLINES, lossy, parse_modifiers};
use crate::subject::{SubjectLine, parse_subject};

/// The characters pcre2test accepts as a pattern delimiter.
const DELIMITERS: &[u8] = b"/!\"'`%&-=_:;,@~";

/// The library's default newline (`PCRE2_NEWLINE_LF`), for
/// `#newline_default`.
const NEWLINE_DEFAULT: u32 = 2;

/// A parse problem: the parser could not follow the files, or it refused
/// something pcre2test accepted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    /// The 1-based testinput line.
    pub line: usize,
    /// What went wrong.
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

/// What the expected output says about compiling a pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileExpect {
    /// It compiled. Any `/I` or `/B` lines are not compared.
    Compiled,
    /// `Failed: error <code> at offset <offset>: <message>`. The `here:`
    /// context line that follows is not compared.
    Error {
        /// The compile error code.
        code: i32,
        /// The error offset.
        offset: usize,
        /// The error text.
        message: Vec<u8>,
    },
    /// pcre2test printed a `** ` line about the pattern line (a bad
    /// modifier, a hex syntax error, a warning, ...).
    Diagnostic(String),
}

/// A subject line and its expected results.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Subject {
    /// The 1-based testinput line.
    pub line: usize,
    /// The parsed line, or the problem pcre2test reported for it.
    pub parsed: Result<SubjectLine, String>,
    /// The `#subject` default modifiers in force, before the line's own.
    pub defaults: Vec<Modifier>,
    /// The output lines pcre2test printed for it.
    pub expected: Vec<Vec<u8>>,
}

/// A pattern and the subject lines that follow it, up to a blank line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// The 1-based testinput line where the pattern starts.
    pub line: usize,
    /// The pattern as passed to compile (after `hex` and `expand`), or the
    /// problem pcre2test reported with it.
    pub pattern: Result<Vec<u8>, String>,
    /// The `#pattern` defaults followed by the pattern's own modifiers, or
    /// the problem pcre2test reported with them.
    pub modifiers: Result<Vec<Modifier>, String>,
    /// `#forbid_utf` is in force.
    pub forbid_utf: bool,
    /// The newline `#newline_default` forces when there is no `newline`
    /// modifier (0: none).
    pub newline_default: u32,
    /// The expected compile result.
    pub compile: CompileExpect,
    /// The subject lines. pcre2test runs them only when the pattern
    /// compiled.
    pub subjects: Vec<Subject>,
}

/// A parsed testinput file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestFile {
    /// The file name, e.g. `testinput1`.
    pub name: String,
    /// The pattern blocks, in order.
    pub blocks: Vec<Block>,
    /// Everything the parser could not follow. Empty for the vendored
    /// files.
    pub errors: Vec<ParseError>,
}

/// Whether the last of the named flags in `mods` is on.
pub(crate) fn flag(mods: &[Modifier], name: &str) -> bool {
    mods.iter()
        .rev()
        .find(|m| m.name == name)
        .is_some_and(|m| !m.off)
}

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r')
}

fn split_lines(text: &[u8]) -> Vec<&[u8]> {
    let mut lines: Vec<&[u8]> = text.split(|&b| b == b'\n').collect();
    if text.ends_with(b"\n") {
        lines.pop();
    }
    lines
}

/// Where the results of the last echoed line belong.
#[derive(Clone, Copy)]
enum Target {
    None,
    Pattern(usize),
    Subject(usize, usize),
}

struct Output<'a> {
    lines: Vec<&'a [u8]>,
    pos: usize,
}

impl Output<'_> {
    /// Finds the echo of `line`, returning the lines before it.
    fn echo(&mut self, line: &[u8]) -> Option<Vec<Vec<u8>>> {
        let rest = self.lines.get(self.pos..)?;
        let k = rest.iter().position(|l| *l == line)?;
        let results = rest.get(..k)?.iter().map(|l| l.to_vec()).collect();
        self.pos += k + 1;
        Some(results)
    }
}

struct Parser {
    blocks: Vec<Block>,
    errors: Vec<ParseError>,
    pattern_defaults: Vec<Modifier>,
    subject_defaults: Vec<Modifier>,
    forbid_utf: bool,
    newline_default: u32,
    // Raw results per target, classified once the file is read.
    pattern_results: Vec<Vec<Vec<u8>>>,
}

/// Parses `input` (a testinput file) against `output` (its testoutput).
pub fn parse(name: &str, input: &[u8], output: &[u8]) -> TestFile {
    let lines = split_lines(input);
    let mut out = Output {
        lines: split_lines(output),
        pos: 0,
    };
    let mut p = Parser {
        blocks: Vec::new(),
        errors: Vec::new(),
        pattern_defaults: Vec::new(),
        subject_defaults: Vec::new(),
        forbid_utf: false,
        newline_default: 0,
        pattern_results: Vec::new(),
    };
    let mut target = Target::None;
    let mut in_block = false;
    let mut skip_to_endif = false;
    let mut i = 0;
    while let Some(&line) = lines.get(i) {
        let lineno = i + 1;
        i += 1;
        if skip_to_endif {
            if !line.starts_with(b"#endif") || line.get(6).is_some_and(|&b| !is_space(b)) {
                continue;
            }
            skip_to_endif = false;
        }
        let Some(results) = out.echo(line) else {
            p.error(lineno, "not found in the expected output");
            break;
        };
        p.attach(target, results);
        target = Target::None;

        let body = line.trim_ascii_start();
        if in_block {
            if body.is_empty() {
                in_block = false;
            } else if body.starts_with(b"\\=") && body.get(2).is_none_or(|&b| is_space(b)) {
                // A comment line inside a block.
            } else {
                let b = p.blocks.len().saturating_sub(1);
                if let Some(block) = p.blocks.last_mut() {
                    let literal = block
                        .modifiers
                        .as_ref()
                        .is_ok_and(|m| flag(m, "subject_literal"));
                    block.subjects.push(Subject {
                        line: lineno,
                        parsed: parse_subject(line, literal),
                        defaults: p.subject_defaults.clone(),
                        expected: Vec::new(),
                    });
                    target = Target::Subject(b, block.subjects.len() - 1);
                }
            }
        } else if line.first() == Some(&b'#') {
            if line.get(1).is_none_or(|&b| is_space(b) || b == b'!') {
                continue;
            }
            match p.command(line) {
                Ok(skip) => skip_to_endif = skip,
                Err(e) => p.error(lineno, &e),
            }
        } else if let Some(&delim) = line.first().filter(|b| DELIMITERS.contains(b)) {
            // Find the closing delimiter, reading more lines if needed. The
            // pattern keeps the newlines between its lines.
            let mut buf = line.get(1..).unwrap_or_default().to_vec();
            buf.push(b'\n');
            let mut k = 0;
            let close = loop {
                match buf.get(k) {
                    Some(b'\\') if k + 1 < buf.len() => k += 2,
                    Some(&b) if b == delim => break Some(k),
                    Some(_) => k += 1,
                    None => {
                        let Some(&next) = lines.get(i) else {
                            break None;
                        };
                        i += 1;
                        if out.echo(next).is_none() {
                            p.error(i, "not found in the expected output");
                            break None;
                        }
                        buf.extend_from_slice(next);
                        buf.push(b'\n');
                    }
                }
            };
            let Some(close) = close else {
                p.error(lineno, "pattern is not terminated");
                break;
            };
            p.pattern(lineno, &buf, close);
            target = Target::Pattern(p.blocks.len() - 1);
            in_block = true;
        } else if !body.is_empty() {
            p.error(lineno, "invalid pattern delimiter");
        }
    }
    let trailing = out.lines.get(out.pos..).unwrap_or_default();
    p.attach(target, trailing.iter().map(|l| l.to_vec()).collect());
    p.finish(name)
}

impl Parser {
    fn error(&mut self, line: usize, message: &str) {
        self.errors.push(ParseError {
            line,
            message: message.to_string(),
        });
    }

    fn attach(&mut self, target: Target, results: Vec<Vec<u8>>) {
        match target {
            Target::None => {}
            Target::Pattern(b) => {
                if let Some(r) = self.pattern_results.get_mut(b) {
                    r.extend(results);
                }
            }
            Target::Subject(b, s) => {
                if let Some(subject) = self
                    .blocks
                    .get_mut(b)
                    .and_then(|block| block.subjects.get_mut(s))
                {
                    subject.expected.extend(results);
                }
            }
        }
    }

    /// Runs a `#` command. Returns whether to skip to `#endif`.
    fn command(&mut self, line: &[u8]) -> Result<bool, String> {
        let text = line.get(1..).unwrap_or_default();
        let n = text.iter().position(|&b| is_space(b)).unwrap_or(text.len());
        let (name, args) = text.split_at(n);
        match name {
            b"forbid_utf" => self.forbid_utf = true,
            b"perltest" | b"endif" | b"loadtables" => {}
            b"pattern" => self.pattern_defaults.extend(parse_modifiers(args)?),
            b"subject" => self.subject_defaults.extend(parse_modifiers(args)?),
            b"newline_default" => {
                self.newline_default = 0;
                for word in args.split(|&b| is_space(b)).filter(|w| !w.is_empty()) {
                    let Some(nl) = NEWLINES
                        .iter()
                        .skip(1)
                        .position(|n| word.eq_ignore_ascii_case(n.as_bytes()))
                    else {
                        continue;
                    };
                    let nl = u32::try_from(nl + 1).unwrap_or(0);
                    if nl == NEWLINE_DEFAULT {
                        self.newline_default = 0;
                        break;
                    }
                    if self.newline_default == 0 {
                        self.newline_default = nl;
                    }
                }
            }
            b"if" => {
                let cond = args.trim_ascii();
                let (negate, cond) = match cond.split_first() {
                    Some((b'!', rest)) => (true, rest.trim_ascii_start()),
                    _ => (false, cond),
                };
                let value = match cond {
                    b"ebcdic" => false,
                    b"unicode" => true,
                    _ => return Err(format!("unsupported #if condition '{}'", lossy(cond))),
                };
                return Ok(value == negate);
            }
            _ => return Err(format!("unsupported command #{}", lossy(name))),
        }
        Ok(false)
    }

    /// Records a pattern block. `buf` holds the text after the opening
    /// delimiter, `close` the index of the closing one.
    fn pattern(&mut self, line: usize, buf: &[u8], close: usize) {
        let mut raw = buf.get(..close).unwrap_or_default().to_vec();
        let mut mods_at = close + 1;
        // A backslash right after the delimiter ends the pattern with one.
        if buf.get(mods_at) == Some(&b'\\') {
            raw.push(b'\\');
            mods_at += 1;
        }
        let modifiers = parse_modifiers(buf.get(mods_at..).unwrap_or_default()).map(|own| {
            let mut all = self.pattern_defaults.clone();
            all.extend(own);
            all
        });
        let pattern = match &modifiers {
            Ok(mods) if flag(mods, "hex") => decode_hex(&raw),
            Ok(mods) if flag(mods, "expand") => expand(&raw),
            _ => Ok(raw),
        };
        // Without `hex` or `use_length` the pattern is zero-terminated.
        let pattern = pattern.map(|mut pat| {
            let by_length = modifiers
                .as_ref()
                .is_ok_and(|m| flag(m, "hex") || flag(m, "use_length"));
            if !by_length && let Some(nul) = pat.iter().position(|&b| b == 0) {
                pat.truncate(nul);
            }
            pat
        });
        self.blocks.push(Block {
            line,
            pattern,
            modifiers,
            forbid_utf: self.forbid_utf,
            newline_default: self.newline_default,
            compile: CompileExpect::Compiled,
            subjects: Vec::new(),
        });
        self.pattern_results.push(Vec::new());
    }

    /// Classifies the compile results and checks that the parser refused
    /// exactly what pcre2test refused.
    fn finish(mut self, name: &str) -> TestFile {
        let mut errors = std::mem::take(&mut self.errors);
        for (block, results) in self.blocks.iter_mut().zip(&self.pattern_results) {
            match classify(results) {
                Ok(c) => block.compile = c,
                Err(e) => errors.push(ParseError {
                    line: block.line,
                    message: e,
                }),
            }
            if block.compile == CompileExpect::Compiled {
                for problem in [block.modifiers.as_ref().err(), block.pattern.as_ref().err()]
                    .into_iter()
                    .flatten()
                {
                    errors.push(ParseError {
                        line: block.line,
                        message: format!("{problem}, but pcre2test accepted the pattern"),
                    });
                }
                for s in &block.subjects {
                    if let Err(problem) = &s.parsed
                        && !s.expected.iter().any(|l| l.starts_with(b"** "))
                    {
                        errors.push(ParseError {
                            line: s.line,
                            message: format!("{problem}, but pcre2test accepted the subject"),
                        });
                    }
                }
            } else if matches!(block.compile, CompileExpect::Error { .. })
                && (block.modifiers.is_err() || block.pattern.is_err())
            {
                errors.push(ParseError {
                    line: block.line,
                    message: "pcre2test compiled a pattern line the parser refused".into(),
                });
            }
        }
        TestFile {
            name: name.to_string(),
            blocks: self.blocks,
            errors,
        }
    }
}

/// The compile outcome a pattern's output lines show.
fn classify(results: &[Vec<u8>]) -> Result<CompileExpect, String> {
    if let Some(diag) = results.iter().find(|l| l.starts_with(b"** ")) {
        return Ok(CompileExpect::Diagnostic(lossy(diag)));
    }
    let Some(failed) = results
        .iter()
        .find_map(|l| l.strip_prefix(b"Failed: error "))
    else {
        return Ok(CompileExpect::Compiled);
    };
    let bad = || format!("unexpected compile failure line: {}", lossy(failed));
    let text = std::str::from_utf8(failed).map_err(|_| bad())?;
    let (code, rest) = text.split_once(" at offset ").ok_or_else(bad)?;
    let (offset, message) = rest.split_once(": ").ok_or_else(bad)?;
    Ok(CompileExpect::Error {
        code: code.parse().map_err(|_| bad())?,
        offset: offset.parse().map_err(|_| bad())?,
        message: message.as_bytes().to_vec(),
    })
}

/// The `hex` modifier: hex digit pairs, with quoted literal strings, and
/// white space ignored.
fn decode_hex(raw: &[u8]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(&c) = raw.get(i) {
        i += 1;
        if is_space(c) {
            continue;
        }
        if c == b'\'' || c == b'"' {
            let rest = raw.get(i..).unwrap_or_default();
            let end = rest
                .iter()
                .position(|&d| d == c)
                .ok_or("missing closing quote in hex pattern")?;
            out.extend_from_slice(rest.get(..end).unwrap_or_default());
            i += end + 1;
            continue;
        }
        let d = raw.get(i).copied();
        i += 1;
        match (hex_digit(c), d.map(hex_digit)) {
            (Some(hi), Some(Some(lo))) => out.push((hi << 4) | lo),
            (None, _) | (_, Some(None)) => {
                return Err("unexpected non-hex-digit in hex pattern".into());
            }
            (_, None) => return Err("odd number of digits in hex pattern".into()),
        }
    }
    Ok(out)
}

fn hex_digit(c: u8) -> Option<u8> {
    char::from(c)
        .to_digit(16)
        .and_then(|d| u8::try_from(d).ok())
}

/// The `expand` modifier: `\[text]{n}` repeats `text` n times.
fn expand(raw: &[u8]) -> Result<Vec<u8>, String> {
    const MAX: usize = 1 << 26;
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        let rest = raw.get(i..).unwrap_or_default();
        if let Some(body) = rest.strip_prefix(b"\\[") {
            // The first `]{n}` that is followed by `}` closes it.
            let mut k = 0;
            let mut found = None;
            while k + 1 < body.len() {
                if body.get(k..k + 2) == Some(b"]{") {
                    let digits = body.get(k + 2..).unwrap_or_default();
                    let n = digits.iter().take_while(|b| b.is_ascii_digit()).count();
                    let mut count: u64 = 0;
                    for &d in digits.get(..n).unwrap_or_default() {
                        count = count.saturating_mul(10).saturating_add(u64::from(d - b'0'));
                    }
                    if count > u64::from(u32::MAX) {
                        return Err("pattern repeat count too large".into());
                    }
                    if digits.get(n) == Some(&b'}') {
                        if count == 0 {
                            return Err("zero repeat not allowed".into());
                        }
                        found = Some((k, count, k + 2 + n + 1));
                        break;
                    }
                }
                k += 1;
            }
            if let Some((len, count, used)) = found {
                let text = body.get(..len).unwrap_or_default();
                let total = usize::try_from(count)
                    .ok()
                    .and_then(|c| c.checked_mul(text.len()))
                    .filter(|&t| t <= MAX.saturating_sub(out.len()))
                    .ok_or("pattern repeat too large")?;
                out.try_reserve(total).map_err(|_| "out of memory")?;
                for _ in 0..count {
                    out.extend_from_slice(text);
                }
                i += 2 + used;
                continue;
            }
        }
        out.extend_from_slice(rest.get(..1).unwrap_or_default());
        i += 1;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const INPUT: &str = "\
# A comment
#forbid_utf
#pattern mark

/a(b)c/i
    abc
\\= Expect no match
    xyz

/x
y/x,newline=crlf
    xy\\=ps

/(/
    never run

#if ebcdic
/skipped/
#endif
/ab/\\
";

    const OUTPUT: &str = "\
# A comment
#forbid_utf
#pattern mark

/a(b)c/i
    abc
 0: abc
 1: b
\\= Expect no match
    xyz
No match

/x
y/x,newline=crlf
Capture group count = 0
    xy\\=ps
Partial match: xy

/(/
Failed: error 114 at offset 1: missing closing parenthesis
        here: ( |<--|
    never run

#if ebcdic
#endif
/ab/\\
Failed: error 101 at offset 3: \\ at end of pattern
";

    #[test]
    fn blocks_and_results() {
        let f = parse("t", INPUT.as_bytes(), OUTPUT.as_bytes());
        assert_eq!(f.errors, vec![]);
        assert_eq!(f.blocks.len(), 4);
        let b = &f.blocks[0];
        assert_eq!(b.line, 5);
        assert_eq!(b.pattern.as_deref(), Ok(&b"a(b)c"[..]));
        let mods = b.modifiers.as_ref().unwrap();
        assert!(flag(mods, "mark") && flag(mods, "caseless"));
        assert!(b.forbid_utf);
        assert_eq!(b.compile, CompileExpect::Compiled);
        assert_eq!(b.subjects.len(), 2);
        assert_eq!(
            b.subjects[0].expected,
            vec![b" 0: abc".to_vec(), b" 1: b".to_vec()]
        );
        assert_eq!(b.subjects[1].line, 8);
        assert_eq!(b.subjects[1].expected, vec![b"No match".to_vec()]);

        let b = &f.blocks[1];
        assert_eq!(b.pattern.as_deref(), Ok(&b"x\ny"[..]));
        assert_eq!(b.compile, CompileExpect::Compiled);
        assert_eq!(b.subjects[0].expected, vec![b"Partial match: xy".to_vec()]);
        let line = b.subjects[0].parsed.as_ref().unwrap();
        assert_eq!(line.modifiers[0].name, "ps");

        let b = &f.blocks[2];
        assert_eq!(
            b.compile,
            CompileExpect::Error {
                code: 114,
                offset: 1,
                message: b"missing closing parenthesis".to_vec()
            }
        );
        assert_eq!(b.subjects.len(), 1);

        let b = &f.blocks[3];
        assert_eq!(b.line, 20);
        assert_eq!(b.pattern.as_deref(), Ok(&b"ab\\"[..]));
        assert!(matches!(b.compile, CompileExpect::Error { code: 101, .. }));
    }

    // Negative: output that does not follow the input, and input the parser
    // refuses while pcre2test accepted it, are errors.
    #[test]
    fn errors() {
        let f = parse("t", b"/a/\n    b\n", b"/a/\n    c\n");
        assert_eq!(f.errors.len(), 1);
        assert_eq!(f.errors[0].line, 2);

        let f = parse("t", b"/a/\n    \\q\n", b"/a/\n    \\q\n");
        assert_eq!(f.errors.len(), 1);
        // pcre2test refused it too: not an error.
        let f = parse(
            "t",
            b"/a/\n    \\q\n",
            b"/a/\n    \\q\n** Unrecognized escape\n",
        );
        assert_eq!(f.errors, vec![]);
        assert!(f.blocks[0].subjects[0].parsed.is_err());

        let f = parse(
            "t",
            b"/a/i,sr\n",
            b"/a/i,sr\n** Unrecognized modifier \"sr\"\n",
        );
        assert_eq!(f.errors, vec![]);
        assert!(matches!(f.blocks[0].compile, CompileExpect::Diagnostic(_)));
        let f = parse("t", b"/a/i,sr\n", b"/a/i,sr\n");
        assert_eq!(f.errors.len(), 1);

        for (input, output) in [
            (&b"/a\n"[..], &b"/a\n"[..]),
            (b"#pop\n", b"#pop\n"),
            (b"#if jit\n", b"#if jit\n"),
            (b"abc\n", b"abc\n"),
            (b"/a/\n", b"/a/\nFailed: error x\n"),
        ] {
            assert!(!parse("t", input, output).errors.is_empty());
        }
    }

    #[test]
    fn hex_and_expand() {
        assert_eq!(decode_hex(b"41 42'cd'\"e'\"00").unwrap(), b"ABcde'\0");
        assert!(decode_hex(b"4").is_err());
        assert!(decode_hex(b"4g").is_err());
        assert!(decode_hex(b"'ab").is_err());
        assert_eq!(expand(br"a\[bc]{3}d").unwrap(), b"abcbcbcd");
        assert_eq!(expand(br"\[a]{x}").unwrap(), br"\[a]{x}");
        assert!(expand(br"\[a]{0}").is_err());
        assert!(expand(br"\[a]{99999999999}").is_err());
        assert!(expand(br"\[abc]{4000000000}").is_err());

        let f = parse("t", b"/41 00 42/hex\n", b"/41 00 42/hex\n");
        assert_eq!(f.blocks[0].pattern.as_deref(), Ok(&b"A\0B"[..]));
        let f = parse("t", b"/\\[a]{3}/expand\n", b"/\\[a]{3}/expand\n");
        assert_eq!(f.blocks[0].pattern.as_deref(), Ok(&b"aaa"[..]));
    }
}
