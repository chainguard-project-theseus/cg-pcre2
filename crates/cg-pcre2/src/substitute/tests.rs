use super::*;
use crate::options::{CASELESS, CompileOptions, DUPNAMES, MatchOptions};
use crate::{MatchState, MatchStatus};

/// `pcre2_match` into an ovector of `pairs` pairs, over a real Regex.
struct RegexMatcher<'a> {
    re: &'a Regex,
    subject: &'a [u8],
    state: MatchState,
    ovector: Vec<usize>,
    mark: Option<Vec<u8>>,
}

impl Matcher for RegexMatcher<'_> {
    fn run(&mut self, start: usize, options: u32) -> i32 {
        self.ovector.fill(UNSET);
        let opts = MatchOptions::with_options(options);
        match self.re.match_at(
            self.subject,
            start,
            &opts,
            &mut self.state,
            &mut self.ovector,
        ) {
            Ok(o) => {
                self.mark = o.mark.and_then(|m| self.re.mark(m)).map(<[u8]>::to_vec);
                match o.status {
                    MatchStatus::Matched => {
                        let pairs = self.ovector.len() / 2;
                        let set = usize::try_from(o.captures).unwrap();
                        if set > pairs {
                            0
                        } else {
                            i32::try_from(set).unwrap()
                        }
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
    fn mark(&self) -> Option<&[u8]> {
        self.mark.as_deref()
    }
}

fn compile(pattern: &str, options: u32) -> Regex {
    Regex::new(pattern.as_bytes(), &CompileOptions::with_options(options)).unwrap()
}

/// Substitutes into a buffer of `size` units preceded by nothing and
/// followed by sentinels; returns the result and the output.
fn run_sized(
    re: &Regex,
    subject: &[u8],
    options: u32,
    replacement: &[u8],
    size: usize,
    callouts: &mut Callouts<'_>,
) -> (Substituted, Vec<u8>) {
    let pairs = usize::try_from(re.capture_count()).unwrap() + 1;
    let mut m = RegexMatcher {
        re,
        subject,
        state: MatchState::new(),
        ovector: vec![UNSET; pairs * 2],
        mark: None,
    };
    let mut storage = vec![0xa5u8; size + 16];
    let req = Request {
        subject,
        start_offset: 0,
        options,
        replacement,
        existing: None,
    };
    let r = substitute(re, &req, &mut storage[..size], &mut m, callouts);
    assert!(
        storage[size..].iter().all(|&b| b == 0xa5),
        "wrote past the buffer"
    );
    let out = if r.rc >= 0 {
        assert_eq!(storage[r.length], 0, "no NUL");
        storage[..r.length].to_vec()
    } else {
        Vec::new()
    };
    (r, out)
}

fn sub(re: &Regex, subject: &str, options: u32, replacement: &str) -> (i32, String) {
    let (r, out) = run_sized(
        re,
        subject.as_bytes(),
        options,
        replacement.as_bytes(),
        256,
        &mut Callouts::default(),
    );
    if r.rc < 0 {
        return (r.rc, r.length.to_string());
    }
    (r.rc, String::from_utf8(out).unwrap())
}

const X: u32 = SUBSTITUTE_EXTENDED;
const G: u32 = SUBSTITUTE_GLOBAL;

fn ok(rc: i32, s: &str) -> (i32, String) {
    (rc, s.to_string())
}

#[test]
fn group_references() {
    let re = compile("a(b)c(d)?e", 0);
    assert_eq!(
        sub(&re, "xabcdey", 0, "<$1|${2}|$0|$&>"),
        ok(1, "x<b|d|abcde|abcde>y")
    );
    assert_eq!(
        sub(&re, "xabcdey", 0, "$$[$`|$'|$_]"),
        ok(1, "x$[x|y|xabcdey]y")
    );
    assert_eq!(sub(&re, "xabcey", 0, "[$+]"), ok(1, "x[b]y"));
    assert_eq!(sub(&re, "abcde abcde", G, "<$2>"), ok(2, "<d> <d>"));
    let re = compile("(?<first>a)(?<second>b)?", 0);
    assert_eq!(sub(&re, "ab", 0, "$second${first}$<second>"), ok(1, "bab"));
    assert_eq!(sub(&re, "ab", X, r"\g<second>\g<1>\g<0>\2"), ok(1, "baabb"));
    let re = compile("(?<n>a)|(?<n>b)", DUPNAMES);
    assert_eq!(sub(&re, "b", 0, "[$n]"), ok(1, "[b]"));
    assert_eq!(sub(&re, "a", 0, "[$n]"), ok(1, "[a]"));
}

#[test]
fn extended_syntax() {
    let re = compile("(a)(b)?", 0);
    assert_eq!(
        sub(&re, "a", X, r"\x41\x{42}\o{103}\104\n\$\\\cA"),
        ok(1, "ABCD\n$\\\x01")
    );
    assert_eq!(sub(&re, "a", X, r"\Q$1\E$1"), ok(1, "$1a"));
    assert_eq!(sub(&re, "a", X, "${2:-none}|${1:-none}"), ok(1, "none|a"));
    assert_eq!(
        sub(&re, "a", X, "${2:+set:unset}|${1:+set:unset}|${2:+x}"),
        ok(1, "unset|set|")
    );
    assert_eq!(sub(&re, "ab", X, "${1:+<${2:+$2:no}>}"), ok(1, "<b>"));
    assert_eq!(sub(&re, "a", X, r"${1:+a\}b:c}"), ok(1, "a}b"));
    assert_eq!(sub(&re, "a", 0, r"\x41"), ok(1, r"\x41"));
    // \Q carries over to the next substitution, as upstream.
    assert_eq!(sub(&re, "aa", X | G, r"[\Q$1]"), ok(2, r"[$1][\Q$1]"));
}

#[test]
fn case_forcing() {
    let re = compile(r"(\w+) (\w+)", 0);
    assert_eq!(
        sub(&re, "hello WORLD", X, r"\U$1\E \L$2"),
        ok(1, "HELLO world")
    );
    assert_eq!(
        sub(&re, "hello WORLD", X, r"\u$1 \l$2"),
        ok(1, "Hello wORLD")
    );
    assert_eq!(
        sub(&re, "hELLO wORLD", X, r"\u\L$1 \l\U$2"),
        ok(1, "Hello wORLD")
    );
    // \l\U at the very end is two separate items, as upstream.
    assert_eq!(sub(&re, "a b", X, r"\l\U"), ok(1, ""));
    // UTF: upstream's "other case" rule, not the Unicode mappings:
    // U+00DF uppercases to U+1E9E, the Dz digraph U+01C5 (Lt) changes
    // to U+01C6 whichever way, and Σ lowercases to σ.
    let re = compile("(.)(.)(.)", crate::options::UTF);
    assert_eq!(sub(&re, "ßǅΣ", X, r"\U$1$2\L$3"), ok(1, "ẞǆσ"));
    assert_eq!(sub(&re, "ßǅΣ", X, r"\L$1$2"), ok(1, "ßǆ"));
    assert_eq!(sub(&re, "ǈǋx", X, r"\u$1$2"), ok(1, "ǉǋ"));
    // Without UTF but with UCP, a result above 0xff is truncated to
    // one code unit, as upstream does: µ (0xb5) changes to U+03BC and
    // ÿ (0xff) to U+0178.
    let re = compile("(.)", crate::options::UCP);
    let (r, out) = run_sized(
        &re,
        b"\xb5\xff",
        X | G,
        br"\U$1",
        16,
        &mut Callouts::default(),
    );
    assert_eq!((r.rc, out), (2, vec![0xbc, b'x']));
    // Without UTF or UCP, characters above 127 use the tables (the
    // default C-locale tables leave them alone).
    let re = compile("(.)", 0);
    let (r, out) = run_sized(&re, b"\xb5", X, br"\U$1", 16, &mut Callouts::default());
    assert_eq!((r.rc, out), (1, vec![0xb5]));
}

/// Compiles `pattern` with `tables` (as `pcre2_set_character_tables`
/// gives them) or the built-in block.
fn compile_with(pattern: &str, tables: Option<[u8; crate::tables::TABLES_LENGTH]>) -> Regex {
    let co = CompileOptions {
        tables: tables.map(std::sync::Arc::new),
        ..CompileOptions::default()
    };
    Regex::new(pattern.as_bytes(), &co).unwrap()
}

/// #797: substitution reads the caller's tables, not the built-in block.
/// The tables make 0xb5 a lower-case word character whose other case is
/// 0xc5; the built-in C-locale block leaves both alone.
#[test]
fn caller_tables() {
    use crate::tables::{
        CBITS_OFFSET, CTYPE_LCLETTER, CTYPE_LETTER, CTYPE_WORD, CTYPES_OFFSET, Cbit,
        DEFAULT_TABLES, FCC_OFFSET, LCC_OFFSET,
    };
    let mut t = DEFAULT_TABLES;
    t[LCC_OFFSET + 0xc5] = 0xb5;
    t[FCC_OFFSET + 0xb5] = 0xc5;
    t[FCC_OFFSET + 0xc5] = 0xb5;
    t[CTYPES_OFFSET + 0xb5] |= CTYPE_LETTER | CTYPE_LCLETTER | CTYPE_WORD;
    t[CTYPES_OFFSET + 0xc5] |= CTYPE_LETTER | CTYPE_WORD;
    for (class, c) in [
        (Cbit::Lower, 0xb5usize),
        (Cbit::Upper, 0xc5),
        (Cbit::Word, 0xb5),
        (Cbit::Word, 0xc5),
    ] {
        t[CBITS_OFFSET + class as usize + c / 8] |= 1 << (c % 8);
    }
    let run = |re: &Regex, subject: &[u8], rep: &[u8]| {
        let (r, out) = run_sized(re, subject, X | G, rep, 16, &mut Callouts::default());
        (r.rc, out)
    };
    let default = compile_with("(?<a>.)", None);
    let caller = compile_with("(?<a>.)", Some(t));
    // Case forcing reads cbits (is it already that case?) and fcc (its
    // other case).
    assert_eq!(run(&default, b"\xb5\xc5", br"\U$1"), (2, vec![0xb5, 0xc5]));
    assert_eq!(run(&caller, b"\xb5\xc5", br"\U$1"), (2, vec![0xc5, 0xc5]));
    assert_eq!(run(&default, b"\xb5\xc5", br"\L$1"), (2, vec![0xb5, 0xc5]));
    assert_eq!(run(&caller, b"\xb5\xc5", br"\L$1"), (2, vec![0xb5, 0xb5]));
    // A group name runs over word characters (ctypes): with the built-in
    // block `$a\xb5` is group `a` then 0xb5; with the caller's it names
    // the unknown group `a\xb5`.
    assert_eq!(run(&default, b"x", b"$a\xb5"), (1, vec![b'x', 0xb5]));
    assert_eq!(
        run(&caller, b"x", b"$a\xb5"),
        (codes::ERROR_NOSUBSTRING, Vec::new())
    );
}

#[test]
fn options() {
    let re = compile("(a)(x)?", 0);
    assert_eq!(sub(&re, "ab", 0, "[$2]"), (codes::ERROR_UNSET, "3".into()));
    assert_eq!(sub(&re, "ab", SUBSTITUTE_UNSET_EMPTY, "[$2]"), ok(1, "[]b"));
    assert_eq!(
        sub(&re, "ab", 0, "[$5]"),
        (codes::ERROR_NOSUBSTRING, "3".into())
    );
    assert_eq!(
        sub(&re, "ab", SUBSTITUTE_UNKNOWN_UNSET, "[$5]"),
        (codes::ERROR_UNSET, "3".into())
    );
    let both = SUBSTITUTE_UNKNOWN_UNSET | SUBSTITUTE_UNSET_EMPTY;
    assert_eq!(sub(&re, "ab", both, "[$5${nosuch}$99]"), ok(1, "[]b"));
    assert_eq!(
        sub(&re, "ab", SUBSTITUTE_LITERAL | X, r"$1\n"),
        ok(1, r"$1\nb")
    );
    assert_eq!(
        sub(&re, "xaya", G | SUBSTITUTE_REPLACEMENT_ONLY, "<$1>"),
        ok(2, "<a><a>")
    );
    assert_eq!(sub(&re, "zzz", G, "q"), ok(0, "zzz"));
    let re = compile("x*", 0);
    assert_eq!(sub(&re, "abc", G, "-"), ok(4, "-a-b-c-"));
    assert_eq!(sub(&re, "xxa", G, "-"), ok(3, "--a-"));
    let re = compile("a", CASELESS);
    assert_eq!(sub(&re, "AbA", G, "$0$0"), ok(2, "AAbAA"));
}

// Negative: every buffer size below the one needed is NOMEMORY, with
// the needed length under OVERFLOW_LENGTH and PCRE2_UNSET without, and
// nothing is written past the buffer (run_sized checks).
#[test]
fn every_short_buffer() {
    let re = compile("b", 0);
    for (replacement, want) in [
        (&br"XYZ"[..], &b"aXYZcaXYZc"[..]),
        (br"\Uxyz", b"aXYZcaXYZc"),
        (br"\u\Lxyz", b"aXyzcaXyzc"),
    ] {
        let needed = want.len() + 1;
        let (r, out) = run_sized(
            &re,
            b"abcabc",
            G | X,
            replacement,
            needed,
            &mut Callouts::default(),
        );
        assert_eq!((r.rc, &out[..]), (2, want));
        for size in 0..needed {
            let opts = G | X | SUBSTITUTE_OVERFLOW_LENGTH;
            let (r, _) = run_sized(
                &re,
                b"abcabc",
                opts,
                replacement,
                size,
                &mut Callouts::default(),
            );
            assert_eq!(
                (r.rc, r.length),
                (codes::ERROR_NOMEMORY, needed),
                "size {size}"
            );
            let (r, _) = run_sized(
                &re,
                b"abcabc",
                G | X,
                replacement,
                size,
                &mut Callouts::default(),
            );
            assert_eq!(
                (r.rc, r.length),
                (codes::ERROR_NOMEMORY, UNSET),
                "size {size}"
            );
        }
    }
}

// Negative: replacement syntax errors return upstream's code and the
// offset in the replacement.
#[test]
fn bad_replacements() {
    let re = compile("(a)", 0);
    let cases: &[(&str, u32, i32, usize)] = &[
        ("ab$", 0, codes::ERROR_BADREPLACEMENT, 3),
        ("a${1", 0, codes::ERROR_REPMISSINGBRACE, 4),
        ("a$bad", 0, codes::ERROR_NOSUBSTRING, 5),
        ("$12", 0, codes::ERROR_NOSUBSTRING, 2),
        ("$<1>", 0, codes::ERROR_NOSUBSTRING, 4),
        ("${*MARKX}", 0, codes::ERROR_BADREPLACEMENT, 9),
        ("$+{x}", 0, codes::ERROR_BADREPLACEMENT, 1),
        ("${1:x}", X, codes::ERROR_BADSUBSTITUTION, 4),
        ("${1:+a", X, codes::ERROR_REPMISSINGBRACE, 6),
        (r"x\d", X, codes::ERROR_BADREPESCAPE, 3),
        (r"\x{}", X, codes::ERROR_BADREPESCAPE, 3),
        (r"\o{8}", X, codes::ERROR_BADREPESCAPE, 4),
        (r"\g<1", X, codes::ERROR_BADREPESCAPE, 4),
        (r"\g<99999>", X, codes::ERROR_BADREPESCAPE, 2),
        (r"\cA\c", X, codes::ERROR_BADREPESCAPE, 5),
        (r"\400", X, codes::ERROR_BADREPESCAPE, 4),
        (r"\N{U+41}", X, codes::ERROR_BADREPESCAPE, 8),
        (r"${1:-\d}", X, codes::ERROR_BADREPESCAPE, 7),
    ];
    for &(rep, opts, rc, at) in cases {
        assert_eq!(sub(&re, "a", opts, rep), (rc, at.to_string()), "{rep}");
    }
    let deep = format!("{}x{}", "${1:+".repeat(11), "}".repeat(11));
    assert_eq!(
        sub(&re, "a", X, &deep),
        (codes::ERROR_BADREPLACEMENT, "57".into())
    );
    let ten = format!("{}x{}", "${1:+".repeat(10), "}".repeat(10));
    assert_eq!(sub(&re, "a", X, &ten), ok(1, "x"));
    let long = format!("${{{}}}", "n".repeat(129));
    assert_eq!(
        sub(&re, "a", 0, &long),
        (codes::ERROR_BADREPLACEMENT, "131".into())
    );
    // A UTF error in the replacement: its code and offset.
    let re = compile("a", crate::options::UTF);
    let (r, _) = run_sized(&re, b"a", 0, b"x\xff", 16, &mut Callouts::default());
    assert_eq!(
        (r.rc, r.length, r.utf_error_offset),
        (codes::ERROR_UTF8_ERR21, UNSET, Some(1))
    );
    // Negative: partial matching needs REPLACEMENT_ONLY; a bad offset.
    let (r, _) = run_sized(&re, b"a", PARTIAL_SOFT, b"x", 16, &mut Callouts::default());
    assert_eq!(r.rc, codes::ERROR_BADOPTION);
}

/// A matcher with a scripted ovector, return code and mark.
struct Scripted {
    results: Vec<(i32, Vec<usize>)>,
    ovector: Vec<usize>,
    mark: Option<&'static [u8]>,
    runs: usize,
}

impl Matcher for Scripted {
    fn run(&mut self, _start: usize, _options: u32) -> i32 {
        let (rc, ov) = self
            .results
            .get(self.runs)
            .cloned()
            .unwrap_or((codes::ERROR_NOMATCH, vec![]));
        self.runs += 1;
        if !ov.is_empty() {
            self.ovector = ov;
        }
        rc
    }
    fn ovector(&self) -> &[usize] {
        &self.ovector
    }
    fn mark(&self) -> Option<&[u8]> {
        self.mark
    }
}

fn scripted(
    re: &Regex,
    results: Vec<(i32, Vec<usize>)>,
    mark: Option<&'static [u8]>,
    subject: &[u8],
    options: u32,
    replacement: &[u8],
) -> (Substituted, Vec<u8>) {
    let mut m = Scripted {
        results,
        ovector: vec![UNSET; 4],
        mark,
        runs: 0,
    };
    let mut buf = [0u8; 64];
    let req = Request {
        subject,
        start_offset: 0,
        options,
        replacement,
        existing: None,
    };
    let r = substitute(re, &req, &mut buf, &mut m, &mut Callouts::default());
    let out = if r.rc >= 0 {
        buf[..r.length].to_vec()
    } else {
        vec![]
    };
    (r, out)
}

#[test]
fn marks_and_odd_matches() {
    let re = compile("(a)", 0);
    // ${*MARK} and $*MARK, case-forced too.
    let (r, out) = scripted(
        &re,
        vec![(2, vec![0, 1, 0, 1])],
        Some(b"pear"),
        b"ab",
        X,
        br"${*MARK}-\U$*MARK",
    );
    assert_eq!((r.rc, &out[..]), (1, &b"pear-PEARb"[..]));
    let (r, out) = scripted(
        &re,
        vec![(2, vec![0, 1, 0, 1])],
        None,
        b"ab",
        0,
        b"<${*MARK}>",
    );
    assert_eq!((r.rc, &out[..]), (1, &b"<>b"[..]));
    // rc 0 (ovector too small) counts as all pairs set.
    let (r, out) = scripted(&re, vec![(0, vec![0, 1, 0, 1])], None, b"ab", 0, b"$1");
    assert_eq!((r.rc, &out[..]), (1, &b"ab"[..]));
    // Negative: \K ending a match before its start, or starting it
    // before the start offset.
    let (r, _) = scripted(
        &re,
        vec![(1, vec![1, 0, UNSET, UNSET])],
        None,
        b"ab",
        0,
        b"x",
    );
    assert_eq!(r.rc, codes::ERROR_BADSUBSPATTERN);
    // Negative: a global match that does not advance is refused, not
    // looped on.
    let again = vec![(1, vec![0, 1, UNSET, UNSET]), (1, vec![0, 1, UNSET, UNSET])];
    let (r, _) = scripted(&re, again, None, b"ab", G, b"x");
    assert_eq!(r.rc, codes::ERROR_BADSUBSPATTERN);
    let stuck = vec![(1, vec![1, 1, UNSET, UNSET]), (1, vec![1, 1, UNSET, UNSET])];
    let (r, _) = scripted(&re, stuck, None, b"ab", G, b"x");
    assert_eq!(r.rc, codes::ERROR_INTERNAL_DUPMATCH);
    // A match error ends the substitution with its code.
    let (r, _) = scripted(
        &re,
        vec![(codes::ERROR_MATCHLIMIT, vec![])],
        None,
        b"ab",
        0,
        b"x",
    );
    assert_eq!((r.rc, r.length), (codes::ERROR_MATCHLIMIT, UNSET));
    // An ovector without room for the groups: $+ is UNAVAILABLE.
    let mut m = Scripted {
        results: vec![(1, vec![0, 1])],
        ovector: vec![UNSET; 2],
        mark: None,
        runs: 0,
    };
    let req = Request {
        subject: b"ab",
        start_offset: 0,
        options: 0,
        replacement: b"$+",
        existing: None,
    };
    let r = substitute(&re, &req, &mut [0u8; 8], &mut m, &mut Callouts::default());
    assert_eq!((r.rc, r.length), (codes::ERROR_UNAVAILABLE, 2));
}

#[test]
fn existing_match() {
    let re = compile("(b)", 0);
    let mut m = Scripted {
        results: vec![],
        ovector: vec![1, 2, 1, 2],
        mark: None,
        runs: 0,
    };
    let req = Request {
        subject: b"abc",
        start_offset: 0,
        options: SUBSTITUTE_MATCHED,
        replacement: b"[$1]",
        existing: Some(2),
    };
    let mut buf = [0u8; 16];
    let r = substitute(&re, &req, &mut buf, &mut m, &mut Callouts::default());
    assert_eq!((r.rc, &buf[..r.length]), (1, &b"a[b]c"[..]));
    assert_eq!(m.runs, 0, "the existing match is used, not rerun");
}

#[test]
fn substitute_callout() {
    let re = compile("(.)", 0);
    let mut seen = Vec::new();
    let mut cb = |b: &CalloutBlock<'_>| {
        seen.push((
            b.subscount,
            b.output_offsets,
            b.oveccount,
            b.output.to_vec(),
        ));
        match b.subscount {
            2 => 1,
            3 => -1,
            _ => 0,
        }
    };
    let mut callouts = Callouts {
        substitute: Some(&mut cb),
        case: None,
    };
    let (r, out) = run_sized(&re, b"abcde", G, b"<$1>", 64, &mut callouts);
    assert_eq!((r.rc, &out[..]), (3, &b"<a>bcde"[..]));
    assert_eq!(seen.len(), 3);
    assert_eq!(seen[0], (1, [0, 3], 2, b"<a>".to_vec()));
    assert_eq!(seen[1], (2, [3, 6], 2, b"<a><b>".to_vec()));
    // Overflowed: not called; the length assumes the larger result.
    seen.clear();
    let mut cb2 = |_: &CalloutBlock<'_>| 1;
    let mut callouts = Callouts {
        substitute: Some(&mut cb2),
        case: None,
    };
    let opts = G | SUBSTITUTE_OVERFLOW_LENGTH;
    let (r, _) = run_sized(&re, b"abcde", opts, b"", 0, &mut callouts);
    assert_eq!((r.rc, r.length), (codes::ERROR_NOMEMORY, 6));
}

/// A case callout that copies its input first (it may overlap the
/// output) and doubles upper-cased letters.
fn doubling(buf: &mut [u8], input: CaseInput<'_>, out: Range<usize>, to_case: i32) -> usize {
    let src: Vec<u8> = match input {
        CaseInput::InPlace { start, len } => buf[start..start + len].to_vec(),
        CaseInput::Copy(b) => b.to_vec(),
    };
    let mut result = Vec::new();
    for (i, &c) in src.iter().enumerate() {
        let up = to_case == CASE_UPPER || (to_case == CASE_TITLE_FIRST && i == 0);
        if c == b'!' {
            return usize::MAX;
        }
        if up && c.is_ascii_lowercase() {
            result.extend([c.to_ascii_uppercase(); 2]);
        } else if up {
            result.push(c);
        } else {
            result.push(c.to_ascii_lowercase());
        }
    }
    if result.len() <= out.len() {
        buf[out.start..out.start + result.len()].copy_from_slice(&result);
    }
    result.len()
}

#[test]
fn case_callout() {
    let re = compile(r"(\w+) (\w+)", 0);
    let mut f = doubling;
    let mut run = |rep: &[u8], size: usize, opts: u32| {
        let mut callouts = Callouts {
            substitute: None,
            case: Some(&mut f),
        };
        run_sized(&re, b"ab cd", X | opts, rep, size, &mut callouts)
    };
    let (r, out) = run(br"\U$1\E-\u$2-\l\UXy-\u\LAB", 64, 0);
    assert_eq!((r.rc, &out[..]), (1, &b"AABB-CCd-xYY-Ab"[..]));
    // Overflowed: a guess at the growth, then the exact retry fits.
    let opts = SUBSTITUTE_OVERFLOW_LENGTH;
    let (r, _) = run(br"\U$1", 1, opts);
    assert_eq!((r.rc, r.length), (codes::ERROR_NOMEMORY, 13));
    let (r, out) = run(br"\U$1", 13, opts);
    assert_eq!((r.rc, &out[..]), (1, &b"AABB"[..]));
    // Negative: every short buffer, with a callout that grows text.
    for size in 0..5 {
        let (r, _) = run(br"\U$1", size, opts);
        assert_eq!(r.rc, codes::ERROR_NOMEMORY, "size {size}");
    }
    // Negative: a failing callout is REPLACECASE.
    let (r, _) = run(br"\U!", 64, 0);
    assert_eq!((r.rc, r.length), (codes::ERROR_REPLACECASE, UNSET));
}

#[test]
fn ord2utf_matches_rust() {
    let mut buf = [0u8; 6];
    for c in ['a', '\u{e9}', '\u{20ac}', '\u{1f600}', '\u{10ffff}'] {
        let n = ord2utf(u32::from(c), &mut buf);
        let mut want = [0u8; 4];
        assert_eq!(&buf[..n], c.encode_utf8(&mut want).as_bytes());
    }
    assert_eq!(ord2utf(0xd800, &mut buf), 3);
    assert_eq!(&buf[..3], b"\xed\xa0\x80");
}

#[test]
fn next_match_rules() {
    assert_eq!(next_match(-1, 0, (0, 1), 5), Next::Done);
    assert_eq!(
        next_match(1, 0, (1, 3), 5),
        Next::At {
            start: 3,
            options: 0
        }
    );
    assert_eq!(
        next_match(1, 2, (2, 2), 5),
        Next::At {
            start: 2,
            options: NOTEMPTY_ATSTART
        }
    );
    assert_eq!(next_match(1, 5, (5, 5), 5), Next::Done);
    // \K in a lookbehind: a non-empty match ending at the start.
    assert_eq!(next_match(1, 2, (0, 2), 5), Next::Bump { offset: 2 });
    assert_eq!(next_match(1, 5, (3, 5), 5), Next::Done);
}

#[test]
fn bumpalong_rules() {
    assert_eq!(bumpalong(b"a\r\nb", 1, NEWLINE_CRLF, false), 3);
    assert_eq!(bumpalong(b"a\r\nb", 1, NEWLINE_ANYCRLF, false), 3);
    assert_eq!(bumpalong(b"a\r\nb", 1, 2, false), 2);
    assert_eq!(bumpalong("é!".as_bytes(), 0, 2, true), 2);
    assert_eq!(bumpalong("é!".as_bytes(), 0, 2, false), 1);
    // Negative: never past the end, even on a truncated sequence.
    assert_eq!(bumpalong(b"\xe2\x82", 0, 2, true), 2);
}
