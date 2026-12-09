//! The safe API at the 16- and 32-bit widths (#183, design 4.9 rule 5):
//! `Regex<u16>` and `Regex<u32>` compile and match end to end, with the
//! name, mark and callout string tables in the width's code units.
//!
//! The match table is drawn from upstream's testinput11 (non-UTF) and
//! testinput12 (UTF-16 and UTF-32), with the ovectors, marks and error
//! codes testoutput11-16/-32 and testoutput12-16/-32 give. Then the name
//! table layouts, callouts, serialization across widths, and the linear
//! engine gate (design 4.9 rule 6).
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::codes;
use cg_pcre2::options::{
    CASELESS, CG_PCRE2_EXTRA_NO_LINEAR, DUPNAMES, NO_AUTO_POSSESS, NO_START_OPTIMIZE, NO_UTF_CHECK,
    UCP, UNSET, UTF,
};
use cg_pcre2::serialize;
use cg_pcre2::vm::{CalloutBlock, CalloutHandler, CodeUnit};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};

// ---- Helpers ----

/// The code units of `values` at `U`'s width: in UTF mode a character is
/// encoded (UTF-8, a surrogate pair above 0xffff in UTF-16); every other
/// value is one unit (a lone surrogate stays one, so subjects can be
/// invalid on purpose).
fn units<U: CodeUnit>(values: &[u32], utf: bool) -> Vec<U> {
    let mut out = Vec::new();
    for &v in values {
        if utf && let Some(c) = char::from_u32(v) {
            U::encode_utf(c, &mut out);
        } else {
            out.push(U::from_value(v).unwrap_or_else(|| panic!("{v:#x} does not fit")));
        }
    }
    out
}

/// A pattern written in ASCII (escapes stand for everything else).
fn pat<U: CodeUnit>(text: &str) -> Vec<U> {
    let values: Vec<u32> = text.chars().map(u32::from).collect();
    units(&values, false)
}

fn compile<U: CodeUnit>(pattern: &str, options: u32) -> Regex<U> {
    Regex::new(&pat::<U>(pattern), &CompileOptions::with_options(options))
        .unwrap_or_else(|e| panic!("{pattern:?} at {:?}: {e:?}", U::WIDTH))
}

/// What a match gives: the ovector pairs written (group 0 first), or no
/// match, or the error code and its offset.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Got {
    Match(Vec<usize>),
    NoMatch,
    Error(i32, usize),
}

fn run<U: CodeUnit>(re: &Regex<U>, subject: &[U], start: usize, options: u32) -> Got {
    let mut st = MatchState::new();
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    match re.match_at(
        subject,
        start,
        &MatchOptions::with_options(options),
        &mut st,
        &mut ov,
    ) {
        Ok(o) if o.status == MatchStatus::Matched => {
            ov.truncate(2 * o.captures as usize);
            Got::Match(ov)
        }
        Ok(o) => {
            assert_eq!(o.status, MatchStatus::NoMatch);
            Got::NoMatch
        }
        Err(e) => Got::Error(e.code, e.offset),
    }
}

use Got::{Error, Match, NoMatch};

/// One line of the table: a pattern, its compile options, a subject (as
/// values, see [`units`]), the start offset, the match options and what
/// the 16- and 32-bit libraries give.
struct Case {
    pattern: &'static str,
    options: u32,
    subject: &'static [u32],
    start: usize,
    match_options: u32,
    w16: Got,
    w32: Got,
}

const fn case(
    pattern: &'static str,
    options: u32,
    subject: &'static [u32],
    start: usize,
    match_options: u32,
) -> (&'static str, u32, &'static [u32], usize, u32) {
    (pattern, options, subject, start, match_options)
}

fn both(c: (&'static str, u32, &'static [u32], usize, u32), got: Got) -> Case {
    each(c, got.clone(), got)
}

fn each(c: (&'static str, u32, &'static [u32], usize, u32), w16: Got, w32: Got) -> Case {
    Case {
        pattern: c.0,
        options: c.1,
        subject: c.2,
        start: c.3,
        match_options: c.4,
        w16,
        w32,
    }
}

const A: u32 = 0x41;
const X: u32 = 0x58;

/// The table. Subjects are leaked so the rows stay `'static`.
fn table() -> Vec<Case> {
    let leak = |v: Vec<u32>| -> &'static [u32] { Vec::leak(v) };
    let mark_name = "0123456789ABCDEF".repeat(16);
    let mark_pattern: &'static str = String::leak(format!("(*:{mark_name})XX"));
    let a123 = leak(vec![0x61, 0x123, 0x61, 0x61]);
    let sup = leak(vec![0x1_0000, 0x61, 0x62]);
    vec![
        // testinput11: \h, \H and classes with them, above 0xff.
        both(
            case(
                r"\h+",
                0,
                &[0x1681, 0x200b, 0x1680, 0x2000, 0x202f, 0x3000],
                0,
                0,
            ),
            Match(vec![2, 6]),
        ),
        both(
            case(r"\h+", 0, &[0x3001, 0x2fff, 0x200a, 0xa0, 0x2000], 0, 0),
            Match(vec![2, 5]),
        ),
        both(
            case(
                r"[\h\x{dc00}]+",
                0,
                &[0x1681, 0x200b, 0x1680, 0x2000, 0x202f, 0x3000],
                0,
                0,
            ),
            Match(vec![2, 6]),
        ),
        both(
            case(
                r"\H+",
                0,
                &[0x1680, 0x180e, 0x167f, 0x1681, 0x180d, 0x180f],
                0,
                0,
            ),
            Match(vec![2, 6]),
        ),
        both(
            case(r"\H+", 0, &[0xa0, 0x3000, 0x9f, 0xa1, 0x2fff, 0x3001], 0, 0),
            Match(vec![2, 6]),
        ),
        // Caseless repeats of the largest 16-bit unit.
        both(
            case(r"^\x{ffff}+", CASELESS, &[0xffff], 0, 0),
            Match(vec![0, 1]),
        ),
        both(
            case(r"^\x{ffff}{3}", CASELESS, &[0xffff, 0xffff, 0xffff], 0, 0),
            Match(vec![0, 3]),
        ),
        both(
            case(
                r"^[\x{1234}\x{4321}]{2,4}?",
                0,
                &[0x1234, 0x1234, 0x1234],
                0,
                0,
            ),
            Match(vec![0, 2]),
        ),
        both(
            case(r"\x{ffff}", 0, &[A, 0xffff, 0x42], 0, 0),
            Match(vec![1, 2]),
        ),
        // The 16-bit library's largest character is 0xffff (error 134 at
        // the closing brace); the 32-bit library's is 0xffffffff.
        each(
            case(r"\x{10000}", 0, &[0x1_0000], 0, 0),
            Error(134, 8),
            Match(vec![0, 1]),
        ),
        each(
            case(
                r".{2,3}",
                0,
                &[0x40_0000, 0x40_0001, 0x40_0002, 0x40_0003],
                0,
                0,
            ),
            Error(0, 0),
            Match(vec![0, 3]),
        ),
        each(
            case(
                r"ab\x{80000041}z",
                0,
                &[0x61, 0x62, 0x8000_0041, 0x7a],
                0,
                0,
            ),
            Error(134, 13),
            Match(vec![0, 4]),
        ),
        each(
            case(
                r"[\x{80000000}-\x{8000000f}\x{8fffffff}]",
                0,
                &[0x8000_0002],
                0,
                0,
            ),
            Error(134, 12),
            Match(vec![0, 1]),
        ),
        each(
            case(
                r"[\x{80000000}-\x{8000000f}\x{8fffffff}]",
                0,
                &[0x7fff_ffff],
                0,
                0,
            ),
            Error(134, 12),
            NoMatch,
        ),
        both(
            case(
                r"(?i:A{1,}\6666666666)",
                0,
                leak(vec![A, 0x1b6, 0x36, 0x36, 0x36, 0x36, 0x36, 0x36, 0x36]),
                0,
                0,
            ),
            Match(vec![0, 9]),
        ),
        // A 256-unit mark name is too long for the 8-bit library only.
        both(case(mark_pattern, 0, &[X, X], 0, 0), Match(vec![0, 2])),
        // testinput12: UTF-16 and UTF-32.
        both(
            case(
                r"\x{D55c}\x{ad6d}\x{C5B4}",
                UTF,
                &[0xd55c, 0xad6d, 0xc5b4],
                0,
                0,
            ),
            Match(vec![0, 3]),
        ),
        both(
            case(r"[^ab\xC0-\xF0]", UTF, &[0xf1], 0, 0),
            Match(vec![0, 1]),
        ),
        both(
            case(r"[^ab\xC0-\xF0]", UTF, &[0x1000], 0, 0),
            Match(vec![0, 1]),
        ),
        both(case(r"[^ab\xC0-\xF0]", UTF, &[0xc0], 0, 0), NoMatch),
        both(
            case("X", UTF, &[X, X, 0xd800], 0, NO_UTF_CHECK),
            Match(vec![0, 1]),
        ),
        both(
            case("X", UTF, &[X, X, 0xdfff], 0, NO_UTF_CHECK),
            Match(vec![0, 1]),
        ),
        each(
            case("X", UTF, &[X, X, 0xd800], 0, 0),
            Error(codes::ERROR_UTF16_ERR1, 2),
            Error(codes::ERROR_UTF32_ERR1, 2),
        ),
        each(
            case("X", UTF, &[X, X, 0xdc00], 0, 0),
            Error(codes::ERROR_UTF16_ERR3, 2),
            Error(codes::ERROR_UTF32_ERR1, 2),
        ),
        each(
            case("X", UTF, &[X, X, 0xd800, 0x1234], 0, 0),
            Error(codes::ERROR_UTF16_ERR2, 2),
            Error(codes::ERROR_UTF32_ERR1, 2),
        ),
        both(case("X", UTF, &[X, X, 0xd800], 3, 0), NoMatch),
        each(
            case(r"(?<=.)X", UTF, &[X, X, 0xd800], 3, 0),
            Error(codes::ERROR_UTF16_ERR1, 2),
            Error(codes::ERROR_UTF32_ERR1, 2),
        ),
        each(
            case(
                r"(*UTF)\x{11234}",
                0,
                &[0x61, 0x62, 0x63, 0x64, 0x1_1234, 0x70, 0x71, 0x72],
                0,
                0,
            ),
            Match(vec![4, 6]),
            Match(vec![4, 5]),
        ),
        both(case("a+", UTF, a123, 1, 0), Match(vec![2, 4])),
        both(case("a+", UTF, a123, 3, 0), Match(vec![3, 4])),
        both(case("a+", UTF, a123, 4, 0), NoMatch),
        both(
            case("a+", UTF, a123, 5, 0),
            Error(codes::ERROR_BADOFFSET, 0),
        ),
        each(
            case("a", UTF, sup, 1, 0),
            Error(codes::ERROR_BADUTFOFFSET, 0),
            Match(vec![1, 2]),
        ),
        each(case("a", UTF, sup, 2, 0), Match(vec![2, 3]), NoMatch),
        each(
            case("a", UTF, sup, 4, 0),
            NoMatch,
            Error(codes::ERROR_BADOFFSET, 0),
        ),
        both(
            case(
                r"\x{212a}+",
                UTF | CASELESS,
                leak(vec![0x4b, 0x4b, 0x6b, 0x6b, 0x212a]),
                0,
                0,
            ),
            Match(vec![0, 5]),
        ),
        both(
            case(r"\h*A", UTF, &[0x2000, A, 0x42, 0x43], 0, 0),
            Match(vec![0, 2]),
        ),
        both(
            case(r"[z-\x{100}]", UTF | CASELESS, &[0x39c], 0, 0),
            Match(vec![0, 1]),
        ),
        both(
            case(r"[z-\x{100}]", UTF | CASELESS, &[0x102], 0, 0),
            NoMatch,
        ),
    ]
}

#[test]
fn match_table_from_testinput11_and_12() {
    fn check<U: CodeUnit>(c: &Case, want: &Got) {
        let pattern = pat::<U>(c.pattern);
        let utf = c.options & UTF != 0 || c.pattern.starts_with("(*UTF)");
        let re = match Regex::<U>::new(&pattern, &CompileOptions::with_options(c.options)) {
            Ok(re) => re,
            Err(e) => {
                // A row only one width compiles: the other's error.
                match want {
                    Error(code, offset) if *code > 0 => {
                        assert_eq!((e.code, e.offset), (*code, *offset), "{}", c.pattern);
                    }
                    _ => panic!("{} at {:?}: {e:?}", c.pattern, U::WIDTH),
                }
                return;
            }
        };
        let subject = units::<U>(c.subject, utf);
        let got = run(&re, &subject, c.start, c.match_options);
        assert_eq!(
            &got,
            want,
            "{} at {:?} on {:x?}",
            c.pattern,
            U::WIDTH,
            c.subject
        );
    }
    for c in table() {
        // `Error(0, 0)` marks a row a width does not run (the 32-bit
        // characters of testinput11 that pcre2test cannot give the 16-bit
        // library).
        if c.w16 != Error(0, 0) {
            check::<u16>(&c, &c.w16);
        }
        check::<u32>(&c, &c.w32);
    }
}

#[test]
fn long_mark_names_fit_the_wide_libraries() {
    let name = "0123456789ABCDEF".repeat(16);
    let pattern = format!("(*:{name})XX");
    fn check<U: CodeUnit>(pattern: &str, name: &str) {
        let re = compile::<U>(pattern, 0);
        let mut st = MatchState::new();
        let mut ov = [UNSET; 2];
        let o = re
            .match_at(
                &pat::<U>("XX"),
                0,
                &MatchOptions::default(),
                &mut st,
                &mut ov,
            )
            .expect("matches");
        assert_eq!(o.status, MatchStatus::Matched);
        let at = o.mark.expect("a mark");
        assert_eq!(re.mark(at), Some(&pat::<U>(name)[..]));
        // The length unit before the name, and a NUL after it.
        assert_eq!(re.mark_table()[at - 1].value(), 256);
        assert_eq!(re.mark_table()[at + 256].value(), 0);
    }
    check::<u16>(&pattern, &name);
    check::<u32>(&pattern, &name);
    // The 8-bit library refuses it (a mark name is at most 255 units).
    assert!(Regex::new(pattern.as_bytes(), &CompileOptions::default()).is_err());
}

// ABI-033 (#671): libpcre2 10.49's 32-bit compiler escapes a pattern unit
// at or above 0x80000000 with META_BIGVALUE (0x80050000) and copies that
// escape into a verb's name, so `(*:\x{80000044})` gives the mark
// 80050000 80000044. cg-pcre2's mark is the name as written.
#[test]
fn verb_names_keep_units_above_0x80000000() {
    let names: [&[u32]; 3] = [
        &[0x8000_0044],
        &[0x8000_0000, u32::from(b'x'), 0xffff_ffff],
        &[0x7fff_ffff],
    ];
    for name in names {
        for verb in ["(*:", "(*MARK:"] {
            let mut pattern = pat::<u32>(verb);
            pattern.extend_from_slice(name);
            pattern.extend(pat::<u32>(")"));
            let re = Regex::new(&pattern, &CompileOptions::default())
                .unwrap_or_else(|e| panic!("{verb} {name:x?}: {e:?}"));
            let mut st = MatchState::new();
            let mut ov = [UNSET; 2];
            let o = re
                .match_at(&[], 0, &MatchOptions::default(), &mut st, &mut ov)
                .expect("matches");
            assert_eq!(o.status, MatchStatus::Matched);
            let at = o.mark.expect("a mark");
            assert_eq!(re.mark(at), Some(name), "{verb} {name:x?}");
        }
    }
}

// ABI-020 (#348, #606): libpcre2 10.49's repeated class of code points at
// or above U+0100 matches an ASCII character after its first repeat, at
// 16 and 32 bits outside UTF mode too: `pcre2_match_32` matches
// `\x{100}(` at 0..2 with the `{2}` pattern. cg-pcre2's class matches only
// its members.
#[test]
fn wide_only_class_repeat_matches_no_ascii_without_utf() {
    const CLASS: &str =
        r"[\x{100}-\x{7fff}\x{d7b0}\x{f7b1}\x{7b3}\x{d7b4}\x{7b6}\x{d7b7}\x{7b9}\x{d7ba}]";
    fn check<U: CodeUnit>() {
        let rows: [(&str, &[u32], Got); 5] = [
            ("{2}", &[0x100, u32::from(b'(')], NoMatch),
            ("{2}", &[0x100, 0x7000], Match(vec![0, 2])),
            ("{3}", &[0x800, 0x7000, u32::from(b'(')], NoMatch),
            ("{3}", &[0x800, 0x7000, 0xd7b4], Match(vec![0, 3])),
            (
                "+",
                &[0x800, u32::from(b'('), u32::from(b'(')],
                Match(vec![0, 1]),
            ),
        ];
        for (repeat, subject, want) in rows {
            let pattern = format!("{CLASS}{repeat}");
            // compile() panics unless the pattern compiles.
            let re = compile::<U>(&pattern, 0);
            let got = run(&re, &units::<U>(subject, false), 0, 0);
            assert_eq!(got, want, "{repeat} on {subject:x?} at {:?}", U::WIDTH);
        }
    }
    check::<u16>();
    check::<u32>();
}

// ---- Name tables ----

/// Units as their values.
fn values<U: CodeUnit>(units: &[U]) -> Vec<u32> {
    units.iter().map(|u| u.value()).collect()
}

#[test]
fn name_tables_have_upstreams_wide_layout() {
    // `add_name_to_table()`: the group number in one unit (`PUT2` with
    // `IMM2_SIZE` 1), the name, NULs to the entry size; sorted by name.
    let want = [1, 0x61, 0, 0, 0, 2, 0x62, 0x63, 0x64, 0];
    let r16 = compile::<u16>("(?<a>.)(?<bcd>.)", 0);
    assert_eq!(r16.info().name_entry_size, 5);
    assert_eq!(r16.info().name_count, 2);
    assert_eq!(values(r16.name_table()), want);
    let r32 = compile::<u32>("(?<a>.)(?<bcd>.)", 0);
    assert_eq!(r32.info().name_entry_size, 5);
    assert_eq!(values(r32.name_table()), want);
    // The 8-bit library: two big-endian bytes for the number.
    let r8 = compile::<u8>("(?<a>.)(?<bcd>.)", 0);
    assert_eq!(r8.info().name_entry_size, 6);
    assert_eq!(r8.name_table(), b"\x00\x01a\0\0\0\x00\x02bcd\0");

    // Duplicate names: one entry per group, in group order, among the
    // names in sorted order.
    let p = "(?<n>a)|(?<n>b)|(?<m>c)";
    let want = [3, 0x6d, 0, 1, 0x6e, 0, 2, 0x6e, 0];
    assert_eq!(values(compile::<u16>(p, DUPNAMES).name_table()), want);
    assert_eq!(values(compile::<u32>(p, DUPNAMES).name_table()), want);
    assert_eq!(
        compile::<u8>(p, DUPNAMES).name_table(),
        b"\x00\x03m\0\x00\x01n\0\x00\x02n\0"
    );

    // `names()` reads either layout.
    let names: Vec<(u16, Vec<u32>)> = r16.names().map(|(g, n)| (g, values(n))).collect();
    assert_eq!(names, [(1, vec![0x61]), (2, vec![0x62, 0x63, 0x64])]);
    let names: Vec<(u16, Vec<u32>)> = r32.names().map(|(g, n)| (g, values(n))).collect();
    assert_eq!(names, [(1, vec![0x61]), (2, vec![0x62, 0x63, 0x64])]);
    let names: Vec<(u16, &[u8])> = r8.names().collect();
    assert_eq!(names, [(1, &b"a"[..]), (2, &b"bcd"[..])]);
}

#[test]
fn group_numbers_above_255_and_wide_names() {
    // 300 groups, the last one named with a character above 0xff.
    let mut p = "()".repeat(299);
    p.push_str(r"(?<\x{100}>x)");
    let p: String = p.replace(r"\x{100}", "\u{100}");
    fn check<U: CodeUnit>(p: &str) {
        let values: Vec<u32> = p.chars().map(u32::from).collect();
        let re = Regex::<U>::new(&units(&values, true), &CompileOptions::with_options(UTF))
            .expect("compiles");
        let names: Vec<(u16, Vec<u32>)> = re.names().map(|(g, n)| (g, values_of(n))).collect();
        assert_eq!(names, [(300, vec![0x100])]);
        assert_eq!(values_of(re.name_table()), [300, 0x100, 0]);
    }
    fn values_of<U: CodeUnit>(u: &[U]) -> Vec<u32> {
        values(u)
    }
    check::<u16>(&p);
    check::<u32>(&p);
}

// ---- Callouts ----

struct Record<U> {
    seen: Vec<(u32, Option<Vec<u32>>, usize)>,
    _unit: std::marker::PhantomData<U>,
}

impl<U: CodeUnit> CalloutHandler<U> for Record<U> {
    fn callout(&mut self, block: &CalloutBlock<'_, U>) -> i32 {
        self.seen.push((
            block.number,
            block.string.map(|s| values(s)),
            block.current_position,
        ));
        0
    }
}

#[test]
fn callouts_and_their_string_table_are_in_the_width() {
    fn check<U: CodeUnit>() {
        let p = "\u{100}(?C1)b(?C{x\u{101}})c";
        let values_p: Vec<u32> = p.chars().map(u32::from).collect();
        let re = Regex::<U>::new(&units(&values_p, true), &CompileOptions::with_options(UTF))
            .expect("compiles");
        let points = re.callouts();
        assert_eq!(points.len(), 2);
        assert_eq!(points[0].number, 1);
        assert_eq!(
            points[1].string.as_deref().map(values),
            Some(vec![0x78, 0x101])
        );
        // Opening delimiter, text, NUL; in code units of the width.
        assert_eq!(values(re.callout_string_table()), [0x7b, 0x78, 0x101, 0]);
        assert_eq!(re.callout_string_start(0), None);
        assert_eq!(re.callout_string_start(1), Some(1));

        let mut rec = Record::<U> {
            seen: Vec::new(),
            _unit: std::marker::PhantomData,
        };
        let subject: Vec<U> = units(&[0x100, 0x62, 0x63], true);
        let mut st = MatchState::new();
        let mut ov = [UNSET; 2];
        let o = re
            .match_with_callout(
                &subject,
                0,
                &MatchOptions::default(),
                &mut st,
                &mut ov,
                Some(&mut rec),
            )
            .expect("matches");
        assert_eq!(o.status, MatchStatus::Matched);
        assert_eq!(ov, [0, 3]);
        assert_eq!(rec.seen, [(1, None, 1), (0, Some(vec![0x78, 0x101]), 2)]);
    }
    check::<u16>();
    check::<u32>();
}

// A one-unit character tested at a surrogate pair inspects the pair's
// first unit alone, as libpcre2-16 10.49's `OP_CHAR` does (pcre2test -16
// `allusedtext` gives `rightchar` 2 for both patterns on `x\x{10000}`);
// at 32 bits the character is one unit. The callout makes the VM run.
#[test]
fn a_one_unit_character_inspects_one_unit_of_a_pair() {
    fn check<U: CodeUnit>() {
        for pattern in [r"(?C1)(?:.{0,1}?a|)", r"(?C1)(?:.{0,1}?\x{e9}|)"] {
            let re = compile::<U>(pattern, UTF);
            let mut rec = Record::<U> {
                seen: Vec::new(),
                _unit: std::marker::PhantomData,
            };
            let subject: Vec<U> = units(&[0x78, 0x1_0000], true);
            let mut ov = [UNSET; 2];
            let o = re
                .match_with_callout(
                    &subject,
                    0,
                    &MatchOptions::default(),
                    &mut MatchState::new(),
                    &mut ov,
                    Some(&mut rec),
                )
                .expect("matches");
            assert_eq!(o.status, MatchStatus::Matched);
            assert_eq!(ov, [0, 0]);
            assert_eq!(
                o.rightchar,
                2,
                "{pattern} at {:?}: rightchar: got = {}, wanted = 2",
                U::WIDTH,
                o.rightchar
            );
        }
    }
    check::<u16>();
    check::<u32>();
}

// ---- Serialization ----

#[test]
fn serialization_round_trips_at_each_width() {
    fn check<U: CodeUnit>(width: u32) {
        let a = compile::<U>(r"(?<n>\x{100}+)z", UTF | CASELESS);
        let b = compile::<U>("x(y)", 0);
        let bytes = serialize::encode_as(&[&a, &b]).expect("encodes");
        assert_eq!(bytes[12..16], width.to_le_bytes());
        assert_eq!(serialize::code_unit_width::<U>(), width);
        let back = serialize::decode_as::<U>(&bytes, usize::MAX).expect("decodes");
        assert_eq!(back.len(), 2);
        for (x, y) in [&a, &b].into_iter().zip(&back) {
            assert_eq!(x.pattern(), y.pattern());
            assert_eq!(x.options(), y.options());
            assert_eq!(x.info(), y.info());
            assert_eq!(x.name_table(), y.name_table());
        }
        let s = units::<U>(&[0x61, 0x100, 0x101, 0x5a], true);
        // \x{100} and \x{101} are two UTF-8 units each, one otherwise.
        let w = units::<U>(&[0x100], true).len();
        let end = 1 + 2 * w;
        assert_eq!(run(&back[0], &s, 0, 0), Match(vec![1, end + 1, 1, end]));
        assert_eq!(run(&back[0], &s, 0, 0), run(&a, &s, 0, 0));
    }
    check::<u8>(1);
    check::<u16>(2);
    check::<u32>(4);
}

// A pattern whose units use more than their low byte round-trips: U+0100
// sets a 16-bit unit's high byte, and U+10400 (a surrogate pair at 16
// bits) and U+10FFFF a 32-bit unit's third byte. Outside UTF a 32-bit
// unit can use all four bytes: 0x8000_0001 sets the top and bottom ones.
#[test]
fn serialization_keeps_units_above_one_byte() {
    fn round_trip<U: CodeUnit>(pattern: &[U], options: u32) {
        let a = Regex::new(pattern, &CompileOptions::with_options(options)).expect("compiles");
        let bytes = serialize::encode_as(&[&a]).expect("encodes");
        let back = serialize::decode_as::<U>(&bytes, usize::MAX).expect("decodes");
        assert_eq!(back.len(), 1);
        assert_eq!(a.pattern(), back[0].pattern());
    }
    fn check<U: CodeUnit>() {
        let pattern = units::<U>(&[0x100, 0x1_0400, 0x78, 0x10_ffff], true);
        if U::MAX > 0xff {
            assert!(pattern.iter().any(|u| u.value() > 0xff));
        }
        round_trip(&pattern, UTF);
    }
    check::<u8>();
    check::<u16>();
    check::<u32>();
    round_trip(&units::<u32>(&[0x8000_0001, 0x78], false), 0);
}

// Negative: a stream of one width decoded by another library is
// `PCRE2_ERROR_BADMODE`, as upstream's `pcre2_serialize_decode_16` refuses
// an 8-bit stream; nothing is compiled.
#[test]
fn a_stream_of_another_width_is_badmode() {
    let s8 = serialize::encode(&[&compile::<u8>("abc", 0)]).expect("encodes");
    let s16 = serialize::encode_as(&[&compile::<u16>("abc", 0)]).expect("encodes");
    let s32 = serialize::encode_as(&[&compile::<u32>("abc", 0)]).expect("encodes");
    let badmode = Some(codes::ERROR_BADMODE);
    assert_eq!(serialize::decode_as::<u16>(&s8, 1).err(), badmode);
    assert_eq!(serialize::decode_as::<u32>(&s8, 1).err(), badmode);
    assert_eq!(serialize::decode(&s16, 1).err(), badmode);
    assert_eq!(serialize::decode_as::<u32>(&s16, 1).err(), badmode);
    assert_eq!(serialize::decode(&s32, 1).err(), badmode);
    assert_eq!(serialize::decode_as::<u16>(&s32, 1).err(), badmode);
    let header = |s: &[u8]| -> [u8; serialize::HEADER_LEN] {
        s[..serialize::HEADER_LEN].try_into().expect("a header")
    };
    assert_eq!(serialize::parse_header(&header(&s16)).err(), badmode);
    assert_eq!(
        serialize::parse_header_as::<u16>(&header(&s8)).err(),
        badmode
    );
    assert!(serialize::parse_header_as::<u16>(&header(&s16)).is_ok());
    // Each stream is its width's: the pattern's units are 1, 2 or 4 bytes.
    assert_eq!(s16.len() - s8.len(), 3);
    assert_eq!(s32.len() - s8.len(), 9);
}

// Negative: a wide stream whose pattern length runs past the end, at the
// unit width, is refused as corrupt.
#[test]
fn a_wide_streams_lengths_are_in_units() {
    let s16 = serialize::encode_as(&[&compile::<u16>("abc", 0)]).expect("encodes");
    // One byte short of the last unit.
    let mut cut = s16[..s16.len() - 1].to_vec();
    let n = cut.len() as u64;
    cut[20..28].copy_from_slice(&n.to_le_bytes());
    assert_eq!(
        serialize::decode_as::<u16>(&cut, 1).err(),
        Some(codes::ERROR_BADSERIALIZEDDATA)
    );
    for k in 0..s16.len() {
        assert!(serialize::parse_as::<u16>(&s16[..k]).is_err());
    }
}

// ---- The linear engine ----

// Negative: a 16- or 32-bit pattern never builds the linear engine, even
// with `CG_PCRE2_EXTRA_NO_LINEAR` unset (design 4.9 rule 6); the same 8-bit
// pattern does.
#[test]
fn wide_patterns_never_build_the_linear_engine() {
    let options = CompileOptions::default();
    assert_eq!(options.extra_options & CG_PCRE2_EXTRA_NO_LINEAR, 0);
    for p in ["abc", "a(b|c)*d", "[a-z]+x"] {
        let r8 = Regex::new(p.as_bytes(), &options).expect("compiles");
        assert!(cg_pcre2::linear::is_linear(&r8), "{p} is linear at 8 bits");
        let r16 = compile::<u16>(p, 0);
        let r32 = compile::<u32>(p, 0);
        assert!(!cg_pcre2::linear::is_linear(&r16), "{p}");
        assert!(!cg_pcre2::linear::is_linear(&r32), "{p}");
        assert!(!cg_pcre2::linear::runs_linear(
            &r16,
            &MatchOptions::default()
        ));
        // The VM ran: it matched, and its frames are in the match state.
        let s = pat::<u16>("xxabcd");
        let mut st = MatchState::new();
        let mut ov = [UNSET; 2];
        let o = r16
            .match_at(&s, 0, &MatchOptions::default(), &mut st, &mut ov)
            .expect("runs");
        assert_ne!(o.status, MatchStatus::Partial);
        assert!(st.heap_size() > 0, "{p}: the VM's state was used");
    }
}

// ---- Compile errors ----

// Negative: an invalid UTF-16 or UTF-32 pattern is refused with upstream's
// code and offset.
#[test]
fn invalid_utf_patterns_are_refused() {
    let e = Regex::<u16>::new(&[0x61, 0xdc00], &CompileOptions::with_options(UTF)).unwrap_err();
    assert_eq!((e.code, e.offset), (codes::ERROR_UTF16_ERR3, 1));
    let e = Regex::<u16>::new(&[0xd800], &CompileOptions::with_options(UTF)).unwrap_err();
    assert_eq!((e.code, e.offset), (codes::ERROR_UTF16_ERR1, 0));
    let e = Regex::<u32>::new(&[0xd800], &CompileOptions::with_options(UTF)).unwrap_err();
    assert_eq!((e.code, e.offset), (codes::ERROR_UTF32_ERR1, 0));
    let e = Regex::<u32>::new(&[0x11_0000], &CompileOptions::with_options(UTF)).unwrap_err();
    assert_eq!((e.code, e.offset), (codes::ERROR_UTF32_ERR2, 0));
    // Outside UTF mode the same units are characters.
    assert!(Regex::<u16>::new(&[0xdc00], &CompileOptions::default()).is_ok());
    assert!(Regex::<u32>::new(&[0x11_0000], &CompileOptions::default()).is_ok());
}

// Negative: errors lowering raises (not the parser) carry upstream's
// offsets in code units at every width. The ASCII rows are testoutput2's,
// which RunTest compares at -16 and -32 too; the others put a unit above
// 0xff, or a UTF-16 surrogate pair, before the error.
#[test]
fn lowering_errors_have_code_unit_offsets() {
    fn error<U: CodeUnit>(values: &[u32], options: u32) -> (i32, usize) {
        let e = Regex::<U>::new(
            &units(values, options & UTF != 0),
            &CompileOptions::with_options(options),
        )
        .expect_err("refused");
        (e.code, e.offset)
    }
    fn text(prefix: &[u32], rest: &str) -> Vec<u32> {
        let mut v = prefix.to_vec();
        v.extend(rest.chars().map(u32::from));
        v
    }
    // (the pattern after any prefix, the code, the offset with no prefix).
    let rows: [(&str, i32, usize); 3] = [
        ("abc(?<=a+)b", 125, 3),
        ("(ab\\2)", 115, 5),
        ("(a)(b)(c)(d)(e)\\6", 115, 17),
    ];
    for (rest, code, offset) in rows {
        let ascii = text(&[], rest);
        assert_eq!(error::<u16>(&ascii, 0), (code, offset), "{rest}");
        assert_eq!(error::<u32>(&ascii, 0), (code, offset), "{rest}");
        assert_eq!(error::<u8>(&ascii, 0), (code, offset), "{rest}");
        // A unit above 0xff (outside UTF mode, and \x{100} in UTF mode)
        // is one unit at 16 and 32 bits, two bytes of UTF-8 at 8 bits.
        for options in [0, UTF] {
            let p = text(&[0x1234], rest);
            assert_eq!(error::<u16>(&p, options), (code, offset + 1), "{rest}");
            assert_eq!(error::<u32>(&p, options), (code, offset + 1), "{rest}");
        }
        let p = text(&[0x100], rest);
        assert_eq!(error::<u8>(&p, UTF), (code, offset + 2), "{rest}");
        // A character above 0xffff is a surrogate pair in UTF-16.
        let p = text(&[0x1_0000], rest);
        assert_eq!(error::<u16>(&p, UTF), (code, offset + 2), "{rest}");
        assert_eq!(error::<u32>(&p, UTF), (code, offset + 1), "{rest}");
    }
}

#[test]
fn wide_regex_is_send_and_sync() {
    fn shared<T: Send + Sync>() {}
    shared::<Regex<u16>>();
    shared::<Regex<u32>>();
}

// #375: in UTF mode upstream compiles `\p{Any}` and a class of every
// character to OP_ALLANY, which under PCRE2_NO_UTF_CHECK steps over a lone
// low surrogate (UTF-16, one at most) and takes any 32-bit value. The
// spans are libpcre2 10.49's (pcre2test -16/-32, no_utf_check).
#[test]
fn unchecked_allany_at_16_and_32_bits() {
    fn span<U: CodeUnit>(pattern: &str, subject: &[u32]) -> Got {
        let re = compile::<U>(pattern, UTF);
        let s: Vec<U> = subject.iter().map(|&v| U::from_value(v).unwrap()).collect();
        run(&re, &s, 0, NO_UTF_CHECK)
    }
    for (p, s, want) in [
        (
            "\\p{Any}*\\x{10000}",
            &[0x23, 0xdc00, 0xd800, 0xdc00][..],
            [0, 4],
        ),
        (
            "\\p{Any}*\\x{10000}",
            &[0x23, 0xdc00, 0xdc00, 0xd800, 0xdc00],
            [0, 5],
        ),
        ("\\p{Any}*\\x{10000}", &[0xdc00, 0xd800, 0xdc00], [0, 3]),
        (
            "[\\x00-\\x{10ffff}]*\\x{10000}",
            &[0x23, 0xdc00, 0xd800, 0xdc00],
            [0, 4],
        ),
    ] {
        assert_eq!(span::<u16>(p, s), Match(want.to_vec()), "{p} {s:x?}");
    }
    for (p, s, want) in [
        ("\\p{Any}*\\x{100}", &[0x23, 0x11_0000, 0x100][..], [0, 3]),
        ("\\p{Any}\\x{100}", &[0x7fff_ffff, 0x100], [0, 2]),
        (
            "[\\x00-\\x{10ffff}]*\\x{100}",
            &[0x23, 0x11_0000, 0x100],
            [0, 3],
        ),
    ] {
        assert_eq!(span::<u32>(p, s), Match(want.to_vec()), "{p} {s:x?}");
    }
}

// #611, ABI-026: libpcre2 10.49's 32-bit library takes the unit 0xffffffff
// as the NOTACHAR that ends every caseless set. Its interpreter matches a
// caseless UCP backreference against a subject 0xffffffff whatever was
// captured; its JIT matches a captured 0xffffffff against any subject
// character that has a caseless set. cg-pcre2 does neither: no character is
// a caseless match for 0xffffffff but itself.
#[test]
fn caseless_ucp_backreference_never_matches_notachar() {
    fn span(options: u32, subject: &[u32], match_options: u32) -> Got {
        let re = compile::<u32>(r"(.)\1", options);
        run(&re, &units::<u32>(subject, false), 0, match_options)
    }
    let i = u32::from(b'i');
    let caseless_ucp = CASELESS | UCP;
    // `i` has no caseless set, `s` and `k` have real ones (s, S, U+017F;
    // k, K, U+212A), `1` and U+4E2D have no case at all.
    for first in [i, 'a'.into(), '1'.into(), 0x4e2d, 's'.into(), 'k'.into()] {
        assert_eq!(
            span(caseless_ucp, &[first, 0xffff_ffff], 0),
            NoMatch,
            "{first:#x}"
        );
    }
    // The JIT's mirror shape: a captured 0xffffffff, then a character
    // with a caseless set (`s`, `k`) or without one (`i`).
    for second in ['s'.into(), 'k'.into(), i] {
        assert_eq!(
            span(caseless_ucp, &[0xffff_ffff, second], 0),
            NoMatch,
            "{second:#x}"
        );
    }
    // Unchecked UTF-32 reads 0xffffffff as one character too, in both
    // shapes.
    assert_eq!(
        span(UTF | caseless_ucp, &[i, 0xffff_ffff], NO_UTF_CHECK),
        NoMatch
    );
    assert_eq!(
        span(UTF | caseless_ucp, &[0xffff_ffff, 's'.into()], NO_UTF_CHECK),
        NoMatch
    );
    // Neighbouring values and the other option sets agree with libpcre2.
    for (options, subject) in [
        (caseless_ucp, [i, 0xffff_fffe]),
        (caseless_ucp, [i, 0x11_0000]),
        (CASELESS, [i, 0xffff_ffff]),
        (UCP, [i, 0xffff_ffff]),
    ] {
        assert_eq!(
            span(options, &subject, 0),
            NoMatch,
            "{options:#x} {subject:x?}"
        );
    }
    // A real caseless pair still matches, as does the unit itself.
    assert_eq!(
        span(caseless_ucp, &[i, u32::from(b'I')], 0),
        Match(vec![0, 2, 0, 1])
    );
    assert_eq!(
        span(caseless_ucp, &[u32::from(b's'), 0x17f], 0),
        Match(vec![0, 2, 0, 1])
    );
    assert_eq!(
        span(caseless_ucp, &[u32::from(b'k'), 0x212a], 0),
        Match(vec![0, 2, 0, 1])
    );
    assert_eq!(
        span(caseless_ucp, &[0xffff_ffff, 0xffff_ffff], 0),
        Match(vec![0, 2, 0, 1])
    );
}

// #675: at 32 bits a literal from 0x80000000 skips only upstream's one-
// and two-character class optimizations. `[^\d\x{80000000}\W\pL]` still
// leaves its property tests out (\W holds every character from 256 up),
// matches only `_`, and has `_` as its first code unit, as with
// \x{7fffffff} (pcre2test -32 /I: First code unit = '_'). The matches
// are libpcre2 10.49's, with and without the start-of-match facts.
#[test]
fn bigvalue_class_keeps_its_first_code_unit_at_32_bits() {
    use cg_pcre2::options::{CodeUnitKind, NO_START_OPTIMIZE};
    for p in [
        "[^\\d\\x{80000000}\\W\\pL]",
        "[^\\d\\x{ff000080}\\W\\pL]",
        "[^\\d\\x{7fffffff}\\W\\pL]",
    ] {
        let re = compile::<u32>(p, 0);
        let info = re.info();
        assert_eq!(
            (info.first_code_type, info.first_code_unit),
            (CodeUnitKind::Fixed, u32::from(b'_')),
            "{p}"
        );
        let subject = units::<u32>(&[0x61, 0x8000_0000, 0xff00_0080, 0x5f], false);
        for options in [0, NO_START_OPTIMIZE] {
            let re = compile::<u32>(p, options);
            assert_eq!(run(&re, &subject, 0, 0), Match(vec![3, 4]), "{p}");
            let none = units::<u32>(&[0x61, 0x8000_0000, 0x31], false);
            assert_eq!(run(&re, &none, 0, 0), NoMatch, "{p}");
        }
    }
    // Under UCP the property tests stay, and there is no first code unit.
    let re = compile::<u32>("[^\\d\\x{80000000}\\W\\pL]", UCP);
    assert_eq!(re.info().first_code_type, CodeUnitKind::None);
    // The look-alikes keep their facts: a class of the big value alone
    // stays a class (starting code unit \xff, no first code unit).
    for p in ["[\\x{80000000}]", "[^\\x{80000000}]", "[\\x{80000000}a]"] {
        let re = compile::<u32>(p, 0);
        assert_eq!(re.info().first_code_type, CodeUnitKind::None, "{p}");
    }
    let re = compile::<u32>("[\\x{80000000}]", 0);
    let s = units::<u32>(&[0x7fff_ffff, 0x8000_0000], false);
    assert_eq!(run(&re, &s, 0, 0), Match(vec![1, 2]));
}

// #675: `[^\W\Ps\x{80000000}]` matches nothing (no \w character is open
// punctuation), so the alternation matches only the bare \x{0}, and the
// class alone matches no subject (libpcre2-32 10.49).
#[test]
fn bigvalue_empty_class_matches_nothing_at_32_bits() {
    use cg_pcre2::options::NO_START_OPTIMIZE;
    for options in [0, NO_START_OPTIMIZE] {
        let re = compile::<u32>("[^\\W\\Ps\\x{80000000}]\\x{0}|\\x{0}", options);
        let s = units::<u32>(&[0x61, 0], false);
        assert_eq!(run(&re, &s, 0, 0), Match(vec![1, 2]));
        let s = units::<u32>(&[0], false);
        assert_eq!(run(&re, &s, 0, 0), Match(vec![0, 1]));
        let s = units::<u32>(&[0x8000_0000, 0x62], false);
        assert_eq!(run(&re, &s, 0, 0), NoMatch);
        let re = compile::<u32>("[^\\W\\Ps\\x{80000000}]", options);
        let s = units::<u32>(&[0x61, 0x5f, 0x8000_0000, 0x21, 0, 0x28], false);
        assert_eq!(run(&re, &s, 0, 0), NoMatch);
    }
}

// #669: outside UTF mode the 16- and 32-bit libraries compile a class
// that holds every code unit (a full bitmap, and every character from 256
// up through a negated special such as `\S` or a range to the width's
// largest unit) to OP_ALLANY, whose repeat checks its minimum against the
// units left before taking any (#280). A subject too short for it is no
// match even under partial matching, with nothing inspected. A class that
// misses some unit stays a class and reports the partial match. Every
// expected result is libpcre2 10.49's pcre2_match (pcre2test -16/-32).
#[test]
fn allany_class_repeat_minimum_at_16_and_32_bits() {
    use cg_pcre2::options::{ALT_EXTENDED_CLASS, PARTIAL_HARD, PARTIAL_SOFT};
    /// Whether the match is partial (pair 0's span) or no match.
    fn partial<U: CodeUnit>(
        pattern: &str,
        options: u32,
        subject: &str,
        mode: u32,
    ) -> Option<[usize; 2]> {
        let re = compile::<U>(pattern, options);
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
        let o = re
            .match_at(
                &pat::<U>(subject),
                0,
                &MatchOptions::with_options(mode),
                &mut st,
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        match o.status {
            MatchStatus::Partial => Some([ov[0], ov[1]]),
            MatchStatus::NoMatch => None,
            MatchStatus::Matched => panic!("{pattern:?} on {subject:?}: matched"),
        }
    }
    /// A partial match's span, or none.
    type Span = Option<[usize; 2]>;
    const P: Span = Some([0, 1]);
    const N: Span = None;
    // (pattern, options, subject, 16-bit, 32-bit)
    let cases: &[(&str, u32, &str, Span, Span)] = &[
        // The issue's reproducer and its look-alikes: OP_ALLANY.
        (r"[\S\s]{6}", 0, "a", N, N),
        (r"[\s\S]{6}", 0, "a", N, N),
        (r"[\d\D]{6}", 0, "a", N, N),
        (r"[\w\W]{6}", 0, "a", N, N),
        (r"[\S\s]{6}?", 0, "a", N, N),
        (r"[\S\s]{6}+", 0, "a", N, N),
        (r"[\S\s]{6,}", 0, "a", N, N),
        (r"[\S\s]{6}", CASELESS, "a", N, N),
        (r"[\S\sa]{6}", 0, "a", N, N),
        (r"[\S\s\x{100}]{6}", 0, "a", N, N),
        (r"[\S\s\p{L}]{6}", 0, "a", N, N),
        (r"[\x00-\xff\p{Any}]{6}", 0, "a", N, N),
        (r"[[:^ascii:][:ascii:]]{6}", 0, "a", N, N),
        (r"[[:^alpha:][:alpha:]]{6}", 0, "a", N, N),
        (r"[[\S\s]]{6}", ALT_EXTENDED_CLASS, "a", N, N),
        (r"[\S\s||a]{6}", ALT_EXTENDED_CLASS, "a", N, N),
        // A range to the largest unit: OP_ALLANY at 16 bits only.
        (r"[\x00-\x{ffff}]{6}", 0, "a", N, P),
        (r"[\x00-\xff\x{100}-\x{ffff}]{6}", 0, "a", N, P),
        (r"[\x00-\x{ffff}\p{L}]{6}", 0, "a", N, P),
        // Unchanged: a class that misses some unit, UCP's property tests
        // (OP_XCLASS), UTF mode (OP_ALLANY steps per character), and
        // something inspected before the repeat.
        (r"[\x00-\xff]{6}", 0, "a", P, P),
        (r"[\x01-\x{ffff}]{6}", 0, "a", P, P),
        (r"[\x00-\x{fffe}]{6}", 0, "a", P, P),
        (r"[\S\x{100}]{6}", 0, "a", P, P),
        (r"[^\x{100}-\x{ffff}]{6}", 0, "a", P, P),
        (r"[\S\s]{6}", UCP, "a", P, P),
        (r"[\S\s]{6}", UTF, "a", P, P),
        (r"x[\S\s]{6}", 0, "xa", Some([0, 2]), Some([0, 2])),
    ];
    for &(p, options, s, w16, w32) in cases {
        for mode in [PARTIAL_SOFT, PARTIAL_HARD] {
            assert_eq!(
                partial::<u16>(p, options, s, mode),
                w16,
                "16 bits: /{p}/ {options:#x} {mode:#x}"
            );
            assert_eq!(
                partial::<u32>(p, options, s, mode),
                w32,
                "32 bits: /{p}/ {options:#x} {mode:#x}"
            );
        }
    }
    // Only the 32-bit library has the units up to 0xffffffff.
    for (p, want) in [
        (r"[\x00-\x{ffffffff}]{6}", N),
        (r"[\x00-\x{ffffffff}\p{L}]{6}", N),
        (r"[\x00-\x{10ffff}]{6}", P),
        (r"[^\x{100}-\x{ffffffff}]{6}", P),
    ] {
        assert_eq!(partial::<u32>(p, 0, "a", PARTIAL_SOFT), want, "/{p}/");
    }
    // Long enough, it matches as before.
    let re = compile::<u16>(r"[\S\s]{6}", 0);
    assert_eq!(
        run(&re, &pat::<u16>("abcdef"), 0, PARTIAL_SOFT),
        Match(vec![0, 6])
    );
}

/// `/cA|((e|\1?)|1)\W/` matches one character, so its minimum length is 1
/// at every width (ABI-043, #560; libpcre2 10.49 reports 2 and misses the
/// match on `!`, and in UTF mode on U+2028 at 16 and 32 bits). The match
/// is the same with `NO_START_OPTIMIZE`, which skips the bound.
fn optional_self_reference_at<U: CodeUnit>() {
    let p = r"cA|((e|\1?)|1)\W";
    for options in [0, UTF] {
        let re = compile::<U>(p, options);
        assert_eq!(re.info().min_length, 1, "{:?} {options:#x}", U::WIDTH);
        let rerun = compile::<U>(p, options | NO_START_OPTIMIZE);
        for subject in [&[0x21][..], &[0x2028]] {
            if options == 0 && subject[0] > 0xff {
                continue;
            }
            let s = units::<U>(subject, options == UTF);
            let want = Got::Match(vec![0, s.len(), 0, 0, 0, 0]);
            assert_eq!(
                run(&re, &s, 0, 0),
                want,
                "{:?} {options:#x} {subject:x?}",
                U::WIDTH
            );
            assert_eq!(
                run(&rerun, &s, 0, 0),
                want,
                "{:?} {options:#x} {subject:x?}",
                U::WIDTH
            );
        }
    }
}

#[test]
fn optional_self_reference_matches_one_character() {
    optional_self_reference_at::<u8>();
    optional_self_reference_at::<u16>();
    optional_self_reference_at::<u32>();
}

/// A repeated capture's references are counted as libpcre2 10.49's
/// find_minlength() counts them (#1383): under `(?|`, a reference to a group
/// whose repeat upstream compiles as copies is 0, and so is a reference to
/// (or a call of) a capture repeated without limit that can match empty,
/// which upstream compiles as an S bracket. Both bounds are below the
/// shortest match, so the matches are the same; the controls are measured.
fn repeated_capture_reference_at<U: CodeUnit>() {
    for (p, min, ababab, beb, aabaa) in [
        (
            r"(?|)(ab){2}\1",
            4,
            Match(vec![0, 6, 2, 4]),
            NoMatch,
            NoMatch,
        ),
        (
            r"((?|a)b){2}\1",
            4,
            Match(vec![0, 6, 2, 4]),
            NoMatch,
            NoMatch,
        ),
        (r"(b|\1)*e\1", 1, NoMatch, Match(vec![0, 3, 0, 1]), NoMatch),
        (r"(aa|\1)+b\1", 1, NoMatch, NoMatch, Match(vec![0, 5, 0, 2])),
        // A call of that S bracket is 0 too.
        (r"(?1)(b|\1)*e", 1, NoMatch, Match(vec![0, 2]), NoMatch),
        // An assertion's unlimited repeat is `min + 1` copies upstream, so
        // `+` makes two copies of group 1.
        (
            r"(?|)(?=(ab))+ab\1",
            2,
            Match(vec![0, 4, 0, 2]),
            NoMatch,
            NoMatch,
        ),
        // Upstream ignores the repeat of a one-branch group whose condition
        // is always false (DEFINE, a VERSION that fails), so group 1 has one
        // copy and `\1` is measured; the true VERSION makes two copies. A
        // reference into such a group is never set, so none matches.
        (r"(?|)(?(DEFINE)(ab)){2}ab\1", 4, NoMatch, NoMatch, NoMatch),
        (
            r"(?|)(?(VERSION>=99)(ab)){2}ab\1",
            4,
            NoMatch,
            NoMatch,
            NoMatch,
        ),
        (
            r"(?|)(?(VERSION>=10.0)(ab)){2}ab\1",
            2,
            NoMatch,
            NoMatch,
            NoMatch,
        ),
        // Controls: upstream measures these references.
        (r"(?|)(ab)\1", 4, Match(vec![0, 4, 0, 2]), NoMatch, NoMatch),
        (r"(aa|\1)b\1", 3, NoMatch, NoMatch, Match(vec![0, 5, 0, 2])),
    ] {
        let re = compile::<U>(p, 0);
        assert_eq!(re.info().min_length, min, "{p:?} {:?}", U::WIDTH);
        for (subject, want) in [("ababab", ababab), ("beb", beb), ("aabaa", aabaa)] {
            let values: Vec<u32> = subject.bytes().map(u32::from).collect();
            let s = units::<U>(&values, false);
            assert_eq!(run(&re, &s, 0, 0), want, "{p:?} {subject:?} {:?}", U::WIDTH);
        }
    }
}

#[test]
fn repeated_capture_references_count_as_upstream() {
    repeated_capture_reference_at::<u8>();
    repeated_capture_reference_at::<u16>();
    repeated_capture_reference_at::<u32>();
}

/// A bracket repeated as copies is measured copy by copy, as libpcre2
/// 10.49's find_minlength() walks them (#1384): in a later copy a call of a
/// group inside the bracket goes to the group's first copy, so it is not a
/// recursion, and a backreference reads the cache that the first copy
/// filled. A possessive repeat of an atomic group is a plain bracket, so
/// `(?>X)++` is an S bracket. The bounds and matches are libpcre2's.
fn repeat_copies_at<U: CodeUnit>() {
    for (p, min, subject, want) in [
        // A call in the second copy (ours was 4).
        (r"(?:((?1)bb)){2}", 6, "122", NoMatch),
        (r"(?|)((?1)bb){2}", 6, "122", NoMatch),
        (r"()1\2((?|(?2)bb)){2}b", 8, "122", NoMatch),
        // Each later copy is measured too (#2076).
        (r"(?:((?1)bb)){3}", 10, "122", NoMatch),
        // In both copies of the inner bracket of the outer one's second
        // copy, group 1 is the outer one's: `(?1)` is a call there.
        (r"(?:(x(?:(?1)c){2})){2}", 12, "xcc", NoMatch),
        // A group outside the bracket holds every copy: `(?1)` is a
        // recursion in both.
        (r"((?:(?1)b){2})", 2, "xcc", NoMatch),
        // A call goes to the first copy: in the second copy, `(?1)`
        // measures group 1's first copy, where `(?2)` is a recursion.
        (r"(?:(?1)(b(x(?2)|aaaa))){2}", 9, "xcc", NoMatch),
        // Outside a repeat, a reference inside its group is a recursion.
        (r"(\1b)", 1, "b", NoMatch),
        // A backreference in the second copy reads the cache (ours was
        // higher).
        (r"1((?>2|\1){2})", 2, "122", Match(vec![0, 3, 1, 3])),
        (
            r"()(?>(2}|a\2)){2}",
            3,
            "2}2}",
            Match(vec![0, 4, 0, 0, 2, 4]),
        ),
        (
            r"()(?:(}(b|\3))){2}",
            3,
            "}b}b",
            Match(vec![0, 4, 0, 0, 2, 4, 3, 4]),
        ),
        (
            r"(?>|((?|b)|\1))((((?1)){2}1))",
            2,
            "bb1",
            Match(vec![0, 3, UNSET, UNSET, 0, 3, 0, 3, 1, 2]),
        ),
        // `(?>X)++` is an S bracket (ours was 2); `(?>X)+` is not.
        (r"(?>\1(a)*)++,", 1, "a,", NoMatch),
        (r"(?>\1(?>(a)*))++,", 1, "a,", NoMatch),
        (r"(?>\1(a)*)+,", 2, "a,", NoMatch),
    ] {
        let re = compile::<U>(p, 0);
        assert_eq!(re.info().min_length, min, "{p:?} {:?}", U::WIDTH);
        let values: Vec<u32> = subject.bytes().map(u32::from).collect();
        let s = units::<U>(&values, false);
        assert_eq!(run(&re, &s, 0, 0), want, "{p:?} {subject:?} {:?}", U::WIDTH);
    }
}

#[test]
fn repeat_copies_measure_as_upstream() {
    repeat_copies_at::<u8>();
    repeat_copies_at::<u16>();
    repeat_copies_at::<u32>();
}

/// Each later copy of a repeated bracket reads the backreference cache
/// the copy before it left, so libpcre2 10.49 measures each one (#2076):
/// in `(?:xxxx|y\k<n>\1){3}` the `\1` that ends the first copy lowers the
/// cache's top, the second copy's `y\k<n>\1` is skipped as recursive, and
/// the third hits the cache. The bounds and matches are libpcre2's, on the
/// first call and after the minimum length is read.
fn later_copies_at<U: CodeUnit>() {
    let k = r"(?J)()(?<k>Q)(?<k>(?:mnop|R\k<k>\1){3})";
    let n5 = r"(?J)()(?<n>s)(?<n>(?:xxxxxxxxxx|y\k<n>\1){5})";
    for (p, min, subject, want) in [
        (
            r"(?J)()(?<n>s)(?<n>(?:xxxx|y\k<n>\1){3})",
            10,
            "sxxxxxxxxys",
            Match(vec![0, 11, 0, 0, 0, 1, 1, 11]),
        ),
        (k, 10, "QmnopmnopRQ", Match(vec![0, 11, 0, 0, 0, 1, 1, 11])),
        (
            k,
            10,
            "..QmnopmnopRQ",
            Match(vec![2, 13, 2, 2, 2, 3, 3, 13]),
        ),
        (
            k,
            10,
            "QmnopmnopRQ..",
            Match(vec![0, 11, 0, 0, 0, 1, 1, 11]),
        ),
        (
            n5,
            24,
            "sxxxxxxxxxxxxxxxxxxxxysysys",
            Match(vec![0, 27, 0, 0, 0, 1, 1, 27]),
        ),
        (
            r"((aaaaaaaaaaaaaaaaaaaa|(?:xxxx|y\2\1){3}))+",
            9,
            "xxxx",
            NoMatch,
        ),
    ] {
        let values: Vec<u32> = subject.bytes().map(u32::from).collect();
        let s = units::<U>(&values, false);
        let re = compile::<U>(p, 0);
        assert_eq!(
            run(&re, &s, 0, 0),
            want,
            "call 1 {p:?} {subject:?} {:?}",
            U::WIDTH
        );
        assert_eq!(re.info().min_length, min, "{p:?} {:?}", U::WIDTH);
        assert_eq!(run(&re, &s, 0, 0), want, "{p:?} {subject:?} {:?}", U::WIDTH);
    }
    // Below the bound, refused as libpcre2 refuses it: three `y\k<n>\1`
    // copies, which upstream's `had_recurse` rule, copied here, leaves
    // out of the bound. libpcre2's own matcher matches it with
    // PCRE2_NO_START_OPTIMIZE, so the bound is above a match in both
    // libraries; the choice to keep it is tracked in #2125.
    let re = compile::<U>(r"(?J)()(?<n>s)(?<n>(?:xxxx|y\k<n>\1){3})", 0);
    assert_eq!(re.info().min_length, 10);
    let s = units::<U>(&b"sysysys".map(u32::from), false);
    assert_eq!(run(&re, &s, 0, 0), NoMatch, "sysysys {:?}", U::WIDTH);
    for (n, min) in [(1, 5), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13)] {
        let p = format!(r"(?J)()(?<n>s)(?<n>(?:xxxx|y\k<n>\1){{{n}}})");
        assert_eq!(
            compile::<U>(&p, 0).info().min_length,
            min,
            "{p:?} {:?}",
            U::WIDTH
        );
    }
    // The copies counted as the last one measured charge its calls: three
    // a copy, 1500 in all, over the limit, so the bound is the fallback's
    // (libpcre2's 1).
    let re = compile::<U>(r"(?:(?:a|b)(?:c|d)){500}", 0);
    assert_eq!(re.info().min_length, 1, "{:?}", U::WIDTH);
}

// #2126: once a copy of a repeated bracket fills the branch (65535),
// find_minlength() measures no later copy and charges no call for one.
// The bounds are libpcre2 10.49's (probed with Wolfi's build); the two
// at 2 are its fallback after the call limit, as here.
fn full_branch_at<U: CodeUnit>() {
    for (p, min) in [
        ("(?:a{65535}){2}", 65535),
        ("(?:a{65535}){1000}", 65535),
        ("(?:a{65535}){1099}", 65535),
        ("(?:a{65535}){1100}", 65535),
        ("(?:a{65535}){5000}", 65535),
        ("(?:a{65535}b){1100}", 65535),
        ("(?:a{65535}){1100}b", 65535),
        ("(?:a{100}){1100}", 65535),
        // 993 copies fill the branch within the call limit; 1009 do not.
        ("(?:a{66}){1100}", 65535),
        ("(?:a{65}){1100}", 2),
        ("(?:a{32767}){1100}", 65535),
        ("(?:a{65534}){1100}", 65535),
        ("z(?:a{65535}){1100}", 65535),
        ("(?:(?:a|b)c{65534}){1100}", 65535),
        ("(?:(?:a|b)(?:c|d)c{65533}){600}", 65535),
        ("(?:(a)c{65534}){800}", 65535),
        // At the call limit: the copies charged are those up to the one
        // that fills the branch, rounded up, and no call after it.
        ("a{534}(?:a{65}){1100}", 2),
        ("a{535}(?:a{65}){1100}", 65535),
        ("(?:b|c){999}(?:a{65535}){2}", 65535),
        ("(?:b|c){998}(?:a{40000}){3}", 65535),
        ("(?:b|c){999}(?:a{40000}){3}", 1),
        ("(?:b|c){997}(?:(a{40000})\\1){3}", 65535),
        ("(?:b|c){998}(?:(a{40000})\\1){3}", 1),
        ("(?:b|c){998}(?|(a{65535})){2}", 65535),
        ("(?:b|c){999}(?|(a{65535})){2}", 1),
        ("(?|(?:b|c){998}(a{65535}){2})", 65535),
        // The second copy fills the branch, after the first wrote the
        // cache.
        ("(?:b|c){995}(?:(a{20000})\\1){3}", 65535),
        ("(?:b|c){995}(?:(a{20000})\\1){4}", 65535),
        ("(?:b|c){996}(?:(a{20000})\\1){4}", 1),
        // The second copy writes the cache (its `\2` misses after the
        // first copy's `\1` lowered the cache) and fills the branch: no
        // third copy is called. 1 + 991 + 5 + 4 calls is at the limit.
        ("(?:b|c){991}(?:(a{20000})(b)\\2\\1){3}", 65535),
        ("(?:b|c){992}(?:(a{20000})(b)\\2\\1){3}", 1),
        // A full branch beside a shorter one: the shorter one is the bound.
        ("(?:a{65535}){1100}|b", 1),
        ("b|(?:a{100}){1100}", 1),
        ("(?:a{65535}){2}|b", 1),
        ("(?|(a{65535}){2}|(b))", 1),
        ("(?:a{1000}){500}", 65535),
        ("(?:a{65535}|b){1100}", 1),
        ("(?:a{60}){1500}", 2),
        ("(?:(?:a|b)(?:c|d)){500}", 1),
    ] {
        assert_eq!(
            compile::<U>(p, 0).info().min_length,
            min,
            "{p:?} {:?}",
            U::WIDTH
        );
    }
    // The bounds through the matcher, after the bound is in use: a full
    // branch's bound refuses no subject that matches (libpcre2 10.49's
    // answers).
    for (p, subject, want) in [
        (
            "(?:a{100}){1100}",
            vec![u32::from(b'a'); 110_000],
            Match(vec![0, 110_000]),
        ),
        ("(?:a{100}){1100}", vec![u32::from(b'a'); 109_999], NoMatch),
        (
            "(?:a{65535}){1100}|b",
            vec![u32::from(b'b')],
            Match(vec![0, 1]),
        ),
        (
            "(?:a{65535}){1100}|b",
            vec![u32::from(b'x'), u32::from(b'b')],
            Match(vec![1, 2]),
        ),
        (
            "(?|(a{65535}){2}|(b))",
            vec![u32::from(b'b')],
            Match(vec![0, 1, 0, 1]),
        ),
    ] {
        let re = compile::<U>(p, 0);
        let _ = re.info().min_length;
        let s = units::<U>(&subject, false);
        assert_eq!(
            run(&re, &s, 0, 0),
            want,
            "{p:?} {} {:?}",
            subject.len(),
            U::WIDTH
        );
    }
}

#[test]
fn full_branch_measures_no_later_copy() {
    full_branch_at::<u8>();
    full_branch_at::<u16>();
    full_branch_at::<u32>();
}

#[test]
fn later_copies_measure_as_upstream() {
    later_copies_at::<u8>();
    later_copies_at::<u16>();
    later_copies_at::<u32>();
}

/// `(?n){min,}+` with `min` from two runs as libpcre2 10.49 compiles
/// it: `min` plain calls, which what follows can backtrack into, then a
/// possessive group of the rest, not one atomic group (#2124). Bounded
/// and lower-minimum forms stay atomic as a whole, as upstream's are.
/// Each row is 10.49's answer at all three widths.
fn possessive_call_repeat_at<U: CodeUnit>() {
    let rows: &[(&str, &str, Got)] = &[
        (r"(?(DEFINE)(ab|a))(?1){2,}+b", "aab", Match(vec![0, 3])),
        (r"(?(DEFINE)(a|ab))(?1){2,}+b", "aab", Match(vec![0, 3])),
        (r"(?(DEFINE)(ab|a))(?1){3,}+b", "aaab", Match(vec![0, 4])),
        (r"(?(DEFINE)(ab|a))(?1){2,}+b", "abab", Match(vec![0, 4])),
        (
            r"(?(DEFINE)(?<n>ab|a))(?&n){2,}+b",
            "aab",
            Match(vec![0, 3]),
        ),
        (r"(?(DEFINE)(ab|a))\g<1>{2,}+b", "aaaab", Match(vec![2, 5])),
        (r"(?(DEFINE)(a|))(?1){2,}+$", "aa", Match(vec![0, 2])),
        (r"^(ab|a)x(?1){2,}+b", "axaab", Match(vec![0, 5, 0, 1])),
        // The rest stays possessive.
        (r"(?(DEFINE)(ab|a))(?1){2,}+ab", "aabab", NoMatch),
        (r"(?(DEFINE)(a+))(?1){2,}+a", "aaa", NoMatch),
        // Controls: a group written out, an atomic group, the greedy
        // repeat, and the bounded and lower-minimum possessive forms.
        (r"(?(DEFINE)(ab|a))(?:(?1)){2,}+b", "aab", NoMatch),
        (r"(?(DEFINE)(ab|a))(?>(?1)(?1)+)b", "aab", NoMatch),
        (r"(?(DEFINE)(ab|a))(?1){2,}b", "aab", Match(vec![0, 3])),
        (r"(?(DEFINE)(ab|a))(?1){2,3}+b", "aab", NoMatch),
        (r"(?(DEFINE)(ab|a))(?1){2}+b", "aab", NoMatch),
        (r"(?(DEFINE)(ab|a))(?1){1,}+b", "ab", NoMatch),
        (r"(?(DEFINE)(ab|a))(?1){0,}+b", "ab", Match(vec![1, 2])),
    ];
    for (p, subject, want) in rows {
        let values: Vec<u32> = subject.chars().map(u32::from).collect();
        let s = units::<U>(&values, false);
        let re = compile::<U>(p, 0);
        assert_eq!(
            &run(&re, &s, 0, 0),
            want,
            "{p:?} {subject:?} {:?}",
            U::WIDTH
        );
    }
}

#[test]
fn possessive_call_repeat_keeps_minimum_calls_plain() {
    possessive_call_repeat_at::<u8>();
    possessive_call_repeat_at::<u16>();
    possessive_call_repeat_at::<u32>();
}

/// `(*ACCEPT)` in a branch of a lookbehind compiled per branch ends the
/// whole assertion (#2075): the issue's table and its controls, with the
/// ovectors libpcre2 10.49's 16- and 32-bit libraries give.
fn accept_in_branch_at<U: CodeUnit>() {
    let rows: [(&str, &str, Got); 20] = [
        (r"^..(*naplb:b(*ACCEPT)|(ab))\1", "abab", NoMatch),
        (r"^..(*naplb:b(*ACCEPT)|(ab))(?(1)c|x)", "abc", NoMatch),
        (
            r"^..(*naplb:b(*ACCEPT)|ab(*COMMIT))c|abd",
            "abd",
            Match(vec![0, 3]),
        ),
        (r"^..(?<*b(*ACCEPT)|(ab))\1", "abab", NoMatch),
        (
            r"^user=\w+;(?<*;(*ACCEPT)|(admin;))role=\1$",
            "user=admin;role=admin;",
            NoMatch,
        ),
        (
            r"^Zq7(*naplb:7(*ACCEPT)|q7(*COMMIT))!|Zq7k",
            "Zq7k",
            Match(vec![0, 4]),
        ),
        (r"^(\w\w\w)(?<*c(*ACCEPT)|(abc))-\2", "abc-abc", NoMatch),
        (r"^...(?<*z(*ACCEPT)|(xyz))(?(1)!|\?)", "xyz!", NoMatch),
        (r"^.(*naplb:a(*ACCEPT)|(a))(?(1)b|x)", "ab", NoMatch),
        (r"^(*napla:a(*ACCEPT)|(ab))\1", "abab", NoMatch),
        (r"^..(*naplb:b|(ab))\1", "abab", Match(vec![0, 4, 0, 2])),
        (r"^..(?<=b(*ACCEPT)|(ab))\1", "abab", NoMatch),
        // Conditions of both signs, and the lookbehind inside another
        // assertion.
        (r"(?(?<=a(*ACCEPT)|bc)q|z)", "aq", Match(vec![1, 2])),
        (r"(?(?<=a(*ACCEPT)|bc)q|z)", "bcq", Match(vec![2, 3])),
        (r"(?(?<=a(*ACCEPT)|bc)q|z)", "q", NoMatch),
        (
            r"(?(?<!a(*MARK:x)(*ACCEPT)|bc)q|z)",
            "az",
            Match(vec![1, 2]),
        ),
        (
            r"(?(?<!a(*MARK:x)(*ACCEPT)|bc)q|z)",
            "bcz",
            Match(vec![2, 3]),
        ),
        (r"(?(?<!a(*MARK:x)(*ACCEPT)|bc)q|z)", "aq", NoMatch),
        (r"^(?=..(*naplb:b(*ACCEPT)|(ab))\1)", "abab", NoMatch),
        (r"^(?=..(*naplb:b|(ab))\1)", "abab", Match(vec![0, 0, 0, 2])),
    ];
    for (pattern, subject, want) in rows {
        let re = compile::<U>(pattern, 0);
        assert_eq!(
            run(&re, &pat::<U>(subject), 0, 0),
            want,
            "{pattern:?} {:?}",
            U::WIDTH
        );
    }
}

#[test]
fn accept_in_branch_ends_the_lookbehind() {
    accept_in_branch_at::<u8>();
    accept_in_branch_at::<u16>();
    accept_in_branch_at::<u32>();
}

/// The same in patterns with recursion or subroutine calls (#2138), with
/// the ovectors libpcre2 10.49's 8-, 16- and 32-bit libraries give, with
/// and without UTF.
fn accept_in_branch_recursion_at<U: CodeUnit>(options: u32) {
    let rows: [(&str, &str, Got); 12] = [
        (r"^..(*naplb:b(*ACCEPT)|(ab))\1(?2)?(x)?", "abab", NoMatch),
        (r"^..(*naplb:b(*ACCEPT)|(ab))\1(?1)?", "abab", NoMatch),
        (r"(?<*b(*ACCEPT)|(ab))\1(?R)?", "abab", NoMatch),
        (
            r"^..(*naplb:(?<g>b(*ACCEPT))|(?<z>ab))(?&g)?\k<z>",
            "abab",
            NoMatch,
        ),
        (r"^..(*naplb:(b(*ACCEPT))|(ab))\2(?1)?", "abab", NoMatch),
        (
            r"^..(?&d)?(?(DEFINE)(?<d>(?<*b(*ACCEPT)|(ab))\2))",
            "abab",
            Match(vec![0, 2]),
        ),
        (r"^..((*naplb:b(*ACCEPT)|(ab))\2)(?1)?", "abab", NoMatch),
        (r"^x?(..(*naplb:b(*ACCEPT)|(ab))\2)(?R)?", "abab", NoMatch),
        (
            r"(?(?<=a(*ACCEPT)|(bc))q|z)(?1)?",
            "bcq",
            Match(vec![2, 3, 0, 2]),
        ),
        (
            r"(?(?<!a(*MARK:x)(*ACCEPT)|(bc))q|z)(?1)?",
            "az",
            Match(vec![1, 2]),
        ),
        (
            r"^..(*naplb:b|(ab))\1(?1)?",
            "abab",
            Match(vec![0, 4, 0, 2]),
        ),
        (
            r"^..(*naplb:a(?(R)(*ACCEPT)|b)|(ab))\1(?1)?",
            "abab",
            Match(vec![0, 4, 0, 2]),
        ),
    ];
    for (pattern, subject, want) in rows {
        let re = compile::<U>(pattern, options);
        assert_eq!(
            run(&re, &pat::<U>(subject), 0, 0),
            want,
            "{pattern:?} {:?} {options:#x}",
            U::WIDTH
        );
    }
}

#[test]
fn accept_in_branch_ends_the_lookbehind_with_recursion() {
    accept_in_branch_recursion_at::<u8>(0);
    accept_in_branch_recursion_at::<u16>(0);
    accept_in_branch_recursion_at::<u32>(0);
    accept_in_branch_recursion_at::<u8>(UTF);
    accept_in_branch_recursion_at::<u32>(UTF);
}

/// A variable-length lookbehind whose branches share one length range is
/// compiled per branch (#2063): the issue's table, its controls and
/// `(*ACCEPT)` in a non-atomic one, with the ovectors libpcre2 10.49's
/// 8-, 16- and 32-bit libraries give, with and without UTF.
fn shared_range_lookbehind_at<U: CodeUnit>(options: u32) {
    let rows: [(&str, &str, Got); 13] = [
        (r"(?<=(s)x?|(a)s)\2", "asa", NoMatch),
        (r"(?<=(s)x?|(a)s)(?(2)q|z)", "asz", Match(vec![2, 3, 1, 2])),
        (r"(?<!sx?|(*SKIP)bb)$", "as", NoMatch),
        (r"(?<=(s)x?|(a)s).", "asz", Match(vec![2, 3, 1, 2])),
        (r"(?<=ba?|(ab))", "ab", Match(vec![2, 2])),
        (r"(?<=(s)|(a)s)\2", "asa", NoMatch),
        (r"(?<=(a)s|(s)x?)\1", "asa", Match(vec![2, 3, 0, 1])),
        (r"(?<=(s)x?|(a)sy)\2", "asa", NoMatch),
        (r"^..(*naplb:bx?(*ACCEPT)|(ab))\1", "abab", NoMatch),
        (r"^..(*naplb:bx?(*ACCEPT)|(a)bx?)\1", "abab", NoMatch),
        (r"^..(?<*b(*ACCEPT)|(a)b|cx?)\1", "abab", NoMatch),
        (r"(?i)(?<=(S)x?|(a)s)\2", "ASA", NoMatch),
        (r"(?<=ax?|bx?|cx?)y", "zzcy", Match(vec![3, 4])),
    ];
    for (pattern, subject, want) in rows {
        let re = compile::<U>(pattern, options);
        assert_eq!(
            run(&re, &pat::<U>(subject), 0, 0),
            want,
            "{pattern:?} {:?} {options:#x}",
            U::WIDTH
        );
    }
}

#[test]
fn shared_range_lookbehind_steps_back_per_branch() {
    shared_range_lookbehind_at::<u8>(0);
    shared_range_lookbehind_at::<u16>(0);
    shared_range_lookbehind_at::<u32>(0);
    shared_range_lookbehind_at::<u8>(UTF);
    shared_range_lookbehind_at::<u32>(UTF);
}

/// #2078: the recursion loop check's "last used" position follows
/// libpcre2 10.49's `last_used_ptr` at all three widths: a lookbehind too
/// near the start and a possessive group repeat's iteration end record
/// it, a scan_substring's end and a repeated reference's try past its
/// minimum do not, nor does a lookbehind's in UTF mode. Each row is
/// 10.49's `pcre2_match` answer (`None` for `PCRE2_ERROR_RECURSELOOP`).
fn recursion_loop_last_used_at<U: CodeUnit>() {
    let rows: &[(&str, &str, Option<&[usize]>)] = &[
        (r"(a)(?2)(?(DEFINE)((?(3)|(\1?)(?2))))", "ab", None),
        (r"\1|((.?)++)(?R)", "a", None),
        (r"(*scs:(1)$)|((*scs:(2))?a?)()(?R)", "a", None),
        (
            r"a(?1)(?(DEFINE)((?(2)|((?<!xx))(?1))))",
            "a",
            Some(&[0, 1]),
        ),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?:b?)*+)(?1))))",
            "ac",
            Some(&[0, 2]),
        ),
        (
            r"a(b)(*scs:(1)b)(?2)(?(DEFINE)((?(3)c|(^|)(?2))))",
            "abc",
            Some(&[0, 3, 1, 2]),
        ),
        (r"(q)(?2)(?(DEFINE)((?(3)|(\1?)(?2))))", "zzqw", None),
        (
            r"q(?1)(?(DEFINE)((?(2)|((?<!zzz))(?1))))",
            "yq",
            Some(&[1, 2]),
        ),
        (
            r"q(?1)(?(DEFINE)((?(2)w|((?:k?)*+)(?1))))",
            "xqw",
            Some(&[1, 3]),
        ),
        // A call repeated possessively from two on, of a group that can
        // be empty.
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?3){2,}+)(?1)))(b?))",
            "ac",
            Some(&[0, 2]),
        ),
        // Controls.
        (r"(a)(?2)(?(DEFINE)((?(3)|(\1??)(?2))))", "ab", None),
        (r"a(?1)(?(DEFINE)((?(2)|((?<!x))(?1))))", "a", Some(&[0, 1])),
        (r"a(?1)(?(DEFINE)((?(2)c|((?:b?)*)(?1))))", "ac", None),
        (r"(?R)", "a", None),
    ];
    // In UTF mode the lookbehind too near the start records nothing.
    let utf_rows: &[(&str, &str, Option<&[usize]>)] =
        &[(r"a(?1)(?(DEFINE)((?(2)|((?<!xx))(?1))))", "a", None)];
    for (table, options) in [(rows, 0), (utf_rows, UTF)] {
        for (p, subject, want) in table {
            let values: Vec<u32> = subject.chars().map(u32::from).collect();
            let s = units::<U>(&values, options == UTF);
            let re = compile::<U>(p, options);
            let got = run(&re, &s, 0, 0);
            let ok = match (want, &got) {
                (None, Error(code, _)) => *code == codes::ERROR_RECURSELOOP,
                (Some(w), Match(ov)) => ov == w,
                _ => false,
            };
            assert!(ok, "{p:?} {subject:?} {options:#x} {:?}: {got:?}", U::WIDTH);
        }
    }
}

#[test]
fn recursion_loop_last_used_follows_upstream() {
    recursion_loop_last_used_at::<u8>();
    recursion_loop_last_used_at::<u16>();
    recursion_loop_last_used_at::<u32>();
}

/// #2079: inside a possessive group repeat (upstream's `OP_BRAPOS`), a
/// `(*SKIP:NAME)` does not find the `(*MARK)` of a finished iteration,
/// whose frames `OP_KETRPOS` dropped; it still finds one of the current
/// iteration's and one before the group. Group 0 as libpcre2 10.49 gives
/// it at each width, or `None` for no match.
fn possessive_skip_mark_at<U: CodeUnit>() {
    type Row<'a> = (&'a str, u32, &'a str, Option<(usize, usize)>);
    let rows: &[Row] = &[
        // The issue's rows.
        (r"(?:(*SKIP:n)b(*MARK:n))++", 0, "ba", Some((0, 1))),
        (r"c(?:(*SKIP:n)b(*MARK:n))*+", 0, "cb", Some((0, 2))),
        (r"((*SKIP:n)b(*MARK:n))*+", 0, "b", Some((0, 1))),
        (r"x(?:(*SKIP:zz)q(*MARK:zz))++", 0, "xqqqr", Some((0, 4))),
        (
            r"foo(?:(*SKIP:N)[0-9](*MARK:N))++",
            0,
            "xx foo12; yy",
            Some((3, 8)),
        ),
        (
            r"(?:(*SKIP:n)b(*MARK:n))++",
            NO_AUTO_POSSESS | NO_START_OPTIMIZE,
            "ba",
            Some((0, 1)),
        ),
        // More shapes: alternatives, nesting, `{0,}+` and `{1,}+`, `(*:n)`.
        (r"(?:(*SKIP:n)b(*MARK:n)|c)++", 0, "bca", Some((0, 2))),
        (r"(?:b(*MARK:n)|(*SKIP:n)c)++", 0, "bca", Some((0, 2))),
        (r"(?:(*SKIP:n)(?:b(*MARK:n))+)++", 0, "bba", Some((0, 2))),
        (r"(?:(*SKIP:n)(?:b(*MARK:n)|c))++", 0, "bcba", Some((0, 3))),
        (r"((*SKIP:n)b(*MARK:n))++", 0, "bb", Some((0, 2))),
        (r"(?:(*SKIP:n)b(*MARK:n))++c|bba", 0, "bba", Some((0, 3))),
        (r"(?:(*SKIP:n)b(*MARK:n)){1,}+", 0, "ba", Some((0, 1))),
        (r"(?:(*SKIP:n)b(*MARK:n)){0,}+", 0, "ba", Some((0, 1))),
        (r"x(?:(*SKIP:zz)q(*MARK:zz)){1,}+", 0, "xqqqr", Some((0, 4))),
        (
            r"(?:(*SKIP:n)b(*MARK:n)(*SKIP:n)c?)++",
            0,
            "bba",
            Some((0, 2)),
        ),
        (r"(?:(*SKIP:n)b(*:n))++", 0, "ba", Some((0, 1))),
        (r"(?:(?:(*SKIP:n)b(*MARK:n))++)++", 0, "ba", Some((0, 1))),
        (
            r"(?:(*SKIP:n)b(*MARK:n)(?:b(*MARK:n))++)++",
            0,
            "bbbba",
            Some((0, 4)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n))++c",
            0,
            "bbba",
            Some((1, 3)),
        ),
        // `{n,}+` from two: `n - 1` copies whose marks stay, then
        // upstream's `OP_BRAPOS`.
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)){2,}+c",
            0,
            "bbba",
            Some((1, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)){3,}+c",
            0,
            "bbbba",
            Some((2, 4)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)c?){2,}+c",
            0,
            "bbba",
            Some((1, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)(?:)?){2,}+c",
            0,
            "bbba",
            Some((1, 3)),
        ),
        (
            r"b(?!b)|(?:(*SKIP:n)b(*MARK:n)){2,}+c",
            0,
            "bbba",
            Some((2, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)){2,}+c",
            0,
            "bba",
            Some((0, 2)),
        ),
        (r"(?:(*SKIP:n)b(*MARK:n)){2,}+c", 0, "bbbc", None),
        (r"(?:(*SKIP:n)b(*MARK:n)c?){2,}+c", 0, "bbba", None),
        (
            r"(?:b(*MARK:n)){2,}+(*SKIP:n)c|bba",
            0,
            "bbba",
            Some((1, 4)),
        ),
        (r"(?:b(*MARK:n)){2,}+(*SKIP:n)c|ba", 0, "bbba", Some((2, 4))),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)){2}c",
            0,
            "bbba",
            Some((1, 3)),
        ),
        (r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)){2,5}+c", 0, "bbba", None),
        // `{n,}+` whose body can be empty: an empty iteration leaves the
        // loop through its `NullCheck`, after the hider. With an empty
        // alternative an iteration's `b` fails back into its
        // `(*SKIP:n)`.
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)|){2,}+c",
            0,
            "bbba",
            Some((1, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)|){2,}+c",
            0,
            "bbbba",
            Some((2, 4)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)|){2,}+c",
            0,
            "bba",
            Some((0, 2)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)|){2,}+c",
            0,
            "bbbc",
            Some((1, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)|){3,}+c",
            0,
            "bbbba",
            Some((2, 4)),
        ),
        (r"(?:(*SKIP:n)b(*MARK:n)|){2,}+c", 0, "bbba", None),
        (
            r"b(?!b)|(?:(*SKIP:n)b(*MARK:n)|){2,}+c",
            0,
            "bbba",
            Some((2, 3)),
        ),
        (r"(?:(*SKIP:n)b?(*MARK:n)){2,}+c", 0, "bbbc", Some((0, 4))),
        (r"(?:(*SKIP:n)b?(*MARK:n)){2,}+c", 0, "bbba", None),
        (r"(?:(*SKIP:n)b?(*MARK:n)){2,}+c", 0, "bc", Some((0, 2))),
        (r"(?:(*SKIP:n)b?(*MARK:n)){2,}+c", 0, "c", Some((0, 1))),
        (r"(?:(*SKIP:n)b?(*MARK:n)){2,}+c", 0, "bbb", None),
        (
            r"bb(?!b)|(?:(*SKIP:n)b?(*MARK:n)){2,}+c",
            0,
            "bbbc",
            Some((0, 4)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b?(*MARK:n)){2,}+c",
            0,
            "bbba",
            Some((1, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b?(*MARK:n)){2,}+c",
            0,
            "bc",
            Some((0, 2)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b?(*MARK:n)){2,}+c",
            0,
            "c",
            Some((0, 1)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b?(*MARK:n)){2,}+c",
            0,
            "bbb",
            Some((1, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b?(*MARK:n)){3,}+c",
            0,
            "bbbba",
            Some((2, 4)),
        ),
        (r"(?:(*SKIP:n)b?(*MARK:n)){3,}+c", 0, "bbbbc", Some((0, 5))),
        // The same with a recursion in the pattern, so that each
        // iteration from the `n`th also ends with a used marker (#2078).
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)|){2,}+c|x(?R)",
            0,
            "bbba",
            Some((1, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)|){2,}+c|x(?R)",
            0,
            "bbbba",
            Some((2, 4)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)|){3,}+c|x(?R)",
            0,
            "bbbba",
            Some((2, 4)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b?(*MARK:n)){2,}+c|x(?R)",
            0,
            "bbba",
            Some((1, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b?(*MARK:n)){2,}+c|x(?R)",
            0,
            "bbbbc",
            Some((0, 5)),
        ),
        (
            r"(a)?(?:(*SKIP:n)b?(*MARK:n)){2,}+c|x(?1)",
            0,
            "bbbc",
            Some((0, 4)),
        ),
        (
            r"bb(?!b)|(a)?(?:(*SKIP:n)b?(*MARK:n)){2,}+c|x(?1)",
            0,
            "bbbba",
            Some((2, 4)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)){2,}+c|x(?R)",
            0,
            "bbbc",
            Some((1, 3)),
        ),
        (
            r"bb(?!b)|(?:(*SKIP:n)b(*MARK:n)){2,}+c|x(?R)",
            0,
            "bbbbc",
            Some((2, 4)),
        ),
        // The used marker records the iteration's end for the recursion
        // loop check: the plain `{2,}` form is `PCRE2_ERROR_RECURSELOOP`
        // in 10.49's interpreter.
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?:(*SKIP:n)b?(*MARK:n)){2,}+)(?1))))",
            0,
            "ac",
            Some((0, 2)),
        ),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?:(*SKIP:n)b?(*MARK:n)){3,}+)(?1))))",
            0,
            "ac",
            Some((0, 2)),
        ),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?:(*SKIP:n)b?(*MARK:n)){2,}+)(?1))))",
            0,
            "abc",
            Some((0, 3)),
        ),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?:(*SKIP:n)b(*MARK:n)|){2,}+)(?1))))",
            0,
            "abbc",
            None,
        ),
        // Controls, which agreed before: another name, a repeat that is
        // not possessive, the (*SKIP:n) after the loop, an unnamed
        // (*SKIP), #244's completed atomic group, a mark of the current
        // iteration, marks before the loop, counted repeats and `?+`
        // (upstream's atomic groups).
        (r"(?:(*SKIP:n)b(*MARK:other))++", 0, "ba", Some((0, 1))),
        (r"(?:(*SKIP:n)b(*MARK:n))+", 0, "ba", None),
        (r"(?:b(*MARK:n))++(*SKIP:n)c|.a", 0, "bba", Some((1, 3))),
        (r"(?:b(*MARK:n))*+(*SKIP:n)c|.a", 0, "bba", Some((1, 3))),
        (r"(?:(*SKIP)b(*MARK:n))++", 0, "ba", None),
        (r"^(?:(?>a(*:m))(*SKIP:m)x|.*)$", 0, "ab", None),
        (r"(?>(?:b(*MARK:n))+)(*SKIP:n)c|.a", 0, "bba", Some((1, 3))),
        (r"(?:(*MARK:n)b(*SKIP:n)x|b)++", 0, "bba", None),
        (
            r"(?:b(*MARK:n)(?:c|(*SKIP:n)d))++",
            0,
            "bcbbd",
            Some((3, 5)),
        ),
        (r"(?:(?=b(*MARK:n))b(*SKIP:n)c?)++", 0, "bba", Some((0, 2))),
        (
            r"bbb|xb(*MARK:n)(?:b|(*SKIP:n)c)++d",
            0,
            "xbbbbe",
            Some((2, 5)),
        ),
        (
            r"bbb|xb(*MARK:n)(?:b|(*SKIP:n)c)*+d",
            0,
            "xbbbbe",
            Some((2, 5)),
        ),
        (r"bbb|xb(?:b|(*SKIP:n)c)++d", 0, "xbbbbe", Some((1, 4))),
        (r"(?:(*SKIP:n)b(*MARK:n)){1,3}+", 0, "ba", None),
        (r"(?:(*SKIP:n)b(*MARK:n)){0,5}+", 0, "ba", Some((1, 1))),
        (r"(?:(*SKIP:n)b(*MARK:n)){2}+", 0, "bba", Some((0, 2))),
        (r"x(?:(*SKIP:zz)q(*MARK:zz)){1,4}+", 0, "xqqqr", None),
        (r"(?:(*SKIP:n)b(*MARK:n))?+", 0, "ba", Some((0, 1))),
        (r"c(?:(*SKIP:n)b(*MARK:n))?+", 0, "cb", Some((0, 2))),
        (r"(?:a|ab)++c", 0, "abc", None),
        (r"(?:a|ab)*+c", 0, "abc", Some((2, 3))),
    ];
    for &(p, options, subject, want) in rows {
        let values: Vec<u32> = subject.chars().map(u32::from).collect();
        let s = units::<U>(&values, false);
        let re = compile::<U>(p, options);
        let got = match run(&re, &s, 0, 0) {
            Match(ov) => Some((ov[0], ov[1])),
            NoMatch => None,
            Error(code, at) => panic!("{p:?} {subject:?} {:?}: error {code} at {at}", U::WIDTH),
        };
        assert_eq!(got, want, "{p:?} {subject:?} {options:#x} {:?}", U::WIDTH);
    }
}

#[test]
fn possessive_skip_ignores_finished_iterations_marks() {
    possessive_skip_mark_at::<u8>();
    possessive_skip_mark_at::<u16>();
    possessive_skip_mark_at::<u32>();
}

/// #2079: the mark a call reports once a finished iteration's mark frame
/// is passed over, including a mark set inside a group the iteration
/// calls. Group 0 and the reported mark as libpcre2 10.49 gives them at
/// each width (`None` for no match).
fn possessive_skip_reported_mark_at<U: CodeUnit>() {
    type Row<'a> = (&'a str, &'a str, Option<(usize, usize)>, Option<&'a str>);
    let rows: &[Row] = &[
        (r"(?:(*SKIP:n)b(*MARK:n))++", "ba", Some((0, 1)), Some("n")),
        (
            r"(?:(*SKIP:n)b(*MARK:n))++",
            "bbba",
            Some((0, 3)),
            Some("n"),
        ),
        (r"(?:(*SKIP:n)b(*MARK:n)){2,}+c", "bbbc", None, Some("n")),
        (r"(?:(*SKIP:n)b(*MARK:n)){2,}+c", "ba", None, None),
        (
            r"(?:(*SKIP:n)(?1))++(?(DEFINE)(b(*MARK:n)))",
            "ba",
            Some((0, 1)),
            Some("n"),
        ),
        (
            r"(?:(*SKIP:n)(?1))++(?(DEFINE)(b(*MARK:n)))",
            "bbba",
            Some((0, 3)),
            Some("n"),
        ),
        (
            r"(?:(*SKIP:n)(?1)){2,}+c(?(DEFINE)(b(*MARK:n)))",
            "bbbc",
            None,
            Some("n"),
        ),
    ];
    for &(p, subject, want, want_mark) in rows {
        let re = compile::<U>(p, 0);
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
        let o = re
            .match_at(
                &pat::<U>(subject),
                0,
                &MatchOptions::default(),
                &mut st,
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{p:?} {subject:?} {:?}: error {}", U::WIDTH, e.code));
        let got = match o.status {
            MatchStatus::Matched => Some((ov[0], ov[1])),
            _ => None,
        };
        let mark = o.mark.and_then(|at| re.mark(at)).map(|m| m.to_vec());
        let want_mark = want_mark.map(pat::<U>);
        assert_eq!(
            (got, mark),
            (want, want_mark),
            "{p:?} {subject:?} {:?}",
            U::WIDTH
        );
    }
}

#[test]
fn possessive_skip_reports_marks_as_upstream() {
    possessive_skip_reported_mark_at::<u8>();
    possessive_skip_reported_mark_at::<u16>();
    possessive_skip_reported_mark_at::<u32>();
}
