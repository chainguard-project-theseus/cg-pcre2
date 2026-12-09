//! Compile-time effects through `Regex` (issues #98 and #99): the compile
//! context's character tables reach parsing and lowering, and a CR or LF
//! in a class sets `PCRE2_INFO_HASCRORLF` for the CRLF advance.
//!
//! The Latin-1 expectations were checked against PCRE2 10.49's `pcre2test`
//! with `locale=fr_FR.ISO8859-1`; the CRLF case is testinput2's
//! `/[\r\n]A/newline=crlf`.
#![allow(clippy::panic, clippy::unwrap_used)]

use std::sync::Arc;

use cg_pcre2::dfa::dfa_match;
use cg_pcre2::maketables::{self, CLocale, Ctype};
use cg_pcre2::options::{CASELESS, EXTENDED, UNSET};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};

/// ISO 8859-1's `<ctype.h>`, as glibc's fr_FR.ISO-8859-1 answers it for
/// the letters.
struct Latin1;

fn upper(c: u8) -> bool {
    c.is_ascii_uppercase() || matches!(c, 0xc0..=0xd6 | 0xd8..=0xde)
}

fn lower(c: u8) -> bool {
    c.is_ascii_lowercase() || matches!(c, 0xdf..=0xf6 | 0xf8..=0xff)
}

impl Ctype for Latin1 {
    fn is_alnum(&self, c: u8) -> bool {
        self.is_alpha(c) || c.is_ascii_digit()
    }
    fn is_alpha(&self, c: u8) -> bool {
        upper(c) || lower(c)
    }
    fn is_cntrl(&self, c: u8) -> bool {
        CLocale.is_cntrl(c)
    }
    fn is_digit(&self, c: u8) -> bool {
        c.is_ascii_digit()
    }
    fn is_graph(&self, c: u8) -> bool {
        c.is_ascii_graphic() || c >= 0xa1
    }
    fn is_lower(&self, c: u8) -> bool {
        lower(c)
    }
    fn is_print(&self, c: u8) -> bool {
        self.is_graph(c) || c == b' ' || c == 0xa0
    }
    fn is_punct(&self, c: u8) -> bool {
        self.is_graph(c) && !self.is_alnum(c)
    }
    fn is_space(&self, c: u8) -> bool {
        CLocale.is_space(c)
    }
    fn is_upper(&self, c: u8) -> bool {
        upper(c)
    }
    fn is_xdigit(&self, c: u8) -> bool {
        c.is_ascii_hexdigit()
    }
    fn to_lower(&self, c: u8) -> i32 {
        i32::from(if upper(c) { c + 0x20 } else { c })
    }
    fn to_upper(&self, c: u8) -> i32 {
        i32::from(if lower(c) && c != 0xdf && c != 0xff {
            c - 0x20
        } else {
            c
        })
    }
}

/// ISO 8859-15 for the one pair that matters here: `0xbe` is Ÿ, the upper
/// case of ÿ (`0xff`), so `fcc[0xff]` is `0xbe`. The other bytes are
/// [`Latin1`]'s.
struct Latin9;

impl Ctype for Latin9 {
    fn is_alnum(&self, c: u8) -> bool {
        self.is_alpha(c) || c.is_ascii_digit()
    }
    fn is_alpha(&self, c: u8) -> bool {
        c == 0xbe || Latin1.is_alpha(c)
    }
    fn is_cntrl(&self, c: u8) -> bool {
        Latin1.is_cntrl(c)
    }
    fn is_digit(&self, c: u8) -> bool {
        Latin1.is_digit(c)
    }
    fn is_graph(&self, c: u8) -> bool {
        Latin1.is_graph(c)
    }
    fn is_lower(&self, c: u8) -> bool {
        Latin1.is_lower(c)
    }
    fn is_print(&self, c: u8) -> bool {
        Latin1.is_print(c)
    }
    fn is_punct(&self, c: u8) -> bool {
        self.is_graph(c) && !self.is_alnum(c)
    }
    fn is_space(&self, c: u8) -> bool {
        Latin1.is_space(c)
    }
    fn is_upper(&self, c: u8) -> bool {
        c == 0xbe || Latin1.is_upper(c)
    }
    fn is_xdigit(&self, c: u8) -> bool {
        Latin1.is_xdigit(c)
    }
    fn to_lower(&self, c: u8) -> i32 {
        if c == 0xbe { 0xff } else { Latin1.to_lower(c) }
    }
    fn to_upper(&self, c: u8) -> i32 {
        if c == 0xff { 0xbe } else { Latin1.to_upper(c) }
    }
}

/// ISO 8859-7 (el_GR) for its sigmas, the case flip that is not its own
/// inverse: final sigma (`0xf2`) and small sigma (`0xf3`) both upper-case
/// to capital sigma (`0xd3`), which lower-cases to small sigma. So
/// `fcc[0xf2]` is `0xd3` but `lcc[0xd3]` is `0xf3`. The other bytes are
/// the C locale's.
struct Sigma;

impl Ctype for Sigma {
    fn is_alnum(&self, c: u8) -> bool {
        self.is_alpha(c) || c.is_ascii_digit()
    }
    fn is_alpha(&self, c: u8) -> bool {
        self.is_upper(c) || self.is_lower(c)
    }
    fn is_cntrl(&self, c: u8) -> bool {
        CLocale.is_cntrl(c)
    }
    fn is_digit(&self, c: u8) -> bool {
        CLocale.is_digit(c)
    }
    fn is_graph(&self, c: u8) -> bool {
        matches!(c, 0xd3 | 0xf2 | 0xf3) || CLocale.is_graph(c)
    }
    fn is_lower(&self, c: u8) -> bool {
        matches!(c, 0xf2 | 0xf3) || CLocale.is_lower(c)
    }
    fn is_print(&self, c: u8) -> bool {
        matches!(c, 0xd3 | 0xf2 | 0xf3) || CLocale.is_print(c)
    }
    fn is_punct(&self, c: u8) -> bool {
        self.is_graph(c) && !self.is_alnum(c)
    }
    fn is_space(&self, c: u8) -> bool {
        CLocale.is_space(c)
    }
    fn is_upper(&self, c: u8) -> bool {
        c == 0xd3 || CLocale.is_upper(c)
    }
    fn is_xdigit(&self, c: u8) -> bool {
        CLocale.is_xdigit(c)
    }
    fn to_lower(&self, c: u8) -> i32 {
        if c == 0xd3 { 0xf3 } else { CLocale.to_lower(c) }
    }
    fn to_upper(&self, c: u8) -> i32 {
        if matches!(c, 0xf2 | 0xf3) {
            0xd3
        } else {
            CLocale.to_upper(c)
        }
    }
}

fn options(options: u32, latin1: bool) -> CompileOptions {
    let mut o = CompileOptions::with_options(options);
    if latin1 {
        o.tables = Some(Arc::new(maketables::build(&Latin1)));
    }
    o
}

/// Where `pattern` first matches in `subject`, if it does.
fn find(pattern: &[u8], o: &CompileOptions, subject: &[u8]) -> Option<(usize, usize)> {
    let re = Regex::new(pattern, o)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)));
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    let mut st = MatchState::new();
    let out = re
        .match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov)
        .unwrap();
    match out.status {
        MatchStatus::Matched => Some((ov[0], ov[1])),
        MatchStatus::NoMatch => None,
        MatchStatus::Partial => panic!("partial"),
    }
}

#[test]
fn latin1_tables_reach_the_compiler() {
    for (pattern, opts, subject, with_tables, default) in [
        (
            &br"[[:alpha:]]+"[..],
            0,
            &b"-\xe9\xc9-"[..],
            Some((1, 3)),
            None,
        ),
        (br"\w+", 0, b"-\xe9t\xe9-", Some((1, 4)), Some((2, 3))),
        (br"[\w]+", 0, b"-\xe9t\xe9-", Some((1, 4)), Some((2, 3))),
        (br"\xe9", CASELESS, b"\xc9", Some((0, 1)), None),
        (br"[\xe0-\xe2]", CASELESS, b"\xc1", Some((0, 1)), None),
        (br"[[:^alpha:]]", 0, b"\xe9\xd7", Some((1, 2)), Some((0, 1))),
        (br"\W", 0, b"\xe9\xd7", Some((1, 2)), Some((0, 1))),
    ] {
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(
            find(pattern, &options(opts, true), subject),
            with_tables,
            "{name}"
        );
        assert_eq!(
            find(pattern, &options(opts, false), subject),
            default,
            "{name}"
        );
    }
}

/// Issue #967: a caseless `0xff` first or required code unit keeps its
/// caseless flag when the tables give `0xff` another case, so its other
/// case matches on the first call, on later calls and on later compiles
/// alike (ABI-039; libpcre2 10.49 answers no match, its `< 255` test).
#[test]
fn caseless_ff_has_its_locale_other_case() {
    let tables = Arc::new(maketables::build(&Latin9));
    let o = || {
        let mut o = CompileOptions::with_options(0);
        o.tables = Some(Arc::clone(&tables));
        o
    };
    for (pattern, subject, first, last) in [
        // Anchored, so its required unit is not kept.
        (&br"(?i)^\xff+$"[..], &b"\xbe"[..], true, false),
        (br"(?i)\xff", b"-\xbe", true, false),
        (br"(?i)a+\xff", b"A\xbe", true, true),
        (br"(?i)\xffx", b"\xbeX", true, true),
    ] {
        let name = String::from_utf8_lossy(pattern);
        for compile in 0..3 {
            let re = Regex::new(pattern, &o()).unwrap();
            let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
            let mut st = MatchState::new();
            for call in 0..100 {
                let out = re
                    .match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov)
                    .unwrap();
                assert_eq!(
                    out.status,
                    MatchStatus::Matched,
                    "{name}: compile {compile}, call {call}"
                );
            }
            let info = re.info();
            assert_eq!(info.first_code_caseless, first, "{name} first");
            assert_eq!(info.last_code_caseless, last, "{name} last");
            // Another compile with the same tables in between.
            Regex::new(br"(?i)[\xfe\xbe]x", &o()).unwrap();
        }
    }
}

/// Whether `pattern` matches `subject` on the pattern's full compile
/// ([`Regex::new_tiered_up`]), whose start-of-match facts the fast tier
/// does not use.
fn finds_tiered_up(pattern: &[u8], o: &CompileOptions, subject: &[u8]) -> bool {
    let re = Regex::new_tiered_up(pattern, o)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)));
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    let out = re
        .match_at(
            subject,
            0,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
        )
        .unwrap();
    match out.status {
        MatchStatus::Matched => true,
        MatchStatus::NoMatch => false,
        MatchStatus::Partial => panic!("partial"),
    }
}

/// Issue #947: under tables whose case flip is not its own inverse, a
/// caseless character not repeated matches what has its `lcc`, a repeated
/// one matches it and its `fcc`, and the first of `{1,n}` is the former
/// (ABI-041). Each expectation is libpcre2 10.49's `pcre2_match` with the
/// same tables; the last three are its answer with `PCRE2_NO_START_OPTIMIZE`
/// (its start-of-match optimization reads `fcc` and skips the match). Both
/// the fast tier and the full compile give each one (#1314).
#[test]
fn one_way_case_flip_follows_upstreams_matcher() {
    let mut o = CompileOptions::with_options(0);
    o.tables = Some(Arc::new(maketables::build(&Sigma)));
    for (pattern, subject, want) in [
        (&br"(?i)^\xf2$"[..], &b"\xd3"[..], false),
        (br"(?i)^\xf2$", b"\xf2", true),
        (br"(?i)^[\xf2]$", b"\xd3", false),
        (br"(?i)^[\xf2-\xf2]$", b"\xd3", false),
        (br"(?i)^\xf2{1}$", b"\xd3", false),
        (br"(?i)\xf2", b"-\xd3", false),
        (br"(?i)^\xf2\xf2$", b"\xd3\xd3", false),
        (br"(?i)^(?:\xf2)+$", b"\xd3", false),
        (br"(?i)^\xf2+$", b"\xd3", true),
        (br"(?i)^\xf2?$", b"\xd3", true),
        (br"(?i)^\xf2{2}$", b"\xd3\xd3", true),
        (br"(?i)^\xf2{2,3}$", b"\xd3\xd3", true),
        (br"(?i)^\xf2{1,3}$", b"\xf2\xd3", true),
        (br"(?i)^\xf2{1,3}$", b"\xd3\xf2", false),
        (br"(?i)^\xf2{1,2}+$", b"\xd3", false),
        (br"(?i)^[\xf2]+$", b"\xd3", true),
        (br"(?i)^[\xf2]?$", b"\xd3", true),
        (br"(?i)^[\xf2]{1,2}$", b"\xd3", false),
        (br"(?i)^[\xf2]{1,2}$", b"\xf2\xd3", true),
        (br"(?i)^\xf3$", b"\xd3", true),
        (br"(?i)^\xd3$", b"\xf3", true),
        (br"(?i)^[^\xf2]$", b"\xd3", false),
        (br"(?i)^(\xf2)\1$", b"\xf2\xd3", false),
        (br"(?i)^(\xf3)\1$", b"\xf3\xd3", true),
        (br"^[\xf2\xd3]$", b"\xd3", false),
        (br"^[\xf2\xd3]$", b"\xf2", true),
        (br"^[\xf2\xd3]+$", b"\xd3", true),
        (br"^[\xf2\xd3]{1,2}$", b"\xd3", false),
        (br"^[\xd3\xf3]$", b"\xf3", true),
        (br"(?i)(?=\xf2).", b"\xf2", true),
        (br"^[\xd3\xf2]$", b"\xf2", true),
        (br"[\xd3\xf2]", b"-\xf2", true),
    ] {
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(find(pattern, &o, subject).is_some(), want, "{name}");
        assert_eq!(
            finds_tiered_up(pattern, &o, subject),
            want,
            "{name} tiered up"
        );
    }
}

/// Whether `pcre2_dfa_match` finds a match of `pattern` in `subject`.
fn dfa_finds(pattern: &[u8], o: &CompileOptions, subject: &[u8]) -> bool {
    let re = Regex::new(pattern, o)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)));
    let mut ws = vec![0; 1000];
    let mut ov = vec![UNSET; 2];
    let out = dfa_match(
        &re,
        subject,
        0,
        &MatchOptions::default(),
        &mut ws,
        &mut ov,
        None,
    )
    .unwrap();
    match out.status {
        MatchStatus::Matched => true,
        MatchStatus::NoMatch => false,
        MatchStatus::Partial => panic!("partial"),
    }
}

/// Issue #947 under the sigma block, through `pcre2_dfa_match`: it reads
/// an unrepeated caseless character by `lcc` as upstream's DFA does, and
/// it drops the study's start-of-match facts where the tables make them
/// skip a start the matcher takes (#1314), so the last three rows match.
/// Each expectation is libpcre2 10.49's `pcre2_dfa_match` with the same
/// tables, the last three with `PCRE2_NO_START_OPTIMIZE` (ABI-041).
#[test]
fn one_way_case_flip_through_the_dfa() {
    let mut o = CompileOptions::with_options(0);
    o.tables = Some(Arc::new(maketables::build(&Sigma)));
    for (pattern, subject, want) in [
        (&br"(?i)^\xf2$"[..], &b"\xd3"[..], false),
        (br"(?i)^\xf2+$", b"\xd3", true),
        (br"(?i)^\xf3$", b"\xd3", true),
        (br"(?i)(?=\xf2).", b"\xf2", true),
        (br"^[\xd3\xf2]$", b"\xf2", true),
        (br"[\xd3\xf2]", b"-\xf2", true),
    ] {
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(dfa_finds(pattern, &o, subject), want, "{name}");
    }
}

/// Issue #947 under a hand-built block whose `fcc` is its own inverse but
/// disagrees with `lcc`: the C locale's, with `fcc` pairing `0xc1` and
/// `0xe1` and `lcc[0xc1] = 0xe2`, while `0xe2` keeps no `fcc` partner.
/// An unrepeated caseless `\xe2` takes what has its `lcc` (so `\xc1`), a
/// repeated one only itself and its `fcc` partners (none). Each
/// expectation is libpcre2 10.49's `pcre2_match` with the same tables and
/// `PCRE2_NO_START_OPTIMIZE | PCRE2_NO_AUTO_POSSESS`. Without the second
/// option the `(?i)\xc1+\xe2` row loses its match: upstream's
/// auto-possessification lists `\xe2` by `fcc` as `{0xe2}` and makes
/// `\xc1+` possessive (ABI-041). Without the first, the last five lose
/// theirs: upstream's first code unit, required code unit or start bitmap
/// has `\xe2` and not `\xc1`. cg-pcre2 drops those facts under such
/// tables (#1314), on both tiers of `pcre2_match` and in
/// `pcre2_dfa_match`.
#[test]
fn lcc_and_fcc_disagreeing_follow_upstreams_matcher() {
    let mut tables = maketables::build(&CLocale);
    tables[0xc1] = 0xe2;
    tables[256 + 0xc1] = 0xe1;
    tables[256 + 0xe1] = 0xc1;
    let mut o = CompileOptions::with_options(0);
    o.tables = Some(Arc::new(tables));
    for (pattern, subject, want) in [
        (&br"(?i)^\xe2$"[..], &b"\xc1"[..], true),
        (br"(?i)^\xe2+$", b"\xc1", false),
        (br"(?i)^\xe2{1,2}$", b"\xc1\xc1", false),
        (br"(?i)^\xe2{1,2}$", b"\xc1\xe2", true),
        (br"(?i)^\xc1$", b"\xe1", false),
        (br"(?i)^\xc1+$", b"\xe1", true),
        (br"(?i)\xc1+\xe2", b"\xc1\xc1", true),
        (br"(?i)\xe2", b"-\xc1", true),
        (br"(?i)x\xe2", b"x\xc1", true),
        (br"(?i)\xe2x", b"-\xc1x", true),
        (br"(?i)[\xe2]", b"-\xc1", true),
        (br"(?i)(?:\xe2|z)", b"-\xc1", true),
    ] {
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(find(pattern, &o, subject).is_some(), want, "{name}");
        assert_eq!(
            finds_tiered_up(pattern, &o, subject),
            want,
            "{name} tiered up"
        );
        assert_eq!(dfa_finds(pattern, &o, subject), want, "{name} dfa");
    }
}

/// #1314 under a hand-built block whose `fcc` pairs `0xc9` and `0xe9` and
/// is its own inverse, with `lcc[0xc9] = 0xe9`, but where `0xca`, which
/// has no `fcc` partner, shares that `lcc`. An unrepeated caseless `\xc9`
/// takes `\xca` too, while the study's facts name `\xc9` and `\xe9`; a
/// repeated one does not. Each expectation is libpcre2 10.49's
/// `pcre2_match` and `pcre2_dfa_match` with the same tables and
/// `PCRE2_NO_START_OPTIMIZE`.
#[test]
fn a_shared_lcc_beyond_the_fcc_pair_drops_the_start_facts() {
    let mut tables = maketables::build(&CLocale);
    tables[256 + 0xc9] = 0xe9;
    tables[256 + 0xe9] = 0xc9;
    tables[0xc9] = 0xe9;
    tables[0xca] = 0xe9;
    let mut o = CompileOptions::with_options(0);
    o.tables = Some(Arc::new(tables));
    for (pattern, subject, want) in [
        (&br"(?i)\xc9"[..], &b"-\xca"[..], true),
        (br"(?i)\xc9", b"-\xe9", true),
        (br"(?i)^\xc9$", b"\xca", true),
        (br"(?i)^\xc9+$", b"\xca", false),
        (br"(?i)x\xc9", b"x\xca", true),
    ] {
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(find(pattern, &o, subject).is_some(), want, "{name}");
        assert_eq!(
            finds_tiered_up(pattern, &o, subject),
            want,
            "{name} tiered up"
        );
        assert_eq!(dfa_finds(pattern, &o, subject), want, "{name} dfa");
    }
}

/// #1314 under the sigma block with `lcc[0xb5] = 0xf2`: final sigma's
/// `lcc` class is `{0xb5, 0xf2}`, while its `fcc` goes to `0xd3` and not
/// back. An unrepeated caseless `\xf2` takes `\xb5`, and a fact naming
/// `\xf2` is dropped though nothing else's `fcc` is `\xf2`. Each
/// expectation is libpcre2 10.49's `pcre2_match` and `pcre2_dfa_match`
/// with the same tables and `PCRE2_NO_START_OPTIMIZE`.
#[test]
fn a_one_way_flip_with_a_wider_lcc_class_drops_the_start_facts() {
    let mut tables = maketables::build(&Sigma);
    tables[0xb5] = 0xf2;
    let mut o = CompileOptions::with_options(0);
    o.tables = Some(Arc::new(tables));
    for (pattern, subject, want) in [
        (&br"(?i)\xf2"[..], &b"-\xb5"[..], true),
        (br"(?i)x\xf2", b"x\xb5", true),
        (br"(?i)\xf2", b"-\xd3", false),
    ] {
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(find(pattern, &o, subject).is_some(), want, "{name}");
        assert_eq!(
            finds_tiered_up(pattern, &o, subject),
            want,
            "{name} tiered up"
        );
        assert_eq!(dfa_finds(pattern, &o, subject), want, "{name} dfa");
    }
}

/// #1314 under a hand-built block whose `fcc` pairs `0xc1` and `0xe1` and
/// is its own inverse, but whose `lcc` puts them in two classes, each with
/// one other character: `lcc[0xc1] = 0xe2` and `lcc[0xe1] = 0xe3`. Each
/// class has two members, as the pair does, but not the pair's. An
/// unrepeated caseless `\xc1` takes `\xe2` and not `\xe1`. Each
/// expectation is libpcre2 10.49's `pcre2_match` and `pcre2_dfa_match`
/// with the same tables and `PCRE2_NO_START_OPTIMIZE`.
#[test]
fn lcc_classes_across_an_fcc_pair_drop_the_start_facts() {
    let mut tables = maketables::build(&CLocale);
    tables[256 + 0xc1] = 0xe1;
    tables[256 + 0xe1] = 0xc1;
    tables[0xc1] = 0xe2;
    tables[0xe1] = 0xe3;
    let mut o = CompileOptions::with_options(0);
    o.tables = Some(Arc::new(tables));
    for (pattern, subject, want) in [
        (&br"(?i)\xc1"[..], &b"-\xe2"[..], true),
        (br"(?i)\xe1", b"-\xe3", true),
        (br"(?i)\xc1+", b"-\xe1", true),
    ] {
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(find(pattern, &o, subject).is_some(), want, "{name}");
        assert_eq!(
            finds_tiered_up(pattern, &o, subject),
            want,
            "{name} tiered up"
        );
        assert_eq!(dfa_finds(pattern, &o, subject), want, "{name} dfa");
    }
}

/// #1314 under a hand-built block whose `fcc` takes `0xc1` to the ASCII
/// `[` (`0x5b`) and not back, with `lcc[0xc1] = 0x5b` too: `0xc1`'s `lcc`
/// class is `{0x5b, 0xc1}`, its `fcc` pair, but `[` pairs with itself.
/// The study turns the class `[\[\xc1]` into a caseless first code unit
/// `[`, whose pair is `[` alone, and would skip `\xc1`. Each expectation
/// is libpcre2 10.49's `pcre2_match` and `pcre2_dfa_match` with the same
/// tables and `PCRE2_NO_START_OPTIMIZE`.
#[test]
fn an_fcc_partner_below_128_that_does_not_flip_back_drops_the_start_facts() {
    let mut tables = maketables::build(&CLocale);
    tables[256 + 0xc1] = 0x5b;
    tables[0xc1] = 0x5b;
    let mut o = CompileOptions::with_options(0);
    o.tables = Some(Arc::new(tables));
    for (pattern, subject, want) in [
        (&br"[\[\xc1]"[..], &b"-\xc1"[..], true),
        (br"[\xc1\[]", b"-\xc1", true),
        (br"[\[\xc1]", b"-[", true),
        (br"[\[\xc1]", b"-a", false),
    ] {
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(find(pattern, &o, subject).is_some(), want, "{name}");
        assert_eq!(
            finds_tiered_up(pattern, &o, subject),
            want,
            "{name} tiered up"
        );
        assert_eq!(dfa_finds(pattern, &o, subject), want, "{name} dfa");
    }
}

#[test]
fn c_locale_tables_match_the_default() {
    let mut o = CompileOptions::with_options(EXTENDED);
    o.tables = Some(Arc::new(maketables::build(&CLocale)));
    let d = CompileOptions::with_options(EXTENDED);
    for (pattern, subject) in [
        (&br"\d+ \s \w+"[..], &b"12 \x0b_a"[..]),
        (br"[[:alnum:]]+", b"_ab9_"),
        (br"(?i)ab[c-e]", b"ABD"),
    ] {
        assert_eq!(find(pattern, &o, subject), find(pattern, &d, subject));
    }
}

#[test]
fn cr_or_lf_in_a_class_sets_hascrorlf() {
    let mut o = CompileOptions::with_options(0);
    o.newline = 3; // PCRE2_NEWLINE_CRLF
    // testinput2: /[\r\n]A/newline=crlf matches \nA in \r\nA. Without
    // the flag, the CRLF advance would skip the \n after the failed
    // attempt at the \r.
    for pattern in [&br"[\r\n]A"[..], br"[\n]A", br"[a\n]A", br"[\x00-\x0a]A"] {
        let re = Regex::new(pattern, &o).unwrap();
        assert!(
            re.info().has_cr_or_lf,
            "{}",
            String::from_utf8_lossy(pattern)
        );
        assert_eq!(find(pattern, &o, b"\r\nA"), Some((1, 3)));
    }
    // Negative: a class without CR or LF named leaves it unset, and the
    // advance skips the LF.
    for pattern in [&br"[^x]A"[..], br"\sA", br"[\s]A"] {
        let re = Regex::new(pattern, &o).unwrap();
        assert!(
            !re.info().has_cr_or_lf,
            "{}",
            String::from_utf8_lossy(pattern)
        );
        assert_eq!(find(pattern, &o, b"\r\nA"), None);
    }
}
