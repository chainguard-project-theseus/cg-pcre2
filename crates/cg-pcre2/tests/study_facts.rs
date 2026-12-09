//! Compile-time facts against PCRE2 10.49: `PCRE2_INFO_ALLOPTIONS`,
//! `BACKREFMAX`, `HASCRORLF`, and the first and last code units
//! (`FIRSTCODETYPE`/`FIRSTCODEUNIT`, `LASTCODETYPE`/`LASTCODEUNIT`).
//!
//! Every row is what `pcre2_pattern_info` returns for the pattern on
//! libpcre2 10.49, with the compile options and extra options shown. The
//! first rows of each table are the differential fuzzer's findings; the
//! rest are neighbours that already agreed and must keep agreeing.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::options::{
    ALLOW_EMPTY_CLASS, ALT_CIRCUMFLEX, ALT_EXTENDED_CLASS, ALT_VERBNAMES, ANCHORED, AUTO_CALLOUT,
    CASELESS, CodeUnitKind, DOLLAR_ENDONLY, DOTALL, DUPNAMES, EXTENDED, EXTENDED_MORE,
    EXTRA_ALLOW_LOOKAROUND_BSK, EXTRA_ALLOW_SURROGATE_ESCAPES, EXTRA_ALT_BSUX, EXTRA_ASCII_BSD,
    EXTRA_ASCII_BSS, EXTRA_ASCII_BSW, EXTRA_ASCII_DIGIT, EXTRA_ASCII_POSIX,
    EXTRA_BAD_ESCAPE_IS_LITERAL, EXTRA_CASELESS_RESTRICT, EXTRA_ESCAPED_CR_IS_LF, EXTRA_MATCH_LINE,
    EXTRA_MATCH_WORD, EXTRA_NO_BS0, EXTRA_PYTHON_OCTAL, EXTRA_TURKISH_CASING, FIRSTLINE,
    MATCH_INVALID_UTF, MULTILINE, NEVER_UCP, NO_DOTSTAR_ANCHOR, UCP, UNGREEDY, UNSET, UTF,
};

use cg_pcre2::dfa::DfaPattern;
use cg_pcre2::{CompileOptions, Info, MatchOptions, MatchState, MatchStatus, Regex, codes};

/// A pattern, its compile options and extra options, and what
/// `pcre2_pattern_info` reports for it, as `all=` (ALLOPTIONS, hex),
/// `br=` (BACKREFMAX), `crlf=` (HASCRORLF), `first=` (FIRSTCODETYPE and
/// FIRSTCODEUNIT) and `last=` (LASTCODETYPE and LASTCODEUNIT); a unit is
/// 0 unless its type is 1.
type Row = (&'static [u8], u32, u32, &'static str);

fn kind(k: CodeUnitKind) -> u32 {
    match k {
        CodeUnitKind::None => 0,
        CodeUnitKind::Fixed => 1,
        CodeUnitKind::StartOfLine => 2,
    }
}

/// The facts of `info` in [`Row`]'s format.
fn render(info: &Info) -> String {
    let unit = |k: CodeUnitKind, u: u32| {
        let u = if k == CodeUnitKind::Fixed { u } else { 0 };
        format!("{}/{u}", kind(k))
    };
    format!(
        "all={:08x} br={} crlf={} first={} last={}",
        info.all_options,
        info.backref_max,
        u32::from(info.has_cr_or_lf),
        unit(info.first_code_type, info.first_code_unit),
        unit(info.last_code_type, info.last_code_unit),
    )
}

/// `PCRE2_INFO_MINLENGTH`, as `min=`.
fn render_min(info: &Info) -> String {
    format!("min={}", info.min_length)
}

/// `PCRE2_INFO_FIRSTBITMAP` (pcre2test's "Starting code units"), as `bm=`
/// and the 32 bytes in hex, or `bm=-` when there is none.
fn render_bitmap(info: &Info) -> String {
    match info.first_bitmap {
        Some(map) => map.iter().fold(String::from("bm="), |mut s, b| {
            s.push_str(&format!("{b:02x}"));
            s
        }),
        None => String::from("bm=-"),
    }
}

fn check(table: &[Row]) {
    check_with(table, render);
}

/// Compares `show(info)` with each row's expectation.
fn check_with(table: &[Row], show: fn(&Info) -> String) {
    let mut failures = Vec::new();
    for &(pattern, options, extra, want) in table {
        let mut opts = CompileOptions::with_options(options);
        opts.extra_options = extra;
        let shown = String::from_utf8_lossy(pattern);
        let got = match Regex::new(pattern, &opts) {
            Ok(re) => show(re.info()),
            Err(e) => panic!("{shown:?}: {e:?}"),
        };
        if got != want {
            failures.push(format!(
                "{shown:?} (options {options:#x}, extra {extra:#x}): got {got}, want {want}"
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// BACKREFMAX: a `(*scs:` list or a recursion return list counts its numbered
/// items, not its names (#228).
#[test]
fn backref_max_counts_numbered_list_items() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"(?:(?<MM>abc)|(?<MM>def)|(ghi)|(?'NN'jkl)|mno)(*scs:('MM',3,<NN>).(.))"#, DUPNAMES, 0, "all=00000040 br=3 crlf=0 first=0/0 last=0/0"),
        (br#"(?:(abc)|(?<PP>def)|ghi)(*scs:(1,'PP').(.))"#, 0, 0, "all=00000000 br=1 crlf=0 first=0/0 last=0/0"),
        (br#"(?<AA>[a-zA-Z]+)(*scs:('AA')(ab(*ACCEPT)cd|xy))"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"^(?>(?1(<n>)))!(?(DEFINE)((?<n>..)(?<n>..)))|abcde"#, DUPNAMES, 0, "all=00000040 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"^((.)(?<id>.))(?1('id'))(.)"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"^((.)(?<id>.))(?1(2))(.)"#, 0, 0, "all=80000000 br=2 crlf=0 first=0/0 last=0/0"),
        (br#"(a)(b)(*scs:(2,1)x)"#, 0, 0, "all=00000000 br=2 crlf=0 first=1/97 last=1/98"),
        (br#"(a)(b)(*scs:(1)x)\2"#, 0, 0, "all=00000000 br=2 crlf=0 first=1/97 last=1/98"),
        (br#"(a)(b)(*scs:(-1)x)"#, 0, 0, "all=00000000 br=2 crlf=0 first=1/97 last=1/98"),
        (br#"(a)(b)(?1(-1))"#, 0, 0, "all=00000000 br=2 crlf=0 first=1/97 last=1/98"),
    ];
    check(rows);
}

/// Auto-anchoring: a class that matches every character is `OP_ALLANY`, a
/// DOTALL `.` (#229).
#[test]
fn a_class_of_every_character_is_dotall_dot() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"[\S\s]*"#, UTF, 0, "all=80080000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[\S\s]*x"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\s\S]*x"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\d\D]*x"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\w\W]*x"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\x00-\xff]*x"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\x00-\x{10ffff}]*x"#, UTF, 0, "all=80080000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[^\x00]*x"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#".*x"#, DOTALL, 0, "all=80000020 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\S\s]*?x"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\S\s]*+x"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"(?>[\S\s]*)x"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"([\S\s]*)x\1"#, 0, 0, "all=00000000 br=1 crlf=0 first=0/0 last=1/120"),
        (br#"[\S\s]*x"#, NO_DOTSTAR_ANCHOR, 0, "all=00008000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\S\s]*x|y"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[\S\s]*x|^y"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[\S\s]*x"#, MULTILINE, 0, "all=80000400 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\S\s]{0,}x"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\S\s]{1,}x"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\p{Any}]*x"#, UTF, 0, "all=80080000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\S\s]*x"#, UTF, 0, "all=80080000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\S\s]*x"#, UCP, 0, "all=00020000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[[:^alpha:][:alpha:]]*x"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[^\D\d]*x"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=0/0"),
    ];
    check(rows);
}

/// The first code unit after a repeated class that matches nothing, in UTF
/// mode as without it (#230).
#[test]
fn a_class_of_no_character_is_seen_through() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"[^\p{Any}]*+x"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"[^\p{Any}\x34\p{Any}]*cat"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/99 last=1/116"),
        (br#"[^\p{Any}]*x"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"[^\d\D]*x"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"[^\d\D]*x"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"\P{Any}*x"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"[\P{Any}]*x"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"[^\p{Any}]?x"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"[^\p{Any}]{0,3}x"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"a[^\p{Any}]*x"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/97 last=1/120"),
        (br#"[^\p{Any}]+x"#, UTF, 0, "all=00080000 br=0 crlf=0 first=0/0 last=1/120"),
    ];
    check(rows);
}

/// First and last code units: under UCP without UTF a caseless character
/// with several other cases is a `PT_CLIST` test, though the other cases
/// above 255 cannot occur in the subject (#238).
#[test]
fn caseless_sets_without_utf() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"Kx"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"\xb5x"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"abk"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=1/97 last=1/98"),
        (br#"Kx"#, UTF | CASELESS, 0, "all=00080008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"Kx"#, CASELESS, 0, "all=00000008 br=0 crlf=0 first=1/75 last=1/120"),
        (br#"Sx"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"xK"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"abs"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=1/97 last=1/98"),
        (br#"ab\xb5"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=1/97 last=1/98"),
        (br#"Kx"#, UCP | CASELESS, EXTRA_CASELESS_RESTRICT, "all=00020008 br=0 crlf=0 first=1/75 last=1/120"),
        (br#"abk"#, UCP | CASELESS, EXTRA_CASELESS_RESTRICT, "all=00020008 br=0 crlf=0 first=1/97 last=1/107"),
        (br#"Ix"#, UTF | CASELESS, EXTRA_TURKISH_CASING, "all=00080008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"K+x"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"K*x"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"(?:K)x"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"\xc5x"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[kK]x"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"(?=K)x"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"(?=Kx)"#, UCP | CASELESS, 0, "all=00020008 br=0 crlf=0 first=0/0 last=0/0"),
    ];
    check(rows);
}

/// The start bitmap after a positive lookahead skips an item repeated
/// `{0}`, which upstream leaves out of the code (#245).
#[test]
fn omitted_zero_repeat_after_a_lookahead() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"^(?=abc)\w{0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc)a{0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc):"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"(?=abc)\w{0}:"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/58"),
        (br#"^(?=abc)(?=x){0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc)(a){0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"^(?=abc)\1{0}:(a)"#, 0, 0, "all=80000000 br=1 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc)(?1){0}:(a)"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"^(?=abc)\p{L}{0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc)[a-c]{0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc)\R{0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc)\X{0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc).{0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc)\b\w{0}:"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/58 last=0/0"),
        (br#"^(?=abc)\w{0}\w{0}x+"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/120 last=0/0"),
    ];
    check(rows);
}

/// HASCRORLF: a negated one-character class is `OP_NOT`, which does not set
/// it (#254).
#[test]
fn hascrorlf_negated_one_character_class() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"[^\r]"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[^\n]"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[^\x0a]"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[^\x0d]"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"x[^\r]"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"(?![^\n])a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"[\r]"#, 0, 0, "all=00000000 br=0 crlf=1 first=1/13 last=0/0"),
        (br#"[a\r]"#, 0, 0, "all=00000000 br=0 crlf=1 first=0/0 last=0/0"),
        (br#"[^\ra]"#, 0, 0, "all=00000000 br=0 crlf=1 first=0/0 last=0/0"),
        (br#"[^\r\n]"#, 0, 0, "all=00000000 br=0 crlf=1 first=0/0 last=0/0"),
        (br#"\r"#, 0, 0, "all=00000000 br=0 crlf=1 first=1/13 last=0/0"),
        (br#"\N"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[^\r]"#, CASELESS, 0, "all=00000008 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[^\r]"#, UTF | CASELESS, 0, "all=00080008 br=0 crlf=0 first=0/0 last=0/0"),
    ];
    check(rows);
}

/// An extended class with properties that upstream folds to a plain bitmap
/// class gives start bits, hence a first code unit (#256).
#[test]
fn extended_class_folded_with_properties() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"[^\p{Nd}[^b]]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"[^\p{Nd}[^a5]]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"[^\p{Nd}[^\xa05]]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/160 last=0/0"),
        (br#"(?xx:[  ^  \p{Nd}[  ^\xa0 5]  ])"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/160 last=0/0"),
        (br#"[^\d[^a5]]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"[^[^a]]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"[a&&a]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"[ab&&b]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"[\p{L}&&a]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"[^\p{Nd}[^b]]"#, ALT_EXTENDED_CLASS | UCP, 0, "all=08020000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"[^\p{Nd}[^b]]"#, ALT_EXTENDED_CLASS | UTF, 0, "all=08080000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"[^\p{Nd}[^\xa05]]"#, ALT_EXTENDED_CLASS | UTF, 0, "all=08080000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[\p{Nd}[^b]]x"#, ALT_EXTENDED_CLASS | UTF, 0, "all=08080000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[\p{Nd}[^b]]x"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[^\p{Nd}[^bc]]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[^\p{Nd}[^5]]x"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[^\p{Nd}[^5]]x"#, ALT_EXTENDED_CLASS | UTF, 0, "all=08080000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[^\p{L}[^5b]]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/53 last=0/0"),
        (br#"[[^b]&&\p{L}]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[^\p{Nd}[^\x{100}]]"#, ALT_EXTENDED_CLASS | UTF, 0, "all=08080000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[^\p{Nd}\p{L}[^b]]x"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"[^\p{Nd}[\x00-ac-\xff]]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[^\p{Nd}[\x00-ac-\x{10ffff}]]"#, ALT_EXTENDED_CLASS | UTF, 0, "all=08080000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"[^\p{Nd}[^\x{e9}]]"#, ALT_EXTENDED_CLASS | UTF, 0, "all=08080000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[\p{Nd}[^\x{e9}]]x"#, ALT_EXTENDED_CLASS | UTF, 0, "all=08080000 br=0 crlf=0 first=0/0 last=1/120"),
    ];
    check(rows);
}

/// `[]` and `[^]` as written do not save the required code unit to
/// restore after a zero repeat (#260).
#[test]
fn empty_class_keeps_the_required_unit_to_restore() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"bA[]*"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"bA[]?"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"bA[]{0,3}"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"bA[]*c"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=1/99"),
        (br#"bA[]+"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=1/65"),
        (br#"A[]*"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/65 last=0/0"),
        (br#"bA(?:[])*"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=1/65"),
        (br#"bA[^\x00-\xff]*"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=1/65"),
        (br#"bA[^\p{Any}]*"#, UTF | ALLOW_EMPTY_CLASS, 0, "all=00080001 br=0 crlf=0 first=1/98 last=1/65"),
        (br#"bA[^]*"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"bA[^]?"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"bA[^]+"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=1/65"),
        (br#"b[]*A"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=1/65"),
        (br#"[^]*A"#, ALLOW_EMPTY_CLASS, 0, "all=80000001 br=0 crlf=0 first=0/0 last=1/65"),
        (br#"[]*A"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/65 last=0/0"),
        (br#"b A [ ] *"#, EXTENDED | ALLOW_EMPTY_CLASS, 0, "all=00000081 br=0 crlf=0 first=1/98 last=1/65"),
        (br#"bA[[]]*"#, ALT_EXTENDED_CLASS | ALLOW_EMPTY_CLASS, 0, "all=08000001 br=0 crlf=0 first=1/98 last=1/65"),
        (br#"bA[a&&b]*"#, ALT_EXTENDED_CLASS | ALLOW_EMPTY_CLASS, 0, "all=08000001 br=0 crlf=0 first=1/98 last=1/65"),
    ];
    check(rows);
}

/// Anchoring and the asserted first code unit: upstream steps over a
/// `{0}` group by its first branch only, landing on the second branch's
/// items (#272).
#[test]
fn zero_repeat_group_lands_on_its_second_branch() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"(?:^a|^b){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:a|^b){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:x|^i|^j){0}k"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/107 last=0/0"),
        (br#"(a|^b){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?>a|^b){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?=a|^b){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?!a|^b){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?(1)a|^b){0}c(x)"#, 0, 0, "all=80000000 br=1 crlf=0 first=1/99 last=0/0"),
        (br#"(?(?=a)a|^b){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:a|(*MARK:x)^b){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:a|(?:x|^y){0}){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:a|^b|c){0}^c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:a|\Gb){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?<=a|^){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"^x|(?:a|^b){0}c"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(?:a|^b){0}c"#, MULTILINE, 0, "all=00000400 br=0 crlf=0 first=2/0 last=1/99"),
        (br#"(?:a|.*b){0}c"#, MULTILINE, 0, "all=00000400 br=0 crlf=0 first=2/0 last=1/99"),
        (br#"(?:a|.*b){0}c"#, DOTALL, 0, "all=80000020 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?=(?:x|i){0}k)"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/105 last=0/0"),
        (br#"(?=(?:x|i|j){0}k)"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/105 last=0/0"),
        (br#"(?=(?:x|\bi){0}k)"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/105 last=0/0"),
        (br#"(?=(?:x|(?<=x)i){0}k)"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/105 last=0/0"),
        (br#"(?:^a|b){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:^a){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:(?:a|^b)){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:a|){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:a|b(?:x|^y){0}){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?<=a|^b){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?<!a|^b){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?(DEFINE)^a){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:a|(?<=x)^b){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"(?:a|\bb){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"x|(?:a|^b){0}c"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(?=(?:x|){0}k)"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/107 last=0/0"),
        (br#"(?:a|^b)*c"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/99"),
    ];
    check(rows);
}

/// An atomic script run repeated `{0}` is an `OP_SCRIPT_RUN` bracket
/// around one `OP_ONCE`, a single branch, which first_significant_code()
/// skips whole, so its branches
/// do not anchor the pattern; the non-atomic form's second branch still
/// does (#272). Expectations from libpcre2 10.49 (#1993).
#[test]
fn zero_repeat_atomic_script_run_is_skipped_whole() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"(*asr:b|^c){0}b"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"(*atomic_script_run:b|^c){0}b"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"(*asr:b|\Ac){0}b"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"(*asr:^c){0}b"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"(*sr:b|^c){0}b"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"(?>(*sr:b|^c)){0}b"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"(*asr:b|c){0}b"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
    ];
    check(rows);
}

/// MINLENGTH: the asserted first code unit is never a caseless unit of
/// 0x80 or more, with or without UTF (#273).
#[test]
fn asserted_caseless_high_unit_is_not_a_first_unit() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"(?=\xc5)\S{0,3}"#, CASELESS, 0, "min=0"),
        (br#"(?=\xb5{1,}[\s\S]{0}([^\n]{2}\w){2}[^]*?)"#, ALLOW_EMPTY_CLASS | CASELESS | DOTALL, 0, "min=0"),
        (br#"(?=\xc5)"#, CASELESS, 0, "min=0"),
        (br#"(?=\xe9\xe9)\S?"#, CASELESS, 0, "min=1"),
        (br#"(?=\xc5)\S?"#, CASELESS | UCP, 0, "min=1"),
        (br#"(?=\xc5)x"#, CASELESS, 0, "min=1"),
        (br#"(?=\xc5)\S{0,3}"#, 0, 0, "min=1"),
        (br#"(?=a)\S{0,3}"#, CASELESS, 0, "min=1"),
        (br#"(?=\xc5)\S{0,3}"#, CASELESS | UTF, 0, "min=1"),
        (br#"(?=\x{e9})\S?"#, CASELESS | UTF, 0, "min=1"),
    ];
    check_with(rows, render_min);
}

/// FIRSTBITMAP: a UTF class that matches every character above 255 is
/// `OP_NCLASS`, which allows every lead byte from 0xc4 (#274).
#[test]
fn utf_class_of_every_high_character_allows_every_lead_byte() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"[\S]"#, UTF, 0, "bm=ffc1fffffeffffffffffffffffffffff0000000000000000fcffffffffffffff"),
        (br#"[a-\x{10ffff}]"#, UTF, 0, "bm=000000000000000000000000feffffff0000000000000000fcffffffffffffff"),
        (br#"[\W]"#, UTF, 0, "bm=ffffffffffff00fc01000078010000f80000000000000000fcffffffffffffff"),
        (br#"[\D]"#, UTF, 0, "bm=ffffffffffff00fcffffffffffffffff0000000000000000fcffffffffffffff"),
        (br#"[[:^alpha:]]"#, UTF, 0, "bm=ffffffffffffffff010000f8010000f80000000000000000fcffffffffffffff"),
        (br#"[\xff-\x{10ffff}]"#, UTF, 0, "bm=000000000000000000000000000000000000000000000000f8ffffffffffffff"),
        (br#"[^\xff-\x{10ffff}]"#, UTF, 0, "bm=ffffffffffffffffffffffffffffffff00000000000000000c00000000000000"),
        (br#"[^\S]"#, UTF, 0, "bm=003e000001000000000000000000000000000000000000000000000000000000"),
        (br#"[^\D]"#, UTF, 0, "bm=000000000000ff03000000000000000000000000000000000000000000000000"),
        (br#"[\S]x"#, UTF, 0, "bm=ffc1fffffeffffffffffffffffffffff0000000000000000fcffffffffffffff"),
        (br#"[\S]"#, CASELESS | UTF, 0, "bm=ffc1fffffeffffffffffffffffffffff0000000000000000fcffffffffffffff"),
        (br#"\S"#, UTF, 0, "bm=ffc1fffffeffffffffffffffffffffff0000000000000000ffffffffffffffff"),
        (br#"[^\x{100}]"#, UTF, 0, "bm=-"),
        (br#"[a\x{100}]"#, UTF, 0, "bm=0000000000000000000000000200000000000000000000001000000000000000"),
        (br#"[^a\x{100}]"#, UTF, 0, "bm=fffffffffffffffffffffffffdffffff0000000000000000fcffffffffffffff"),
        (br#"[\x{100}-\x{10fffe}]"#, UTF, 0, "bm=000000000000000000000000000000000000000000000000f0ffffffffff1f00"),
        (br#"[\S\x{100}]"#, UTF, 0, "bm=ffc1fffffeffffffffffffffffffffff0000000000000000fcffffffffffffff"),
        (br#"[\S]"#, 0, 0, "bm=ffc1fffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff"),
    ];
    check_with(rows, render_bitmap);
}

/// Start of line: a possessive repeat with a limited maximum is wrapped
/// in `OP_ONCE`, where a leading `.*` does not count (#284).
#[test]
fn possessive_limited_repeat_is_atomic_for_start_of_line() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"(.*){1}+"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(.*){1}+x"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"(?:.*){1}+"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(.*){1,3}+"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(.*){2}+"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(.*){2,}+"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(.*){1,}+"#, 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=0/0"),
        (br#"(.*)++"#, 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=0/0"),
        (br#"(?>.*)"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(?:.*)++"#, 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=0/0"),
        (br#"(.*){1}"#, 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=0/0"),
        (br#"(.*){1}+"#, DOTALL, 0, "all=00000020 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(?:.*){1,}+"#, DOTALL, 0, "all=80000020 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(^a){1}+"#, MULTILINE, 0, "all=00000400 br=0 crlf=0 first=2/0 last=1/97"),
        (br#"(^a){1}+"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"(^a){1,2}+"#, 0, 0, "all=80000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"(?:^a|^b){1}+"#, 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
    ];
    check(rows);
}

/// First and last code units: the two-character class optimization reads
/// `CASELESS_RESTRICT` where the class is written, as `(?r)` sets it
/// (#285).
#[test]
fn inline_caseless_restrict_case_pair() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"(?r)[sS]"#, CASELESS, 0, "all=00000008 br=0 crlf=0 first=1/115 last=0/0"),
        (br#"(?r)[Ss]"#, CASELESS, 0, "all=00000008 br=0 crlf=0 first=1/83 last=0/0"),
        (br#"(?r)[kK]"#, CASELESS, 0, "all=00000008 br=0 crlf=0 first=1/107 last=0/0"),
        (br#"[sS]"#, CASELESS, 0, "all=00000008 br=0 crlf=0 first=1/83 last=0/0"),
        (br#"[sS]"#, CASELESS, EXTRA_CASELESS_RESTRICT, "all=00000008 br=0 crlf=0 first=1/115 last=0/0"),
        (br#"(?-r)[sS]"#, CASELESS, EXTRA_CASELESS_RESTRICT, "all=00000008 br=0 crlf=0 first=1/83 last=0/0"),
        (br#"(?r:[sS])|x"#, CASELESS, 0, "all=00000008 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"[sk](?r:[sS])[sk]"#, CASELESS, 0, "all=00000008 br=0 crlf=0 first=0/0 last=1/115"),
        (br#"[sk](?r:[sS])[sk]"#, CASELESS | ALT_EXTENDED_CLASS, 0, "all=08000008 br=0 crlf=0 first=0/0 last=1/115"),
        (br#"(?r)[sS]"#, CASELESS | UTF, 0, "all=00080008 br=0 crlf=0 first=1/115 last=0/0"),
        (br#"(?r)[kK]"#, CASELESS | UTF, 0, "all=00080008 br=0 crlf=0 first=1/107 last=0/0"),
        (br#"(?r)[sS]"#, CASELESS | UCP, 0, "all=00020008 br=0 crlf=0 first=1/115 last=0/0"),
        (br#"(?r)[iI]"#, CASELESS | UTF, EXTRA_TURKISH_CASING, "all=00080008 br=0 crlf=0 first=1/105 last=0/0"),
        (br#"[iI]"#, CASELESS | UTF, EXTRA_TURKISH_CASING, "all=00080008 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(?r)[iI]x(?-r)[iI]"#, CASELESS | UTF, EXTRA_TURKISH_CASING, "all=00080008 br=0 crlf=0 first=1/105 last=1/120"),
    ];
    check(rows);
}

/// First and last code units around extended classes: an `OP_ECLASS` has
/// no start bits even when its set is empty, a folded class with nothing
/// above 255 is `OP_CLASS`, and a Perl `(...)` operand is a nested class,
/// not a character (#286).
#[test]
fn extended_class_code_units() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"[^[^A]]A"#, UNGREEDY | ALT_CIRCUMFLEX | ALT_VERBNAMES | EXTENDED_MORE | MATCH_INVALID_UTF | ALT_EXTENDED_CLASS, EXTRA_BAD_ESCAPE_IS_LITERAL | EXTRA_ESCAPED_CR_IS_LF | EXTRA_ALT_BSUX | EXTRA_ALLOW_LOOKAROUND_BSK | EXTRA_CASELESS_RESTRICT | EXTRA_ASCII_BSD | EXTRA_ASCII_BSS | EXTRA_ASCII_DIGIT | EXTRA_PYTHON_OCTAL, "all=0d6c0000 br=0 crlf=0 first=1/65 last=0/0"),
        (br#"]|[\H--\H]"#, CASELESS | NEVER_UCP | UTF | ALT_EXTENDED_CLASS, EXTRA_ALLOW_SURROGATE_ESCAPES | EXTRA_BAD_ESCAPE_IS_LITERAL | EXTRA_ALLOW_LOOKAROUND_BSK | EXTRA_ASCII_BSD | EXTRA_ASCII_BSW | EXTRA_ASCII_DIGIT | EXTRA_PYTHON_OCTAL | EXTRA_NO_BS0 | EXTRA_TURKISH_CASING, "all=08080808 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"(?[(\()])"#, DOTALL | FIRSTLINE | MULTILINE | NEVER_UCP | ALT_EXTENDED_CLASS, EXTRA_ALLOW_SURROGATE_ESCAPES | EXTRA_BAD_ESCAPE_IS_LITERAL | EXTRA_MATCH_WORD | EXTRA_MATCH_LINE | EXTRA_ESCAPED_CR_IS_LF | EXTRA_ALT_BSUX | EXTRA_ASCII_BSD | EXTRA_ASCII_BSS | EXTRA_ASCII_POSIX | EXTRA_ASCII_DIGIT | EXTRA_NO_BS0, "all=08000d20 br=0 crlf=0 first=2/0 last=0/0"),
        (br#"[^[^A]]A"#, UTF | ALT_EXTENDED_CLASS, 0, "all=08080000 br=0 crlf=0 first=1/65 last=0/0"),
        (br#"[^[^A]]"#, UTF | ALT_EXTENDED_CLASS, 0, "all=08080000 br=0 crlf=0 first=1/65 last=0/0"),
        (br#"x|[\H--\H]"#, UTF | ALT_EXTENDED_CLASS, 0, "all=08080000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"x|[\H--\H]"#, ALLOW_EMPTY_CLASS | UTF | ALT_EXTENDED_CLASS, 0, "all=08080001 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"b(?[(\x61)])"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"b(?[(\()])"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"b(?[((\x61))])"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"b(?[\x61])"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=1/97"),
        (br#"b(?[[a]])"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"b(?[(\x61)+(\x62)])"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"(?[ (\n) ])"#, 0, 0, "all=00000000 br=0 crlf=1 first=1/10 last=0/0"),
        (br#"(?[ (\d) ])x"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"(?[ ([:alpha:]) ])x"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br#"b(?[!\x61])"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"b[[a]]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"b[a&&a]"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/98 last=0/0"),
        (b"[\\pp&&\\pN]?\x00", ALLOW_EMPTY_CLASS | AUTO_CALLOUT | CASELESS | DOLLAR_ENDONLY | DOTALL | ALT_EXTENDED_CLASS, EXTRA_MATCH_LINE, "all=8800003d br=0 crlf=0 first=0/0 last=1/0"),
        (br#"[\H--\H]?x"#, ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/120 last=0/0"),
        (br#"[\H--\H]?x"#, UTF | ALT_EXTENDED_CLASS, 0, "all=08080000 br=0 crlf=0 first=0/0 last=1/120"),
    ];
    check(rows);
}

/// Start of line and auto-anchoring from a `{0}` group whose second
/// branch starts with `.*`: upstream steps over the group by its first
/// (empty) branch and lands on the `.*` (#301, as #272).
#[test]
fn zero_repeat_group_with_empty_branch_and_dotstar() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(|.*){0}x", 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=1/120"),
        (br"(|.*){0}x", DOTALL, 0, "all=80000020 br=0 crlf=0 first=1/120 last=0/0"),
        (br"(|.*){,0}x", 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=1/120"),
        (br"(|.*){,0}x", DOTALL, 0, "all=80000020 br=0 crlf=0 first=1/120 last=0/0"),
        (br"(|.*){ 0 }x", 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=1/120"),
        (br"(|(.*)){0 }o", 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=1/111"),
        (br"(|.*){0}", DOTALL, 0, "all=80000020 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(.*){0}x", 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=0/0"),
        (br"(?:a||.*){0}x", 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=0/0"),
    ];
    check(rows);
}

/// BACKREFMAX: a duplicated name in a `(*scs:` list counts its highest
/// group unless the items before it named all its groups; it also puts
/// its groups in the backreference map, so a leading `.*` in one of them
/// is not at a line start. A recursion return list counts no name (#319).
#[test]
fn backref_max_counts_duplicate_names_in_scan_lists() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?:(?'A'a)|(?<A>b))(*scs:('A')b)c", DUPNAMES, 0, "all=00000040 br=2 crlf=0 first=0/0 last=1/99"),
        (br"(*scs:(<GOOD_NAME>)a)(?<GOOD_NAME>a)(?<GOOD_NAME>b)(?<GOOD_NAME>c)(?<GOOD_NAME>d)|x", DUPNAMES, 0, "all=00000040 br=4 crlf=0 first=0/0 last=0/0"),
        (br"(?<n>a)(?<n>b)(?<n>c)(d)(*scs:(2,1,1,<n>,<n>)abc)", DUPNAMES, 0, "all=00000040 br=3 crlf=0 first=1/97 last=1/100"),
        (br"(?J)(?<n>a)(?<n>b)(*scs:(1,2,<n>)x)", 0, 0, "all=00000000 br=2 crlf=0 first=1/97 last=1/98"),
        (br"(?J)(?<n>a)(?<n>b)(?<m>c)(?<m>d)(*scs:(<m>,<n>)x)", 0, 0, "all=00000000 br=4 crlf=0 first=1/97 last=1/100"),
        (br"(?J)(?<n>a)(?<n>b)(?1(<n>))", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/98"),
        (br"(?J)(?<n>.*)(*scs:(<n>)y)(?<n>x)", 0, 0, "all=00000000 br=2 crlf=0 first=0/0 last=1/120"),
        (br"(?J)(?<n>.*)(?<n>b)(*scs:(1,2,<n>)x)", 0, 0, "all=00000000 br=2 crlf=0 first=2/0 last=1/98"),
        (br"(?J)(?<n>.*)(?<n>b)(*scs:(2,<n>)x)", 0, 0, "all=00000000 br=2 crlf=0 first=0/0 last=1/98"),
    ];
    check(rows);
}

/// FIRSTBITMAP: after a positive lookahead, a type, `\R` or `PT_CLIST`
/// character repeated `{1,n}+` (n > 1) is wrapped in `OP_ONCE`, which is
/// not a mandatory item, so the lookahead's bits count. Auto-possessified
/// repeats are not wrapped (#322).
#[test]
fn written_possessive_type_repeat_after_lookahead() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?=a)\s{1,2}+|x", 0, 0, "bm=0000000000000000000000000200000100000000000000000000000000000000"),
        (br"(?=a)\d{1,3}+|x", 0, 0, "bm=0000000000000000000000000200000100000000000000000000000000000000"),
        (br"(?=a)\R{1,2}+|x", 0, 0, "bm=0000000000000000000000000200000100000000000000000000000000000000"),
        (br"(?=a)\h{1,2}+|x", 0, 0, "bm=0000000000000000000000000200000100000000000000000000000000000000"),
        (br"(?=a)\S{1,2}+|x", 0, 0, "bm=0000000000000000000000000200000100000000000000000000000000000000"),
        (br"(?=a)\s{2,}+|x", 0, 0, "bm=0000000000000000000000000200000100000000000000000000000000000000"),
        (br"(?=a)k{1,2}+|x", UTF | UCP | CASELESS, 0, "bm=0000000000000000020000010200000100000000000000000000000000000000"),
        // Mandatory: not possessive (even when auto-possessified), {1}+,
        // or a character, which has possessive opcodes.
        (br"(?=a)\s{1,2}|x", 0, 0, "bm=003e000001000000000000000000000100000000000000000000000000000000"),
        (br"(?=a)\s{1}+|x", 0, 0, "bm=003e000001000000000000000000000100000000000000000000000000000000"),
        (br"(?=a)b{1,2}+|x", 0, 0, "bm=0000000000000000000000000400000100000000000000000000000000000000"),
        (br"(?=a)k{1,2}|x", UTF | UCP | CASELESS, 0, "bm=0000000000000000000800010008000100000000000000000000000004000000"),
    ];
    check_with(rows, render_bitmap);
}

/// FIRSTBITMAP of an extended class that folds to one `OP_XCLASS`: its
/// polarity (`XCL_NOT`) comes from the negations pushed down to its leaf,
/// and a negative one without a bitmap has no start bits (#323).
#[test]
fn folded_xclass_polarity() {
    let ext = ALT_EXTENDED_CLASS | UTF;
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"[^[^A\x{100}]]", ext, 0, "bm=0000000000000000020000000000000000000000000000001000000000000000"),
        (br"[^[^A\x{100}]]x", ext, 0, "bm=0000000000000000020000000000000000000000000000001000000000000000"),
        (br"[^[^A\x{100}]]", ext | CASELESS, 0, "bm=0000000000000000020000000200000000000000000000001000000000000000"),
        (br"[^[^A\x{100}\x{2000}-\x{2fff}]]", ext, 0, "bm=0000000000000000020000000000000000000000000000001000000004000000"),
        (br"[^[^A\x{100}]&&[^B]]", ext, 0, "bm=0000000000000000060000000000000000000000000000001000000000000000"),
        (br"[^[A\x{100}]~~[\x00-\x{10ffff}]]", ext, 0, "bm=0000000000000000020000000000000000000000000000001000000000000000"),
        (br"[^[^\x{100}]]", ext, 0, "bm=0000000000000000000000000000000000000000000000001000000000000000"),
        (br"(?[ ![^A\x{100}] ])", UTF, 0, "bm=0000000000000000020000000000000000000000000000001000000000000000"),
        (br"[[A\x{100}]]", ext, 0, "bm=0000000000000000020000000000000000000000000000001000000000000000"),
        // Negative: every lead byte from 0xc4 with a bitmap, nothing
        // without one.
        (br"[^[A\x{100}]]", ext, 0, "bm=fffffffffffffffffdffffffffffffff0000000000000000fcffffffffffffff"),
        (br"[^[\x{100}]--[^\x{80}-\x{10ffff}]]", ext, 0, "bm=ffffffffffffffffffffffffffffffff0000000000000000fcffffffffffffff"),
        (br"[[^\x{100}]]", ext, 0, "bm=-"),
        (br"[[\x{100}]~~[\x00-\x{10ffff}]]", ext, 0, "bm=-"),
    ];
    check_with(rows, render_bitmap);
}

/// An assertion repeated with no maximum is repeated `min + 1` times
/// upstream, so its `OP_BRAZERO` copy follows: after a positive lookahead
/// it is not a mandatory item, and the copy of a lookbehind has no start
/// bits. A written possessive repeat is `OP_ONCE` (#327).
#[test]
fn repeated_assertion_start_facts() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?<=\w)+y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?=\w)+y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?<!b)+y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?<=a)+y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?<=\w){6,}y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"[[:>:]]{6,}y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"[[:>:]]+y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?<=\w)+yb|Yc", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?=a)+\x06|a", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br"(?=a){1,2}\x06|a", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br"(?<=\w)+y", 0, 0, "all=00000000 br=0 crlf=0 first=1/121 last=0/0"),
        (br"(?<=\w)*y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?<=\w){1}y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=1/89 last=0/0"),
        (br"[[:>:]]{2}y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=1/89 last=0/0"),
        (br"[[:>:]]y|Y", 0, 0, "all=00000000 br=0 crlf=0 first=1/89 last=0/0"),
    ];
    check(rows);
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?=\w)+y|Y", 0, 0, "bm=000000000000ff03feffff87feffff0700000000000000000000000000000000"),
        (br"(?=\w){1,2}y|Y", 0, 0, "bm=000000000000ff03feffff87feffff0700000000000000000000000000000000"),
        (br"(?=\w)++y|Y", 0, 0, "bm=000000000000ff03feffff87feffff0700000000000000000000000000000000"),
        (br"(?!b)+y|Y", 0, 0, "bm=0000000000000000000000020400000200000000000000000000000000000000"),
        (br"(?=a)(?=b){2}c|x", 0, 0, "bm=0000000000000000000000000800000100000000000000000000000000000000"),
        (br"(?=a)(?=b)+c|x", 0, 0, "bm=0000000000000000000000000200000100000000000000000000000000000000"),
        (br"(?=a){1}+y|Y", 0, 0, "bm=0000000000000000000000020200000000000000000000000000000000000000"),
        (br"(?=a)(?=b){1}+y|Y", 0, 0, "bm=0000000000000000000000020200000000000000000000000000000000000000"),
        // A scan-substring bracket entered through OP_BRAZERO starts with
        // its OP_CREF items: no start bits.
        (br"(*scs:(1)a)+(b)|c", 0, 0, "bm=-"),
        (br"(*scs:(1)a)*(b)|c", 0, 0, "bm=-"),
    ];
    check_with(rows, render_bitmap);
}

/// Start of line: upstream turns the `OP_ONCE` of an atomic group repeated
/// `++` into a plain bracket (`OP_BRAPOS`, or `OP_SBRAPOS` when it can
/// match empty), where a leading `.*` counts; the asserted first code unit
/// does not enter an `OP_SBRAPOS`. `{1}+` still wraps the group in
/// `OP_ONCE` (#333, #284).
#[test]
fn atomic_group_repeated_plus_plus_is_a_bracket() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?>.*)++x", 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=1/120"),
        (br"(?>.*/)++x", 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=1/120"),
        (br"(?>.*/)++", 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=1/47"),
        (br"(*atomic:.*)++x", 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=1/120"),
        (br"(?>.*)+x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?>.*/)*+x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?>.*/)?+x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?>.*/){1}+x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?>.*/){2,}+x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?:(?>.*))++x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?>.*|b)++x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?>(?=a)|(?=a)b)++\w", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?>(?=a)|(?=a)b)+\w", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br"(?>(?=ab))++\w", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/98"),
        (br"(.*){1}+x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?>.*)++x", DOTALL, 0, "all=80000020 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?>.*)++x", MULTILINE, 0, "all=00000400 br=0 crlf=0 first=2/0 last=1/120"),
    ];
    check(rows);
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?>(?=ab))++\w", 0, 0, "min=1"),
        (br"(?>(?=ab))+\w", 0, 0, "min=2"),
    ];
    check_with(rows, render_min);
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?>(?=a)|(?=a)b)++\w", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
    ];
    check_with(rows, render_bitmap);
}

/// Auto-anchoring and start of line: upstream ignores a repeat of a
/// `(?(DEFINE)...)` group (or of a false version test with one branch), so
/// the group is skipped as if it were not repeated (#340).
#[test]
fn repeated_define_group_is_skipped() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?(DEFINE)(a))*^", 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(DEFINE)(a))?^", 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?)(?(DEFINE)((())))*^", 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(DEFINE)(a))+^", 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(DEFINE)(a)){2,5}^", 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(DEFINE)(a))*+^", 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(VERSION>=99)(a))*^", 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(DEFINE)(a))*\Ax", 0, 0, "all=80000000 br=0 crlf=0 first=1/120 last=0/0"),
        (br"(?(DEFINE)(ab))*(?=c)", 0, 0, "all=00000000 br=0 crlf=0 first=1/99 last=0/0"),
        (br"(?(DEFINE)(a))^", 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(DEFINE)(a)){0}^", 0, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(VERSION>=10)(a))*^", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(DEFINE)(a))*a", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br"(?:a)*^", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(DEFINE)(a))*.*", DOTALL, 0, "all=80000020 br=0 crlf=0 first=0/0 last=0/0"),
        (br"(?(DEFINE)(a))*^", MULTILINE, 0, "all=00000400 br=0 crlf=0 first=2/0 last=0/0"),
        (br"(?(DEFINE)(a))*.*", 0, 0, "all=00000000 br=0 crlf=0 first=2/0 last=0/0"),
    ];
    check(rows);
}

/// Upstream ignores any repeat of a conditional group whose condition is
/// always false and that has one branch, `{0}` included: the group stays
/// in place and set_start_bits() stops at its `OP_COND`, so no start
/// bitmap gives a first code unit. A conditional group repeated `*+` is
/// wrapped in an `OP_BRAPOS` or `OP_SBRAPOS`, whose first item is the
/// `OP_COND` or `OP_SCOND`, so it has no start bits either; so has one
/// repeated `{0,n}` with n > 1, whose copies sit in an `OP_BRA` (#379).
#[test]
fn repeated_false_and_possessive_conditions() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?(VERSION>=99)a){0}x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?(VERSION>=99).*){0}x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?(VERSION>=99)a)*x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?(VERSION>=99)a){2}x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"(?(VERSION>=99)a)?x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
        (br"y(?(VERSION>=99)a){0}x", 0, 0, "all=00000000 br=0 crlf=0 first=1/121 last=1/120"),
        (br"(?(VERSION>=99)a|b){0}x", 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=0/0"),
        (br"(?(DEFINE)a){0}x", 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=0/0"),
        (br"(?(DEFINE)a)*x", 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=0/0"),
        // The repeat's zero-minimum reset of the first and required code
        // units runs before upstream skips the repeat.
        (br"ab(?(DEFINE)c)*", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br"a(?(DEFINE)b)*a", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br"ab(?(DEFINE)c){0}", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br"ab(?(VERSION>=99)c)*", 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/98"),
        (br"(?(?=a)b)*+x", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/120"),
    ];
    check(rows);
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?(VERSION>=99)a){0}x", 0, 0, "bm=-"),
        (br"(?(VERSION>=99).*){0}x", 0, 0, "bm=-"),
        (br"(?(VERSION>=99)a)*x", 0, 0, "bm=-"),
        (br"(?(?=a)b)*+x", 0, 0, "bm=-"),
        (br"(?(?=a)(?=a))*+x", CASELESS, 0, "bm=-"),
        (br"(?(?=a)b|c)*+x", 0, 0, "bm=-"),
        (br"(?(?=a)b){0,3}+x", 0, 0, "bm=-"),
        (br"(?(?=a)b){0,3}x", 0, 0, "bm=-"),
        (br"(?(?=a)b){0,3}?x", 0, 0, "bm=-"),
        (br"(?(?=a)b){0,}x", 0, 0, "bm=0000000000000000000000000400000100000000000000000000000000000000"),
        (br"(?(?=a)b)*?x", 0, 0, "bm=0000000000000000000000000400000100000000000000000000000000000000"),
        (br"(?(?=a)b)*x", 0, 0, "bm=0000000000000000000000000400000100000000000000000000000000000000"),
        (br"(?(?=a)b)?+x", 0, 0, "bm=0000000000000000000000000400000100000000000000000000000000000000"),
    ];
    check_with(rows, render_bitmap);
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?(VERSION>=99)a){0}x", 0, 0, "min=1"),
        (br"(?(VERSION>=99)a){2}x", 0, 0, "min=1"),
        (br"y(?(VERSION>=99)a){0}x", 0, 0, "min=2"),
        (br"(?(?=a)b)*+x", 0, 0, "min=1"),
    ];
    check_with(rows, render_min);
}

/// Start of line: a backreference to a duplicated name, or a condition on
/// one, puts every group of the name in the backreference map, where a
/// leading `.*` does not count. A condition on one group puts none (#355).
#[test]
fn duplicated_name_references_mark_every_group() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?J)(?m)^(?<n>x)|(?<n>.*)\k<n>", 0, 0, "all=00000000 br=2 crlf=0 first=0/0 last=0/0"),
        (br"(?J)(?m)^(?<n>x)|(?<n>.*)(?(<n>)a)", 0, 0, "all=00000000 br=2 crlf=0 first=0/0 last=0/0"),
        (br"(?J)(?<n>.*)(?(<n>)y)(?<n>x)", 0, 0, "all=00000000 br=2 crlf=0 first=0/0 last=1/120"),
        (br"(?J)(?<n>.*)(?(R&n)y)(?<n>x)", 0, 0, "all=00000000 br=2 crlf=0 first=0/0 last=1/120"),
        (br"(?<n>.*)(?(<n>)y)", 0, 0, "all=00000000 br=1 crlf=0 first=2/0 last=0/0"),
        (br"(.*)(?(1)y)", 0, 0, "all=00000000 br=1 crlf=0 first=2/0 last=0/0"),
        (br"(?|(?<n>.*)|(?<n>.*x))(?(<n>)a)", 0, 0, "all=00000000 br=1 crlf=0 first=2/0 last=0/0"),
        (br"(?|(?<n>.*)|(?<n>.*x))\k<n>", 0, 0, "all=00000000 br=1 crlf=0 first=0/0 last=0/0"),
        (br"(?J)(?<n>.*)(?(<n>)y)(?<n>x)", DOTALL, 0, "all=00000020 br=2 crlf=0 first=0/0 last=1/120"),
        (br"(?m)^(?<n>x)|(?<n>.*)\k<n>", DUPNAMES, 0, "all=00000040 br=2 crlf=0 first=0/0 last=0/0"),
    ];
    check(rows);
}

/// FIRSTBITMAP: the `OP_BRAZERO` copy of a lookbehind repeated with no
/// maximum has no start bits, so a branch that starts with one has none.
/// Upstream's DFA then reaches the variable-length lookbehind and refuses
/// it, and so does cg-pcre2's (#342).
#[test]
fn repeated_variable_lookbehind_has_no_start_bits() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(?<!(|C))+a|n", 0, 0, "bm=-"),
        (br"(?<=(|C))+a|n", 0, 0, "bm=-"),
        (br"(?<!(?:|C))+a|n", 0, 0, "bm=-"),
        (br"(?<!(|C)){2,}a|n", 0, 0, "bm=-"),
        (br"(?<!(|C))a|n", 0, 0, "bm=0000000000000000000000000240000000000000000000000000000000000000"),
        (br"(?<!(|C)){2}a|n", 0, 0, "bm=0000000000000000000000000240000000000000000000000000000000000000"),
    ];
    check_with(rows, render_bitmap);
    let p = match DfaPattern::new(br"(?<!(|C))+a|n", &CompileOptions::default()) {
        Ok(p) => p,
        Err(e) => panic!("{e:?}"),
    };
    let mut ws = vec![0i32; 1000];
    let mut ov = [UNSET; 2];
    let got = p
        .dfa_match(b"\x7f", 0, &MatchOptions::default(), &mut ws, &mut ov, None)
        .map(|o| o.status)
        .map_err(|e| e.code);
    assert_eq!(got, Err(codes::ERROR_DFA_UITEM));
}

/// FIRSTBITMAP: in UTF mode (and in the 16- and 32-bit libraries) a class
/// whose items other than property tests hold every character from 256 up
/// (`XCLASS_HIGH_ANY`) leaves its property tests out above 255 and is an
/// `OP_CLASS` or `OP_NCLASS` with start bits, or `OP_ALLANY` when it
/// matches everything. Without UTF in the 8-bit library, or when the
/// ranges stop short, it stays an `OP_XCLASS` with property tests (#357).
#[test]
fn utf_class_with_redundant_properties_has_start_bits() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"[^\p{Lu}\x{101}\W]", UTF, 0, "bm=000000000000ff0300000080feffff0700000000000000000000000000000000"),
        (br"[\x{80}-\x{10ffff}\w]", UTF | UCP, 0, "bm=000000000000ff03feffff87feffff070000000000000000fcffffffffffffff"),
        (br"[^\w\x{80}-\x{10ffff}]", UTF | UCP, 0, "bm=ffffffffffff00fc01000078010000f800000000000000000000000000000000"),
        (br"[^[B\P{Nd}\x{80}-\x{10ffff}]]", UTF | ALT_EXTENDED_CLASS, 0, "bm=000000000000ff03000000000000000000000000000000000000000000000000"),
        (br"[^\P{Nd}\S]", UTF | CASELESS, 0, "bm=0000000000000000000000000000000000000000000000000000000000000000"),
        (br"[^\p{Lu}\x{101}\W]", UTF | CASELESS, 0, "bm=000000000000ff03000000800000000000000000000000000000000000000000"),
        (br"[\P{Nd}\x{100}-\x{10ffff}]", UTF, 0, "bm=ffffffffffff00fcffffffffffffffff0000000000000000fcffffffffffffff"),
        (br"[[\p{Nd}\W]--[a]]", UTF | ALT_EXTENDED_CLASS, 0, "bm=ffffffffffffffff01000078010000f80000000000000000fcffffffffffffff"),
        (br"[\p{Nd}\x00-\x{10ffff}]x", UTF, 0, "bm=-"),
        (br"[\p{Any}\p{Lu}]x", UTF, 0, "bm=-"),
        (br"[\S\x{e0}\W\P{Nd}]x", UTF | ALT_EXTENDED_CLASS, 0, "bm=-"),
        (br"[\p{Nd}\x{100}-\x{10fffe}]", UTF, 0, "bm=-"),
        (br"[\p{Nd}\x{101}-\x{10ffff}]", UTF, 0, "bm=-"),
        (br"[^\p{Lu}\W]", 0, 0, "bm=-"),
        (br"[\p{Nd}\W]", 0, 0, "bm=-"),
        (br"[\w\p{Nd}]", UTF | UCP, 0, "bm=-"),
        // Without UTF in the 8-bit library an extended class that folds
        // to a full bitmap is OP_ALLANY too.
        (br"[\p{Nd}[\x00-\xff]]x", ALT_EXTENDED_CLASS, 0, "bm=-"),
    ];
    check_with(rows, render_bitmap);
    // OP_ALLANY anchors a leading repeat, as a DOTALL `.*` does.
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"[\p{Nd}[\x00-\xff]]*", ALT_EXTENDED_CLASS, 0, "all=88000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"[\p{Nd}\x00-\x{10ffff}]*", UTF, 0, "all=80080000 br=0 crlf=0 first=0/0 last=0/0"),
    ];
    check(rows);
}

/// Start facts of classes whose property tests upstream folds away or
/// keeps where cg-pcre2's set does not show it (#378):
/// - without UTF in the 8-bit library, a negated leaf of an extended class
///   is `OP_ALLANY` only when it matches no character; `[^\D]` is an
///   `OP_CLASS` of the digits, so its intersection with a property leaf
///   folds to a plain class, whose one character is the first code unit;
/// - a fold to a negative `OP_XCLASS` without property tests whose set
///   still holds property items gives the lead bytes of the characters
///   above 255 its ranges leave out;
/// - under UCP, `[:graph:]`, `[:print:]`, `[:punct:]` and `[:xdigit:]` are
///   property tests, which upstream keeps (no start bits, and an
///   `OP_XCLASS` that is never `OP_ALLANY`) unless the class's other items
///   hold every character from 256 up, with or without UTF.
#[test]
fn class_property_tests_folded_or_kept() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"[^\P{Nd}[\D]]", ALT_EXTENDED_CLASS, 0, "bm=000000000000ff03000000000000000000000000000000000000000000000000"),
        (br"[^\P{Nd}[\D]]", UTF | ALT_EXTENDED_CLASS, 0, "bm=000000000000ff03000000000000000000000000000000000000000000000000"),
        (br"[\pN[\D]]x", ALT_EXTENDED_CLASS, 0, "bm=-"),
        (br"[\pN[\d]]", ALT_EXTENDED_CLASS, 0, "bm=-"),
        (br"[[^0\H[\x00-\x{10ffff}\x{e0}[:^blank:]\P{L&}] a]\x{df}]", UTF | CASELESS | ALT_EXTENDED_CLASS, 0, "bm=0000000000000000000000000000000000000000000000000800000002000000"),
        (br"[[^0\H[\x00-\x{10ffff}\x{e0}[:^blank:]\P{L&}] a]\x{df}]", UTF | ALT_EXTENDED_CLASS, 0, "bm=0000000000000000000000000000000000000000000000000800000000000000"),
        (br"[^[\x00-\x{1e9d}\x{1e9f}-\x{10ffff}\P{L&}]]", UTF | ALT_EXTENDED_CLASS, 0, "bm=-"),
        (br"[^[:graph:]\x{200}-\x{10ffff}]", UTF | UCP, 0, "bm=-"),
        (br"[^[:punct:]\x{200}-\x{10ffff}]", UTF | UCP, 0, "bm=-"),
        (br"[^[:graph:]\x{100}-\x{10ffff}]", UTF | UCP, 0, "bm=ffffffff01000000000000000000008000000000000000000400000000000000"),
        (br"[[:graph:]\x{100}-\x{10ffff}]", UTF | UCP, 0, "bm=00000000feffffffffffffffffffff7f0000000000000000fcffffffffffffff"),
        (br"[^[:graph:]\x{200}-\x{10ffff}]", UTF, 0, "bm=ffffffff0100000000000000000000800000000000000000fcffffffffffffff"),
        (br"[[:xdigit:]]", UCP, 0, "bm=-"),
        (br"[[:xdigit:]\x{400}-\x{600}]+", UTF | UCP, 0, "bm=-"),
    ];
    check_with(rows, render_bitmap);
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"[^\S[^ \pN]]", ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/32 last=0/0"),
        (br"[^\S[^ \pN]] ", ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/32 last=0/0"),
        (br"[^\pL[\d\W]]", ALT_EXTENDED_CLASS | CASELESS, 0, "all=08000008 br=0 crlf=0 first=1/95 last=0/0"),
        (br"[^*~~[\pN][^\W]\W]", ALT_EXTENDED_CLASS | CASELESS, 0, "all=08000008 br=0 crlf=0 first=1/42 last=0/0"),
        (br"(?[ [^\S] & [ \pN] ])", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"[^\S[^ ]]", ALT_EXTENDED_CLASS, 0, "all=08000000 br=0 crlf=0 first=1/32 last=0/0"),
        (br"[^\S[^ \pN]]", UTF | ALT_EXTENDED_CLASS, 0, "all=08080000 br=0 crlf=0 first=1/32 last=0/0"),
        (br"[\pL[:]\p{Any}]*", ALT_EXTENDED_CLASS, 0, "all=88000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"[[:graph:]\x00-\xff]*", UCP, 0, "all=00020000 br=0 crlf=0 first=0/0 last=0/0"),
        (br"[\pL\x00-\xff]*", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
    ];
    check(rows);
}

/// A class that holds `\p{Any}` (or `\P{Any}` negated) matches nothing,
/// whatever other items it holds: upstream compiles it to an empty
/// `OP_CLASS`, which adds no start bits, and as any class it keeps the
/// required code unit before it for a zero repeat to restore (#329).
#[test]
fn class_of_no_character_with_properties() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"[^\pN\p{Any}]*c"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"[^\pn\p{Any}]*c"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"[^\pnA{y}\x3\s6\p{Any}]*c"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/99 last=0/0"),
        (br#"[^\s\ps\S]*<"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/60 last=0/0"),
        (br#"<|[^\s\ps\S]"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/60 last=0/0"),
        (br#"<|[^\d\D\pL]"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/60 last=0/0"),
        (br#"<|[^\ps\p{Any}]"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/60 last=0/0"),
        (br#"[^\pN\p{Any}]+c"#, UTF, 0, "all=00080000 br=0 crlf=0 first=0/0 last=1/99"),
        (br#"a[^\pN\p{Any}]*c"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/97 last=1/99"),
        (br#"Xab[\P{Any}]?"#, UTF, 0, "all=00080000 br=0 crlf=0 first=1/88 last=1/98"),
        (br#"[^\pN\p{Any}]*c"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/99"),
        (br#"\xfa\x00[\P{Any}]*"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/250 last=1/0"),
        (b"X\0[\\P{Any}]?", 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/0"),
        (br#"X\0[\P{Any}]?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/0"),
        (br#"Xab[\P{Any}]?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/98"),
        (br#"Xa[\P{Any}]?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/97"),
        (br#"]?X\0[\P{Any}]?"#, ANCHORED, 0, "all=80000000 br=0 crlf=0 first=0/0 last=1/0"),
        (br#"XV[\P{AnY}]?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/86"),
        (br#"XV[\P{A_ny}]?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/86"),
        (br#"X|]?X\0[\P{Any}]?"#, ANCHORED, 0, "all=80000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"Xab[^\pN\p{Any}]?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/98"),
        (br#"Xab[\P{Any}]*c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/99"),
        (br#"X\0[\P{L}]?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/0"),
        (br#"X\0[\P{Any}]"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/88 last=1/0"),
        (br#"bA[\P{Any}]*"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/98 last=1/65"),
        // Still `[]` and `[^]` as written.
        (br#"bA[\Q\E]*"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"bA[^\Q\E]*"#, ALLOW_EMPTY_CLASS, 0, "all=00000001 br=0 crlf=0 first=1/98 last=0/0"),
        (br#"bA[ ]*"#, ALLOW_EMPTY_CLASS | EXTENDED_MORE, 0, "all=01000001 br=0 crlf=0 first=1/98 last=0/0"),
    ];
    check(rows);
}

/// The start bitmap's call limit counts every copy upstream compiles of a
/// bounded group repeat: `{m,M}` is `m` copies and `M - m` nested
/// `OP_BRAZERO` copies (each but the last in an `OP_BRA`), `{0,M}` an
/// `OP_BRA` around the first copy and the nested rest, and a bounded
/// possessive repeat is wrapped in `OP_ONCE`. Past a group that can match
/// empty the scan enters every copy, and past 1000 calls it gives up, so
/// no first code unit comes from the bitmap and the last one stays
/// (#1976). Each pair of counted rows is the last count with a bitmap and
/// the first without, as libpcre2 10.49 reports them.
#[test]
fn bounded_group_repeat_copies_count_against_the_call_limit() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(|]+){2,2452}(|)+]{2,2452}", ALT_CIRCUMFLEX, 0, "all=00200000 br=0 crlf=0 first=0/0 last=1/93"),
        (br"(|]+){2,2452}(|)+]{2,2452}", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/93"),
        (br"(|]+){2,100}(|)+]{2,100}", 0, 0, "all=00000000 br=0 crlf=0 first=1/93 last=0/0"),
        (br"(|]+){2,3}(|)+]{2,3}", 0, 0, "all=00000000 br=0 crlf=0 first=1/93 last=0/0"),
        (br"(|]+){2}(|)+]{2}", 0, 0, "all=00000000 br=0 crlf=0 first=1/93 last=0/0"),
        (br"(|)+]{2,2452}", 0, 0, "all=00000000 br=0 crlf=0 first=1/93 last=1/93"),
        (br"(|]+)*]", 0, 0, "all=00000000 br=0 crlf=0 first=1/93 last=0/0"),
        (br"(a|)]", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/93"),
        (br"(|a)+b", 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=1/98"),
    ];
    check(rows);
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br"(|]+){2,2452}(|)+]{2,2452}", 0, 0, "bm=-"),
        (br"(a|)]", 0, 0, "bm=0000000000000000000000200200000000000000000000000000000000000000"),
        (br"(|a)+b", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
        (br"(|a){2,501}b", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
        (br"(|a){2,502}b", 0, 0, "bm=-"),
        (br"(|a){0,500}b", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
        (br"(|a){0,501}b", 0, 0, "bm=-"),
        (br"(|a){1,500}b", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
        (br"(|a){1,501}b", 0, 0, "bm=-"),
        (br"(?:(|a)(|a)){2,250}b", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
        (br"(?:(|a)(|a)){2,251}b", 0, 0, "bm=-"),
        (br"(|a){0,499}+b", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
        (br"(|a){0,500}+b", 0, 0, "bm=-"),
        (br"(|a){2,500}+b", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
        (br"(|a){2,501}+b", 0, 0, "bm=-"),
        (br"(|)(|a){1,499}+b", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
        (br"(|)(|a){1,500}+b", 0, 0, "bm=-"),
        (br"(?:(?:a|b){0,2}){333}c", 0, 0, "bm=0000000000000000000000000e00000000000000000000000000000000000000"),
        (br"(?:(?:a|b){0,2}){334}c", 0, 0, "bm=-"),
        (br"(?:(?:|a){0,3}){166}c", 0, 0, "bm=0000000000000000000000000a00000000000000000000000000000000000000"),
        (br"(?:(?:|a){0,3}){167}c", 0, 0, "bm=-"),
        (br"(?:(?:a|b)?+){333}c", 0, 0, "bm=0000000000000000000000000e00000000000000000000000000000000000000"),
        (br"(?:(?:a|b)?+){334}c", 0, 0, "bm=-"),
        (br"(?:(|a)(|a)){332}+(|a)b", 0, 0, "bm=0000000000000000000000000600000000000000000000000000000000000000"),
        (br"(?:(|a)(|a)){333}+(|a)b", 0, 0, "bm=-"),
    ];
    check_with(rows, render_bitmap);
}

/// Upstream compiles `(?!)` to `OP_FAIL` only when no quantifier follows
/// it; a quantified one is an `OP_ASSERT_NOT` group, which saves the first
/// and required code units before it for a zero repeat to restore (#563).
#[test]
fn quantified_fail_assertion_keeps_the_units_to_restore() {
    #[rustfmt::skip]
    let rows: &[Row] = &[
        (br#"a(?!)?a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(*nla:)?a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(?!)*a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(*negative_lookahead:){0,2}a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(*nla:)?a#a+(?:|||)#a+(?:|b)a#a+(?:|||)?a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (b"\0(?!)?aa\"\0", 0, 0, "all=00000000 br=0 crlf=0 first=1/0 last=1/0"),
        (b"\0(?!)?\0", 0, 0, "all=00000000 br=0 crlf=0 first=1/0 last=1/0"),
        (br#"aZb(?!)*"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/98"),
        (br#"aZb(?!)?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/98"),
        (br#"aZb(?!){0,2}"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/98"),
        (b"Z\0(?!)*", 0, 0, "all=00000000 br=0 crlf=0 first=1/90 last=1/0"),
        (br#"Z\x00(?!)?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/90 last=1/0"),
        (br#"Z\x00(?!){0,2}"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/90 last=1/0"),
        (br#"a(?!)??a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(?!)*+a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(?!)?+a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(?!)?(?!)?a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        // Already agreeing.
        (br#"(?!)?a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"a(?!x)?a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(?=x)?a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(?:(?!))?a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(?!)?"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=0/0"),
        (br#"ab(?!)?c"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/99"),
        (br#"(?!)*"#, 0, 0, "all=00000000 br=0 crlf=0 first=0/0 last=0/0"),
        (br#"aZb(?!)"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/98"),
        (br#"aZb(?!)+"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/98"),
        (br#"a(?!)a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(?!)+a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"a(?!){1}a"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/97 last=1/97"),
        (br#"x(?!)+y"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=1/121"),
        (br#"x(?!){2}y"#, 0, 0, "all=00000000 br=0 crlf=0 first=1/120 last=1/121"),
    ];
    check(rows);
}

/// The match of `subject` from 0, as (start, end), or `None`.
fn find(pattern: &[u8], options: u32, subject: &[u8]) -> Option<(usize, usize)> {
    let re = match Regex::new(pattern, &CompileOptions::with_options(options)) {
        Ok(re) => re,
        Err(e) => panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)),
    };
    let mut ov = vec![UNSET; 2];
    let mut st = MatchState::new();
    match re.match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov) {
        Ok(out) if out.status == MatchStatus::Matched => {
            ov.first().zip(ov.get(1)).map(|(&a, &b)| (a, b))
        }
        Ok(_) => None,
        Err(e) => panic!("match {:?}: {e:?}", String::from_utf8_lossy(subject)),
    }
}

/// The start-of-match facts above gate where matching is tried; the matches
/// stay libpcre2's.
#[test]
fn matches_keep_upstream_results() {
    let ext = ALT_EXTENDED_CLASS | UTF;
    type Case = (&'static [u8], u32, &'static [u8], Option<(usize, usize)>);
    let cases: &[Case] = &[
        (br"[\p{Nd}[^b]]x", ext, "\u{100}x".as_bytes(), Some((0, 3))),
        (br"[\p{Nd}[^b]]x", ext, b"bx", None),
        (br"[\p{Nd}[^b]]x", ext, b"ax", Some((0, 2))),
        (br"[^\p{Nd}[^b]]", ext, b"a1b", Some((2, 3))),
        (br"[\S\s]*x", UTF, "\u{100}abx".as_bytes(), Some((0, 5))),
        (br"[^\p{Any}]*x", UTF, b"aax", Some((2, 3))),
        (b"Kx", UCP | CASELESS, b"akx", Some((1, 3))),
        (b"Kx", UCP | CASELESS, b"AKX", Some((1, 3))),
        (b"abk", UCP | CASELESS, b"xABK", Some((1, 4))),
        (br"^(?=:b)\w{0}:", 0, b":b", Some((0, 1))),
        (b"bA[]*", ALLOW_EMPTY_CLASS, b"xbA", Some((1, 3))),
        (b"(?:a|^b){0}c", 0, b"xc", None),
        (b"(?:a|^b){0}c", 0, b"cx", Some((0, 1))),
        (b"(?:a|^b){0}c", MULTILINE, b"x\nc", Some((2, 3))),
        (b"(?:a|^b){0}c", MULTILINE, b"xc", None),
        (b"(?:a|.*b){0}c", 0, b"xc", None),
        (b"(?=(?:x|i){0}k)", 0, b"k", None),
        (b"(?=(?:x|i){0}k)", 0, b"ik", None),
        (
            b"(?r)[sS]",
            CASELESS | UTF,
            "x\u{17f}S".as_bytes(),
            Some((3, 4)),
        ),
        (b"[^[^A]]A", ext, b"xAA", Some((1, 3))),
        (b"(.*){1}+x", MULTILINE, b"ab\nx", None),
        (br"(?[(\x61)])", 0, b"ba", Some((1, 2))),
        (br"[\S]", UTF, "\u{10ffff}".as_bytes(), Some((0, 4))),
        (b"(|.*){0}x", 0, b"ax", None),
        (b"(|.*){0}x", 0, b"x", Some((0, 1))),
        (b"(|.*){0}x", 0, b"a\nx", Some((2, 3))),
        (b"(|.*){0}x", DOTALL, b"ax", None),
        (b"(|.*){0}x", DOTALL, b"x", Some((0, 1))),
        (br"(?=\w)+y|Y", 0, b"ay", Some((1, 2))),
        (br"(?=\w)+y|Y", 0, b"aY", Some((1, 2))),
        (br"(?=a)+\x06|a", 0, b"ba", Some((1, 2))),
        (
            br"[^[^A\x{100}]]x",
            ext,
            "\u{101}x\u{100}x".as_bytes(),
            Some((3, 6)),
        ),
        (br"(?=a)\s{1,2}+|x", 0, b"a x", Some((2, 3))),
    ];
    for &(pattern, options, subject, want) in cases {
        assert_eq!(
            find(pattern, options, subject),
            want,
            "{:?} on {:?}",
            String::from_utf8_lossy(pattern),
            String::from_utf8_lossy(subject)
        );
    }
}
