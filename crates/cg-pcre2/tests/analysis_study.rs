//! The study (#29): first and last code units, the start bitmap, the
//! minimum length, `MATCHEMPTY` and anchoring, against PCRE2 10.49.
//!
//! The tables are upstream's `/I` blocks from `testoutput2`, `testoutput5`
//! and `testoutput10`: each row is a pattern, the compile options its
//! modifiers give, and the study lines upstream prints for it, copied from
//! the testoutput file (the comment is the `testinputN` line). The lines
//! are rendered from [`Info`] the way `pcre2test` renders
//! `pcre2_pattern_info`, except that `Overall options: ... anchored` is the
//! line `ANCHORED` when the caller did not pass `PCRE2_ANCHORED`.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::options::{
    ALT_EXTENDED_CLASS, ANCHORED, CASELESS, CodeUnitKind, DOTALL, DUPNAMES, MULTILINE,
    NO_DOTSTAR_ANCHOR, NO_START_OPTIMIZE, OPTIM_DOTSTAR_ANCHOR, OPTIM_START_OPTIMIZE,
    OPTIMIZATION_ALL, UTF,
};
use cg_pcre2::{CompileOptions, Info, Regex};

/// One `/I` block.
struct Case {
    pattern: &'static [u8],
    options: CompileOptions,
    want: &'static [&'static str],
}

fn c(pattern: &'static [u8], options: u32, want: &'static [&'static str]) -> Case {
    Case {
        pattern,
        options: CompileOptions::with_options(options),
        want,
    }
}

impl Case {
    fn x(mut self, extra: u32) -> Case {
        self.options.extra_options = extra;
        self
    }
    fn optim(mut self, flags: u32) -> Case {
        self.options.optimization_flags = flags;
        self
    }
    fn nl(mut self, newline: u32) -> Case {
        self.options.newline = newline;
        self
    }
    fn bsr(mut self, bsr: u32) -> Case {
        self.options.bsr = bsr;
        self
    }
}

/// The pattern's [`Info`], from `Regex::new`.
fn info(pattern: &[u8], options: &CompileOptions) -> Info {
    match Regex::new(pattern, options) {
        Ok(re) => re.info().clone(),
        Err(e) => panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)),
    }
}

fn printable(c: u32) -> bool {
    (0x20..0x7f).contains(&c)
}

/// A code unit as `pcre2test` prints it.
fn unit(c: u32) -> String {
    match char::from_u32(c) {
        Some(ch) if c != 0xff && printable(c) => format!("'{ch}'"),
        _ => format!("\\x{c:02x}"),
    }
}

/// The study lines `pcre2test` prints for `info` (see the module comment).
fn render(info: &Info, options: &CompileOptions) -> Vec<String> {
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
    let start_optimize = options.optimization_flags & OPTIM_START_OPTIMIZE != 0
        && info.all_options & NO_START_OPTIMIZE == 0;
    if start_optimize {
        out.push(format!("Subject length lower bound = {}", info.min_length));
    }
    out
}

fn check(name: &str, cases: Vec<Case>) {
    let mut failures = Vec::new();
    for case in &cases {
        let got = render(&info(case.pattern, &case.options), &case.options);
        if got != case.want {
            failures.push(format!(
                "{:?} (options {:#x}):\n  want {:?}\n  got  {:?}",
                String::from_utf8_lossy(case.pattern),
                case.options.options,
                case.want,
                got
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{name}: {} of {} differ:\n{}",
        failures.len(),
        cases.len(),
        failures.join("\n")
    );
}

/// Every `/I` block of `testinput2` but one (`[aA]b[cC]`, below).
#[test]
fn testoutput2() {
    #[rustfmt::skip]
    let cases = vec![
        c(br#"(a)b|"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:28
        c(br#"abc"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:30
        c(br#"^abc"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:38
        c(br#"a+bc"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:45
        c(br#"a*bc"#, 0x0, &[r#"Starting code units: a b"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 2"#]), // 2:47
        c(br#"a{3}bc"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 5"#]), // 2:49
        c(br#"(abc|a+z)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:51
        c(br#"^abc$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:53
        c(br#".*b"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:84
        c(br#".*?b"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:86
        c(br#"cat|dog|elephant"#, 0x0, &[r#"Starting code units: c d e"#, r#"Subject length lower bound = 3"#]), // 2:88
        c(br#"cat|dog|elephant"#, 0x0, &[r#"Starting code units: c d e"#, r#"Subject length lower bound = 3"#]), // 2:92
        c(br#"cat|dog|elephant"#, 0x8, &[r#"Starting code units: C D E c d e"#, r#"Subject length lower bound = 3"#]), // 2:96
        c(br#"a|[bcd]"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Subject length lower bound = 1"#]), // 2:100
        c(br#"(a|[^\dZ])"#, 0x0, &[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y [ \ ] ^ _ ` a b c d"#, r#"  e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f \x80 \x81 \x82 \x83"#, r#"  \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92"#, r#"  \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1"#, r#"  \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf \xb0"#, r#"  \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf"#, r#"  \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce"#, r#"  \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd"#, r#"  \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec"#, r#"  \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb"#, r#"  \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:102
        c(br#"(a|b)*[\s]"#, 0x0, &[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20 a b"#, r#"Subject length lower bound = 1"#]), // 2:104
        c(br#"(a)(b)(c)\2"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 4"#]), // 2:110
        c(br#"(a)bc|(a)(b)\2"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:118
        c(br#"abc$"#, 0x10, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:130
        c(br#"the quick brown fox"#, 0x0, &[r#"First code unit = 't'"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 19"#]), // 2:138
        c(br#"the quick brown fox"#, 0x80000000, &[r#"First code unit = 't'"#, r#"Subject length lower bound = 19"#]), // 2:142
        c(br#"^abc|def"#, 0x0, &[r#"Starting code units: a d"#, r#"Subject length lower bound = 3"#]), // 2:149
        c(br#".*((abc)$|(def))"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 3"#]), // 2:153
        c(br#"[^aeiou ]{3,}"#, 0x0, &[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4 5 6"#, r#"  7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z ["#, r#"  \ ] ^ _ ` b c d f g h j k l m n p q r s t v w x y z { | } ~ \x7f \x80 \x81"#, r#"  \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90"#, r#"  \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f"#, r#"  \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae"#, r#"  \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd"#, r#"  \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc"#, r#"  \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb"#, r#"  \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea"#, r#"  \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9"#, r#"  \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 3"#]), // 2:161
        c(br#"<.*>"#, 0x0, &[r#"First code unit = '<'"#, r#"Last code unit = '>'"#, r#"Subject length lower bound = 2"#]), // 2:164
        c(br#"<.*?>"#, 0x0, &[r#"First code unit = '<'"#, r#"Last code unit = '>'"#, r#"Subject length lower bound = 2"#]), // 2:167
        c(br#"<.*>"#, 0x40000, &[r#"First code unit = '<'"#, r#"Last code unit = '>'"#, r#"Subject length lower bound = 2"#]), // 2:170
        c(br#"(?U)<.*>"#, 0x0, &[r#"First code unit = '<'"#, r#"Last code unit = '>'"#, r#"Subject length lower bound = 2"#]), // 2:173
        c(br#"<.*?>"#, 0x40000, &[r#"First code unit = '<'"#, r#"Last code unit = '>'"#, r#"Subject length lower bound = 2"#]), // 2:176
        c(br#"={3,}"#, 0x40000, &[r#"First code unit = '='"#, r#"Last code unit = '='"#, r#"Subject length lower bound = 3"#]), // 2:179
        c(br#"(?U)={3,}?"#, 0x0, &[r#"First code unit = '='"#, r#"Last code unit = '='"#, r#"Subject length lower bound = 3"#]), // 2:182
        c(br#"(?<!bar|cattle)foo"#, 0x0, &[r#"First code unit = 'f'"#, r#"Last code unit = 'o'"#, r#"Subject length lower bound = 3"#]), // 2:185
        c(br#"(?i)abc"#, 0x0, &[r#"First code unit = 'a' (caseless)"#, r#"Last code unit = 'c' (caseless)"#, r#"Subject length lower bound = 3"#]), // 2:196
        c(br#"(a|(?m)a)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:198
        c(br#"(?i)^1234"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = '1'"#, r#"Subject length lower bound = 4"#]), // 2:200
        c(br#"(^b|(?i)^d)"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: D b d"#, r#"Subject length lower bound = 1"#]), // 2:202
        c(br#"(?s).*"#, 0x0, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:204
        c(br#"[abcd]"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Subject length lower bound = 1"#]), // 2:206
        c(br#"(?i)[abcd]"#, 0x0, &[r#"Starting code units: A B C D a b c d"#, r#"Subject length lower bound = 1"#]), // 2:208
        c(br#"(?m)[xy]|(b|c)"#, 0x0, &[r#"Starting code units: b c x y"#, r#"Subject length lower bound = 1"#]), // 2:210
        c(br#"(^a|^b)"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 1"#]), // 2:212
        c(br#"(?i)(^a|^b)"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 1"#]), // 2:214
        c(br#"((?s)blah)\s+\1"#, 0x0, &[r#"First code unit = 'b'"#, r#"Last code unit = 'h'"#, r#"Subject length lower bound = 9"#]), // 2:230
        c(br#"((?i)blah)\s+\1"#, 0x0, &[r#"First code unit = 'b' (caseless)"#, r#"Last code unit = 'h' (caseless)"#, r#"Subject length lower bound = 9"#]), // 2:232
        c(br#"((?i)b)"#, 0x0, &[r#"First code unit = 'b' (caseless)"#, r#"Subject length lower bound = 1"#]), // 2:234
        c(br#"(a*b|(?i:c*(?-i)d))"#, 0x0, &[r#"Starting code units: C a b c d"#, r#"Subject length lower bound = 1"#]), // 2:236
        c(br#"a$"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:238
        c(br#"a$"#, 0x400, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:245
        c(br#"\Aabc"#, 0x400, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:252
        c(br#"^abc"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:254
        c(br#"^((a+)(?U)([ab]+)(?-U)([bc]+)(\w*))"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:256
        c(br#"(?<=foo)[ab]"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 2:259
        c(br#"(?<!foo)(alpha|omega)"#, 0x0, &[r#"Starting code units: a o"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 5"#]), // 2:261
        c(br#"(?!alphabet)[ab]"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 2:263
        c(br#"(?<=foo\n)^bar"#, 0x400, &[r#"Last code unit = 'r'"#, r#"Subject length lower bound = 3"#]), // 2:265
        c(br#"^(?<=foo\n)bar"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'r'"#, r#"Subject length lower bound = 3"#]), // 2:272
        c(br#"(?>^abc)"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:279
        c(br#"(?<=bullock|donkey)-cart"#, 0x0, &[r#"First code unit = '-'"#, r#"Last code unit = 't'"#, r#"Subject length lower bound = 5"#]), // 2:291
        c(br#"(?<=ab(?i)x|y|z)"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:298
        c(br#"(?>.*)(?<=(abcd)|(xyz))"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:300
        c(br#"(?<=ab(?i)x(?-i)y|(?i)z|b)ZZ"#, 0x0, &[r#"First code unit = 'Z'"#, r#"Last code unit = 'Z'"#, r#"Subject length lower bound = 2"#]), // 2:304
        c(br#"(?<!(foo)a)bar"#, 0x0, &[r#"First code unit = 'b'"#, r#"Last code unit = 'r'"#, r#"Subject length lower bound = 3"#]), // 2:317
        c(br#"(a)bc(d)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 4"#]), // 2:405
        c(br#"(.{20})"#, 0x0, &[r#"Subject length lower bound = 20"#]), // 2:410
        c(br#"(.{15})"#, 0x0, &[r#"Subject length lower bound = 15"#]), // 2:415
        c(br#"(.{16})"#, 0x0, &[r#"Subject length lower bound = 16"#]), // 2:419
        c(br#"^(a|(bc))de(f)"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: a b"#, r#"Subject length lower bound = 4"#]), // 2:423
        c(br#"^abc\00def"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 7"#]), // 2:428
        c(b"word ((?:[a-zA-Z0-9]+ )((?:[a-zA-Z0-9]+ )((?:[a-zA-Z0-9]+ )((?:[a-zA-Z0-9]+\x0a)((?:[a-zA-Z0-9]+ )((?:[a-zA-Z0-9]+ )((?:[a-zA-Z0-9]+ )((?:[a-zA-Z0-9]+\x0a)?)?)?)?)?)?)?)?)?otherword", 0x0, &[r#"First code unit = 'w'"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 14"#]), // 2:431
        c(br#".*X"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'X'"#, r#"Subject length lower bound = 1"#]), // 2:435
        c(br#".*X"#, 0x20, &[r#"ANCHORED"#, r#"Last code unit = 'X'"#, r#"Subject length lower bound = 1"#]), // 2:437
        c(br#"(.*X|^B)"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 1"#]), // 2:439
        c(br#"(.*X|^B)"#, 0x20, &[r#"ANCHORED"#, r#"Subject length lower bound = 1"#]), // 2:441
        c(br#"(?s)(.*X|^B)"#, 0x0, &[r#"ANCHORED"#, r#"Subject length lower bound = 1"#]), // 2:443
        c(br#"(?s:.*X|^B)"#, 0x0, &[r#"ANCHORED"#, r#"Subject length lower bound = 1"#]), // 2:445
        c(br#"\Biss\B"#, 0x0, &[r#"First code unit = 'i'"#, r#"Last code unit = 's'"#, r#"Subject length lower bound = 3"#]), // 2:447
        c(br#"iss"#, 0x0, &[r#"First code unit = 'i'"#, r#"Last code unit = 's'"#, r#"Subject length lower bound = 3"#]), // 2:450
        c(br#"\Biss\B"#, 0x0, &[r#"First code unit = 'i'"#, r#"Last code unit = 's'"#, r#"Subject length lower bound = 3"#]), // 2:453
        c(br#"\Biss\B"#, 0x0, &[r#"First code unit = 'i'"#, r#"Last code unit = 's'"#, r#"Subject length lower bound = 3"#]), // 2:456
        c(br#"(?<=[Ms])iss"#, 0x0, &[r#"First code unit = 'i'"#, r#"Last code unit = 's'"#, r#"Subject length lower bound = 3"#]), // 2:461
        c(br#"(?<=[Ms])iss"#, 0x0, &[r#"First code unit = 'i'"#, r#"Last code unit = 's'"#, r#"Subject length lower bound = 3"#]), // 2:464
        c(br#"^iss"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'i'"#, r#"Subject length lower bound = 3"#]), // 2:467
        c(br#".*iss"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 's'"#, r#"Subject length lower bound = 3"#]), // 2:470
        c(br#".i."#, 0x0, &[r#"Last code unit = 'i'"#, r#"Subject length lower bound = 3"#]), // 2:473
        c(br#"^.is"#, 0x0, &[r#"ANCHORED"#, r#"Subject length lower bound = 3"#]), // 2:479
        c(br#"^ab\n"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:482
        c(br#"^ab\n"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = \x0a"#, r#"Subject length lower bound = 3"#]), // 2:485
        c(br#"abc"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:491
        c(br#"abc|bac"#, 0x0, &[r#"Starting code units: a b"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:493
        c(br#"(abc|bac)"#, 0x0, &[r#"Starting code units: a b"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:495
        c(br#"(abc|(c|dc))"#, 0x0, &[r#"Starting code units: a c d"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 1"#]), // 2:497
        c(br#"(abc|(d|de)c)"#, 0x0, &[r#"Starting code units: a d"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 2"#]), // 2:499
        c(br#"a*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:501
        c(br#"a+"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:503
        c(br#"(baa|a+)"#, 0x0, &[r#"Starting code units: a b"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:505
        c(br#"a{0,3}"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:507
        c(br#"baa{3,}"#, 0x0, &[r#"First code unit = 'b'"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 5"#]), // 2:509
        c(br#""([^\\"]+|\\.)*""#, 0x0, &[r#"First code unit = '"'"#, r#"Last code unit = '"'"#, r#"Subject length lower bound = 2"#]), // 2:511
        c(br#"(abc|ab[cd])"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:513
        c(br#"(a|.)"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:515
        c(br#"a|ba|\w"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:517
        c(br#"abc(?=pqr)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'r'"#, r#"Subject length lower bound = 3"#]), // 2:519
        c(br#"...(?<=abc)"#, 0x0, &[r#"Subject length lower bound = 3"#]), // 2:521
        c(br#"abc(?!pqr)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:523
        c(br#"ab."#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:525
        c(br#"ab[xyz]"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:527
        c(br#"abc*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:529
        c(br#"ab.c*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:531
        c(br#"a.c*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:533
        c(br#".c*"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:535
        c(br#"ac*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:537
        c(br#"(a.c*|b.c*)"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 2"#]), // 2:539
        c(br#"a.c*|aba"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:541
        c(br#".+a"#, 0x0, &[r#"Last code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:543
        c(br#"(?=abcda)a.*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:545
        c(br#"(?=a)a.*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:547
        c(br#"a(b)*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:549
        c(br#"a\d*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:551
        c(br#"ab\d*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:553
        c(br#"a(\d)*"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:555
        c(br#"abcde{0,0}"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 4"#]), // 2:557
        c(br#"ab\d+"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:559
        c(br#"a(?(1)b)(.)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:561
        c(br#"a(?(1)bag|big)(.)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'g'"#, r#"Subject length lower bound = 5"#]), // 2:563
        c(br#"a(?(1)bag|big)*(.)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:565
        c(br#"a(?(1)bag|big)+(.)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'g'"#, r#"Subject length lower bound = 5"#]), // 2:567
        c(br#"a(?(1)b..|b..)(.)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 5"#]), // 2:569
        c(br#"ab\d{0}e"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'e'"#, r#"Subject length lower bound = 3"#]), // 2:571
        c(br#"a?b?"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:573
        c(br#"|-"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:581
        c(br#"^.?abcd"#, 0x0, &[r#"ANCHORED"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 4"#]), // 2:588
        c(b"\\(             # ( at start\x0a  (?:           # Non-capturing bracket\x0a  (?>[^()]+)    # Either a sequence of non-brackets (no backtracking)\x0a  |             # Or\x0a  (?R)          # Recurse - i.e. nested bracketed string\x0a  )*            # Zero or more contents\x0a  \\)            # Closing )\x0a  ", 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:590
        c(br#"\(  ( (?>[^()]+) | (?R) )* \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:610
        c(br#"\(  (?: (?>[^()]+) | (?R) ) \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 3"#]), // 2:614
        c(br#"\(  (?: (?>[^()]+) | (?R) )? \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:622
        c(br#"\(  ( (?>[^()]+) | (?R) )* \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:626
        c(br#"\( ( ( (?>[^()]+) | (?R) )* ) \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:629
        c(br#"\( (123)? ( ( (?>[^()]+) | (?R) )* ) \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:632
        c(br#"\( ( (123)? ( (?>[^()]+) | (?R) )* ) \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:636
        c(br#"\( (((((((((( ( (?>[^()]+) | (?R) )* )))))))))) \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:640
        c(br#"\( ( ( (?>[^()<>]+) | ((?>[^()]+)) | (?R) )* ) \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:643
        c(br#"\( ( ( (?>[^()]+) | ((?R)) )* ) \) "#, 0x80, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 2"#]), // 2:646
        c(br#"^[[:alnum:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:650
        c(br#"^[[:^alnum:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ [ \ ] ^ _ ` { | } ~ \x7f \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88"#, r#"  \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97"#, r#"  \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6"#, r#"  \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5"#, r#"  \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4"#, r#"  \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3"#, r#"  \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2"#, r#"  \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1"#, r#"  \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:652
        c(br#"^[[:alpha:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: A B C D E F G H I J K L M N O P Q R S T U V W X Y Z"#, r#"  a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:654
        c(br#"^[[:^alpha:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ [ \ ] ^ _ ` { | } ~ \x7f \x80 \x81 \x82 \x83 \x84"#, r#"  \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92 \x93"#, r#"  \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1 \xa2"#, r#"  \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf \xb0 \xb1"#, r#"  \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf \xc0"#, r#"  \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf"#, r#"  \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde"#, r#"  \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed"#, r#"  \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc"#, r#"  \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:656
        c(br#"[_[:alpha:]]"#, 0x0, &[r#"Starting code units: A B C D E F G H I J K L M N O P Q R S T U V W X Y Z"#, r#"  _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:658
        c(br#"^[[:ascii:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y"#, r#"  Z [ \ ] ^ _ ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~"#, r#"  \x7f"#, r#"Subject length lower bound = 1"#]), // 2:660
        c(br#"^[[:^ascii:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a"#, r#"  \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99"#, r#"  \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8"#, r#"  \xa9 \xaa \xab \xac \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7"#, r#"  \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6"#, r#"  \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5"#, r#"  \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4"#, r#"  \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3"#, r#"  \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:662
        c(br#"^[[:blank:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x09 \x20"#, r#"Subject length lower bound = 1"#]), // 2:664
        c(br#"^[[:^blank:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x0a \x0b"#, r#"  \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19 \x1a"#, r#"  \x1b \x1c \x1d \x1e \x1f ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4 5 6 7 8 9"#, r#"  : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^"#, r#"  _ ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f \x80"#, r#"  \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f"#, r#"  \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e"#, r#"  \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad"#, r#"  \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc"#, r#"  \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb"#, r#"  \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda"#, r#"  \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9"#, r#"  \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8"#, r#"  \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:666
        c(br#"[\n\x0b\x0c\x0d[:blank:]]"#, 0x0, &[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20"#, r#"Subject length lower bound = 1"#]), // 2:668
        c(br#"^[[:cntrl:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x7f"#, r#"Subject length lower bound = 1"#]), // 2:670
        c(br#"^[[:digit:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Subject length lower bound = 1"#]), // 2:672
        c(br#"^[[:graph:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4 5 6 7 8 9 :"#, r#"  ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^ _"#, r#"  ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~"#, r#"Subject length lower bound = 1"#]), // 2:674
        c(br#"^[[:lower:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:676
        c(br#"^[[:print:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4 5 6 7 8"#, r#"  9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ]"#, r#"  ^ _ ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~"#, r#"Subject length lower bound = 1"#]), // 2:678
        c(br#"^[[:punct:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: ! " # $ % & ' ( ) * + , - . / : ; < = > ? @ [ \ ] ^"#, r#"  _ ` { | } ~"#, r#"Subject length lower bound = 1"#]), // 2:680
        c(br#"^[[:space:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20"#, r#"Subject length lower bound = 1"#]), // 2:682
        c(br#"^[[:upper:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: A B C D E F G H I J K L M N O P Q R S T U V W X Y Z"#, r#"Subject length lower bound = 1"#]), // 2:684
        c(br#"^[[:xdigit:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F a b c d e f"#, r#"Subject length lower bound = 1"#]), // 2:686
        c(br#"^[[:word:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:688
        c(br#"^[[:^cntrl:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4 5 6 7 8"#, r#"  9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ]"#, r#"  ^ _ ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x80 \x81"#, r#"  \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90"#, r#"  \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f"#, r#"  \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae"#, r#"  \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd"#, r#"  \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc"#, r#"  \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb"#, r#"  \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea"#, r#"  \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9"#, r#"  \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:690
        c(br#"^[12[:^digit:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 1 2 : ; <"#, r#"  = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^ _ ` a"#, r#"  b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f \x80 \x81 \x82"#, r#"  \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91"#, r#"  \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0"#, r#"  \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf"#, r#"  \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe"#, r#"  \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd"#, r#"  \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc"#, r#"  \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb"#, r#"  \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa"#, r#"  \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:692
        c(br#"^[[:^blank:]]"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x0a \x0b"#, r#"  \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19 \x1a"#, r#"  \x1b \x1c \x1d \x1e \x1f ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4 5 6 7 8 9"#, r#"  : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^"#, r#"  _ ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f \x80"#, r#"  \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f"#, r#"  \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e"#, r#"  \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad"#, r#"  \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc"#, r#"  \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb"#, r#"  \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda"#, r#"  \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9"#, r#"  \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8"#, r#"  \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:694
        c(br#"[01[:alpha:]%]"#, 0x0, &[r#"Starting code units: % 0 1 A B C D E F G H I J K L M N O P Q R S T U V W"#, r#"  X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:696
        c(br#"[[:upper:]]"#, 0x8, &[r#"Starting code units: A B C D E F G H I J K L M N O P Q R S T U V W X Y Z"#, r#"  a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:704
        c(br#"[[:lower:]]"#, 0x8, &[r#"Starting code units: A B C D E F G H I J K L M N O P Q R S T U V W X Y Z"#, r#"  a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:708
        c(br#"((?-i)[[:lower:]])[[:lower:]]"#, 0x8, &[r#"Starting code units: a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 2"#]), // 2:712
        c(br#"(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\d+(?:\s|$))(\w+)\s+(\270)"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Subject length lower bound = 1"#]), // 2:725
        c(br#"(main(O)?)+"#, 0x0, &[r#"First code unit = 'm'"#, r#"Last code unit = 'n'"#, r#"Subject length lower bound = 4"#]), // 2:730
        c(br#"^(a(b)?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:736
        c(br#"^(aa(bb)?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:739
        c(br#"^(aa|aa(bb))+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:742
        c(br#"^(aa(bb)??)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:745
        c(br#"^(?:aa(bb)?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:748
        c(br#"^(aa(b(b))?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:751
        c(br#"^(?:aa(b(b))?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:754
        c(br#"^(?:aa(b(?:b))?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:757
        c(br#"^(?:aa(bb(?:b))?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:760
        c(br#"^(?:aa(b(?:bb))?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:763
        c(br#"^(?:aa(?:b(b))?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:766
        c(br#"^(?:aa(?:b(bb))?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:769
        c(br#"^(aa(b(bb))?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:772
        c(br#"^(aa(bb(bb))?)+$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:775
        c(br#"#"#, 0x80, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:780
        c(br#"a#"#, 0x80, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:782
        c(br#"[\s]"#, 0x0, &[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20"#, r#"Subject length lower bound = 1"#]), // 2:784
        c(br#"[\S]"#, 0x0, &[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x0e \x0f"#, r#"  \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19 \x1a \x1b \x1c \x1d \x1e"#, r#"  \x1f ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4 5 6 7 8 9 : ; < = > ? @ A B C"#, r#"  D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^ _ ` a b c d e f g h"#, r#"  i j k l m n o p q r s t u v w x y z { | } ~ \x7f \x80 \x81 \x82 \x83 \x84"#, r#"  \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e \x8f \x90 \x91 \x92 \x93"#, r#"  \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d \x9e \x9f \xa0 \xa1 \xa2"#, r#"  \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac \xad \xae \xaf \xb0 \xb1"#, r#"  \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb \xbc \xbd \xbe \xbf \xc0"#, r#"  \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf"#, r#"  \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde"#, r#"  \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed"#, r#"  \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc"#, r#"  \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:786
        c(br#"a(?i)b"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b' (caseless)"#, r#"Subject length lower bound = 2"#]), // 2:788
        c(br#"(a(?i)b)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b' (caseless)"#, r#"Subject length lower bound = 2"#]), // 2:794
        c(br#"   (?i)abc"#, 0x80, &[r#"First code unit = 'a' (caseless)"#, r#"Last code unit = 'c' (caseless)"#, r#"Subject length lower bound = 3"#]), // 2:800
        c(b"#this is a comment\x0a  (?i)abc", 0x80, &[r#"First code unit = 'a' (caseless)"#, r#"Last code unit = 'c' (caseless)"#, r#"Subject length lower bound = 3"#]), // 2:802
        c(br#"123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890"#, 0x0, &[r#"First code unit = '1'"#, r#"Last code unit = '0'"#, r#"Subject length lower bound = 300"#]), // 2:805
        c(br#"\Q123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890"#, 0x0, &[r#"First code unit = '1'"#, r#"Last code unit = '0'"#, r#"Subject length lower bound = 300"#]), // 2:807
        c(br#"\Q\E"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:809
        c(br#"\Q\Ex"#, 0x0, &[r#"First code unit = 'x'"#, r#"Subject length lower bound = 1"#]), // 2:812
        c(br#" \Q\E"#, 0x0, &[r#"First code unit = ' '"#, r#"Subject length lower bound = 1"#]), // 2:814
        c(br#"a\Q\E"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:816
        c(br#"a\Q\Eb"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:821
        c(br#"\Q\Eabc"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:824
        c(br#"x*+\w"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Subject length lower bound = 1"#]), // 2:826
        c(br#"x?+"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:830
        c(br#"x++"#, 0x0, &[r#"First code unit = 'x'"#, r#"Subject length lower bound = 1"#]), // 2:832
        c(br#"x{1,3}+"#, 0x0, &[r#"First code unit = 'x'"#, r#"Subject length lower bound = 1"#]).optim(6), // 2:855
        c(br#"(x)*+"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:857
        c(br#"^(\w++|\s++)*$"#, 0x0, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:859
        c(br#"(\d++)(\w)"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Subject length lower bound = 2"#]), // 2:864
        c(br#"a++b"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:869
        c(br#"(a++b)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:872
        c(br#"(a++)b"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:875
        c(br#"([^()]++|\([^()]*\))+"#, 0x0, &[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( * + , - . / 0 1 2 3 4 5"#, r#"  6 7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z"#, r#"  [ \ ] ^ _ ` a b c d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f"#, r#"  \x80 \x81 \x82 \x83 \x84 \x85 \x86 \x87 \x88 \x89 \x8a \x8b \x8c \x8d \x8e"#, r#"  \x8f \x90 \x91 \x92 \x93 \x94 \x95 \x96 \x97 \x98 \x99 \x9a \x9b \x9c \x9d"#, r#"  \x9e \x9f \xa0 \xa1 \xa2 \xa3 \xa4 \xa5 \xa6 \xa7 \xa8 \xa9 \xaa \xab \xac"#, r#"  \xad \xae \xaf \xb0 \xb1 \xb2 \xb3 \xb4 \xb5 \xb6 \xb7 \xb8 \xb9 \xba \xbb"#, r#"  \xbc \xbd \xbe \xbf \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca"#, r#"  \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9"#, r#"  \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8"#, r#"  \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7"#, r#"  \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 2:878
        c(br#"\(([^()]++|\([^()]+\))+\)"#, 0x0, &[r#"First code unit = '('"#, r#"Last code unit = ')'"#, r#"Subject length lower bound = 3"#]), // 2:881
        c(br#"(abc){1,3}+"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:887
        c(br#"x(?U)a++b"#, 0x0, &[r#"First code unit = 'x'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:897
        c(br#"(?U)xa++b"#, 0x0, &[r#"First code unit = 'x'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:900
        c(br#"^((a+)(?U)([ab]+)(?-U)([bc]+)(\w*))"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:903
        c(br#"^x(?U)a+b"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'x'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:905
        c(br#"^x(?U)(a+)b"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'x'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:907
        c(br#"[\s]"#, 0x0, &[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20"#, r#"Subject length lower bound = 1"#]), // 2:949
        c(br#"[[:space:]]"#, 0x0, &[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20"#, r#"Subject length lower bound = 1"#]), // 2:951
        c(br#"[[:space:]abcde]"#, 0x0, &[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20 a b c d e"#, r#"Subject length lower bound = 1"#]), // 2:953
        c(br#"< (?: (?(R) \d++  | [^<>]*+) | (?R)) * >"#, 0x80, &[r#"First code unit = '<'"#, r#"Last code unit = '>'"#, r#"Subject length lower bound = 2"#]), // 2:955
        c(br#"8J\$WE\<\.rX\+ix\[d1b\!H\#\?vV0vrK\:ZH1\=2M\>iV\;\?aPhFB\<\*vW\@QW\@sO9\}cfZA\-i\'w\%hKd6gt1UJP\,15_\#QY\$M\^Mss_U\/\]\&LK9\[5vQub\^w\[KDD\<EjmhUZ\?\.akp2dF\>qmj\;2\}YWFdYx\.Ap\]hjCPTP\(n28k\+3\;o\&WXqs\/gOXdr\$\:r\'do0\;b4c\(f_Gr\=\"\\4\)\[01T7ajQJvL\$W\~mL_sS\/4h\:x\*\[ZN\=KLs\&L5zX\/\/\>it\,o\:aU\(\;Z\>pW\&T7oP\'2K\^E\:x9\'c\[\%z\-\,64JQ5AeH_G\#KijUKghQw\^\\vea3a\?kka_G\$8\#\`\*kynsxzBLru\'\]k_\[7FrVx\}\^\=\$blx\>s\-N\%j\;D\*aZDnsw\:YKZ\%Q\.Kne9\#hP\?\+b3\(SOvL\,\^\;\&u5\@\?5C5Bhb\=m\-vEh_L15Jl\]U\)0RP6\{q\%L\^_z5E\'Dw6X\b"#, 0x0, &[r#"First code unit = '8'"#, r#"Last code unit = 'X'"#, r#"Subject length lower bound = 409"#]), // 2:965
        c(br#"\$\<\.X\+ix\[d1b\!H\#\?vV0vrK\:ZH1\=2M\>iV\;\?aPhFB\<\*vW\@QW\@sO9\}cfZA\-i\'w\%hKd6gt1UJP\,15_\#QY\$M\^Mss_U\/\]\&LK9\[5vQub\^w\[KDD\<EjmhUZ\?\.akp2dF\>qmj\;2\}YWFdYx\.Ap\]hjCPTP\(n28k\+3\;o\&WXqs\/gOXdr\$\:r\'do0\;b4c\(f_Gr\=\"\\4\)\[01T7ajQJvL\$W\~mL_sS\/4h\:x\*\[ZN\=KLs\&L5zX\/\/\>it\,o\:aU\(\;Z\>pW\&T7oP\'2K\^E\:x9\'c\[\%z\-\,64JQ5AeH_G\#KijUKghQw\^\\vea3a\?kka_G\$8\#\`\*kynsxzBLru\'\]k_\[7FrVx\}\^\=\$blx\>s\-N\%j\;D\*aZDnsw\:YKZ\%Q\.Kne9\#hP\?\+b3\(SOvL\,\^\;\&u5\@\?5C5Bhb\=m\-vEh_L15Jl\]U\)0RP6\{q\%L\^_z5E\'Dw6X\b"#, 0x0, &[r#"First code unit = '$'"#, r#"Last code unit = 'X'"#, r#"Subject length lower bound = 404"#]), // 2:967
        c(br#"(.*)\d+\1"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:969
        c(br#"(.*)\d+"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 1"#]), // 2:971
        c(br#"(.*)\d+\1"#, 0x20, &[r#"Subject length lower bound = 1"#]), // 2:973
        c(br#"(.*)\d+"#, 0x20, &[r#"ANCHORED"#, r#"Subject length lower bound = 1"#]), // 2:975
        c(br#"(.*(xyz))\d+\2"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 7"#]), // 2:977
        c(br#"((.*))\d+\1"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:979
        c(br#"a[b]"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:982
        c(br#"(?=a).*"#, 0x0, &[r#"May match empty string"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:984
        c(br#"(?=abc).xyz"#, 0x8, &[r#"First code unit = 'a' (caseless)"#, r#"Last code unit = 'z' (caseless)"#, r#"Subject length lower bound = 4"#]), // 2:986
        c(br#"(?=abc)(?i).xyz"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'z' (caseless)"#, r#"Subject length lower bound = 4"#]), // 2:988
        c(br#"(?=a)(?=b)"#, 0x0, &[r#"May match empty string"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:990
        c(br#"(?=.)a"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:992
        c(br#"((?=abcda)a)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:994
        c(br#"((?=abcda)ab)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:996
        c(br#"()a"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:998
        c(br#"(?:(?=.)|(?<!x))a"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:1000
        c(br#"(?(1)ab|ac)(.)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:1002
        c(br#"(?(1)abz|acz)(.)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 4"#]), // 2:1004
        c(br#"(?(1)abz)(.)"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:1006
        c(br#"(?(1)abz)(1)23"#, 0x0, &[r#"Last code unit = '3'"#, r#"Subject length lower bound = 3"#]), // 2:1008
        c(br#"(a)+"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:1010
        c(br#"(a){2,3}"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:1012
        c(br#"(a)*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1014
        c(br#"[a]"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:1016
        c(br#"[ab]"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 2:1018
        c(br#"[ab]"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 2:1020
        c(br#"[^a]"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:1022
        c(br#"\d456"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Last code unit = '6'"#, r#"Subject length lower bound = 4"#]), // 2:1024
        c(br#"\d456"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Last code unit = '6'"#, r#"Subject length lower bound = 4"#]), // 2:1026
        c(br#"a^b"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1028
        c(br#"^a"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:1030
        c(br#"c|abc"#, 0x0, &[r#"Starting code units: a c"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 1"#]), // 2:1036
        c(br#"(?i)[ab]"#, 0x0, &[r#"Starting code units: A B a b"#, r#"Subject length lower bound = 1"#]), // 2:1038
        c(br#"[ab](?i)cd"#, 0x0, &[r#"Starting code units: a b"#, r#"Last code unit = 'd' (caseless)"#, r#"Subject length lower bound = 3"#]), // 2:1040
        c(br#"abc(?C)def"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'f'"#, r#"Subject length lower bound = 6"#]), // 2:1042
        c(br#"abc(?C)de(?C1)f"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'f'"#, r#"Subject length lower bound = 6"#]), // 2:1049
        c(br#"(?C1)\dabc(?C2)def"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Last code unit = 'f'"#, r#"Subject length lower bound = 7"#]), // 2:1052
        c(br#"(?C1)\dabc(?C2)def"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Last code unit = 'f'"#, r#"Subject length lower bound = 7"#]), // 2:1057
        c(br#"(?C255)ab"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1062
        c(br#"abc(?C)def"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'f'"#, r#"Subject length lower bound = 6"#]), // 2:1070
        c(br#"(abc)(?C)de(?C1)f"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'f'"#, r#"Subject length lower bound = 6"#]), // 2:1073
        c(br#"(?C0)(abc(?C1))*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1080
        c(br#"(\d{3}(?C))*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1085
        c(br#"((xyz)(?C)p|(?C1)xyzabc)"#, 0x0, &[r#"First code unit = 'x'"#, r#"Subject length lower bound = 4"#]), // 2:1090
        c(br#"(X)((xyz)(?C)p|(?C1)xyzabc)"#, 0x0, &[r#"First code unit = 'X'"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 5"#]), // 2:1093
        c(br#"(?=(abc))(?C)abcdef"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'f'"#, r#"Subject length lower bound = 6"#]), // 2:1096
        c(br#"(?!(abc)(?C1)d)(?C2)abcxyz"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 6"#]), // 2:1099
        c(br#"(?<=(abc)(?C))xyz"#, 0x0, &[r#"First code unit = 'x'"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 3"#]), // 2:1102
        c(br#"a(b+)(c*)(?C1)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1105
        c(br#"a(b+?)(c*?)(?C1)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1109
        c(br#"(?C)abc"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:1113
        c(br#"(?C)^abc"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:1115
        c(br#"(?C)a|b"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 2:1117
        c(br#"a|(b)(?C)"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 2:1119
        c(br#"x(ab|(bc|(de|(?R))))"#, 0x0, &[r#"First code unit = 'x'"#, r#"Subject length lower bound = 3"#]), // 2:1122
        c(br#"^([^()]|\((?1)*\))*$"#, 0x0, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:1131
        c(br#"^>abc>([^()]|\((?1)*\))*<xyz<$"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = '>'"#, r#"Last code unit = '<'"#, r#"Subject length lower bound = 10"#]), // 2:1138
        c(br#"(a(?1)b)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1143
        c(br#"(a(?1)+b)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1145
        c(br#"^(\d+|\((?1)([+*-])(?1)\)|-(?1))$"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: ( - 0 1 2 3 4 5 6 7 8 9"#, r#"Subject length lower bound = 1"#]), // 2:1147
        c(br#"^(x(y|(?1){2})z)"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'x'"#, r#"Subject length lower bound = 3"#]), // 2:1154
        c(br#"((< (?: (?(R) \d++  | [^<>]*+) | (?2)) * >))"#, 0x80, &[r#"First code unit = '<'"#, r#"Last code unit = '>'"#, r#"Subject length lower bound = 2"#]), // 2:1161
        c(br#"^(abc)def(?1)"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 9"#]), // 2:1175
        c(br#"^(a|b|c)=(?1)+"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: a b c"#, r#"Subject length lower bound = 2"#]), // 2:1178
        c(br#"^(a|b|c)=((?1))+"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: a b c"#, r#"Subject length lower bound = 2"#]), // 2:1183
        c(br#"a(?P<name1>b|c)d(?P<longername2>e)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'e'"#, r#"Subject length lower bound = 4"#]), // 2:1188
        c(br#"(?:a(?P<c>c(?P<d>d)))(?P<a>a)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 4"#]), // 2:1192
        c(br#"(?P<a>a)...(?P=a)bbb(?P>a)d"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 10"#]), // 2:1194
        c(br#"^\W*(?:(?P<one>(?P<two>.)\W*(?P>one)\W*(?P=two)|)|(?P<three>(?P<four>.)\W*(?P>three)\W*(?P=four)|\W*.\W*))\W*$"#, 0x8, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:1196
        c(br#"((?(R)a|b))\1(?1)?"#, 0x0, &[r#"Subject length lower bound = 2"#]), // 2:1204
        c(br#"(.*)a"#, 0x20, &[r#"ANCHORED"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:1208
        c(br#"(.*)a\1"#, 0x20, &[r#"Last code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:1210
        c(br#"(.*)a(b)\2"#, 0x20, &[r#"ANCHORED"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:1212
        c(br#"((.*)a|(.*)b)z"#, 0x20, &[r#"ANCHORED"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 2"#]), // 2:1214
        c(br#"((.*)a|(.*)b)z\1"#, 0x20, &[r#"Last code unit = 'z'"#, r#"Subject length lower bound = 3"#]), // 2:1216
        c(br#"((.*)a|(.*)b)z\2"#, 0x20, &[r#"Last code unit = 'z'"#, r#"Subject length lower bound = 2"#]), // 2:1218
        c(br#"((.*)a|(.*)b)z\3"#, 0x20, &[r#"Last code unit = 'z'"#, r#"Subject length lower bound = 2"#]), // 2:1220
        c(br#"((.*)a|^(.*)b)z\3"#, 0x20, &[r#"ANCHORED"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 2"#]), // 2:1222
        c(br#"(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)a"#, 0x20, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:1224
        c(br#"(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)a\31"#, 0x20, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1226
        c(br#"(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)|(.*)a\32"#, 0x20, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1228
        c(br#"(a)(bc)"#, 0x2000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:1230
        c(br#"(?P<one>a)(bc)"#, 0x2000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:1233
        c(br#"(a)(?P<named>bc)"#, 0x2000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:1236
        c(br#"(aaa(?C1)bbb|ab)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1238
        c(br#"ab(?P<one>cd)ef(?P<two>gh)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'h'"#, r#"Subject length lower bound = 8"#]), // 2:1245
        c(br#"(?P<Tes>)(?P<Test>)"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1251
        c(br#"(?P<Test>)(?P<Tes>)"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1253
        c(br#"(?P<Z>zz)(?P<A>aa)"#, 0x0, &[r#"First code unit = 'z'"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 4"#]), // 2:1255
        c(br#"\[((?P<elem>\d+)(,(?P>elem))*)\]"#, 0x0, &[r#"First code unit = '['"#, r#"Last code unit = ']'"#, r#"Subject length lower bound = 3"#]), // 2:1263
        c(br#"\[((?P<elem>\d+)(,(?P>elem))*)?\]"#, 0x0, &[r#"First code unit = '['"#, r#"Last code unit = ']'"#, r#"Subject length lower bound = 2"#]), // 2:1268
        c(br#"(a(b(?2)c))?"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1272
        c(br#"(a(b(?2)c))*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1274
        c(br#"(a(b(?2)c)){0,2}"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1276
        c(br#"((w\/|-|with)*(free|immediate)*.*?shipping\s*[!.-]*)"#, 0x8, &[r#"Last code unit = 'g' (caseless)"#, r#"Subject length lower bound = 8"#]), // 2:1284
        c(br#"((w\/|-|with)*(free|immediate)*.*?shipping\s*[!.-]*)"#, 0x8, &[r#"Last code unit = 'g' (caseless)"#, r#"Subject length lower bound = 8"#]), // 2:1287
        c(br#"a*.*b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:1290
        c(br#"(a|b)*.?c"#, 0x0, &[r#"Last code unit = 'c'"#, r#"Subject length lower bound = 1"#]), // 2:1292
        c(br#"abc(?C255)de(?C)f"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'f'"#, r#"Subject length lower bound = 6"#]), // 2:1294
        c(br#"abcde"#, 0x4, &[r#"First code unit = 'a'"#, r#"Last code unit = 'e'"#, r#"Subject length lower bound = 5"#]), // 2:1296
        c(br#"a*b"#, 0x4, &[r#"Starting code units: a b"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:1301
        c(br#"a*b"#, 0x4, &[r#"Starting code units: a b"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:1306
        c(br#"a+b"#, 0x4, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1311
        c(br#"(abc|def)x"#, 0x4, &[r#"Starting code units: a d"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 4"#]), // 2:1317
        c(br#"(abc|def)x"#, 0x4, &[r#"Starting code units: a d"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 4"#]), // 2:1323
        c(br#"(ab|cd){3,4}"#, 0x4, &[r#"Starting code units: a c"#, r#"Subject length lower bound = 6"#]), // 2:1329
        c(br#"([ab]{,}c|xy)"#, 0x4, &[r#"Starting code units: a b x"#, r#"Subject length lower bound = 2"#]), // 2:1334
        c(br#"([ab]{,}c|xy)"#, 0x4, &[r#"Starting code units: a b x"#, r#"Subject length lower bound = 2"#]), // 2:1338
        c(br#"([ab]{1,4}c|xy){4,5}?123"#, 0x4, &[r#"Starting code units: a b x"#, r#"Last code unit = '3'"#, r#"Subject length lower bound = 11"#]), // 2:1342
        c(br#"\b.*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1345
        c(br#"\b.*"#, 0x20, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1348
        c(br#"(?!.bcd).*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1351
        c(br#"abcde"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'e'"#, r#"Subject length lower bound = 5"#]), // 2:1354
        c(br#"^(0?[1-9]|[12][0-9]|3[01])/(0?[1-9]|1[012])/(20)?\d\d$"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Last code unit = '/'"#, r#"Subject length lower bound = 6"#]), // 2:1363
        c(br#"0{0,2}ABC"#, 0x0, &[r#"Starting code units: 0 A"#, r#"Last code unit = 'C'"#, r#"Subject length lower bound = 3"#]), // 2:1385
        c(br#"\d{3,}ABC"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Last code unit = 'C'"#, r#"Subject length lower bound = 6"#]), // 2:1387
        c(br#"\d*ABC"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A"#, r#"Last code unit = 'C'"#, r#"Subject length lower bound = 3"#]), // 2:1389
        c(br#"[abc]+DE"#, 0x0, &[r#"Starting code units: a b c"#, r#"Last code unit = 'E'"#, r#"Subject length lower bound = 3"#]), // 2:1391
        c(br#"[abc]?123"#, 0x0, &[r#"Starting code units: 1 a b c"#, r#"Last code unit = '3'"#, r#"Subject length lower bound = 3"#]), // 2:1393
        c(br#"^(?:\d){3,5}X"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Last code unit = 'X'"#, r#"Subject length lower bound = 4"#]), // 2:1401
        c(br#"<(\w+)/?>(.)*</(\1)>"#, 0x420, &[r#"First code unit = '<'"#, r#"Last code unit = '>'"#, r#"Subject length lower bound = 7"#]), // 2:1413
        c(br#"line\nbreak"#, 0x0, &[r#"First code unit = 'l'"#, r#"Last code unit = 'k'"#, r#"Subject length lower bound = 10"#]), // 2:1416
        c(br#"line\nbreak"#, 0x100, &[r#"First code unit = 'l'"#, r#"Last code unit = 'k'"#, r#"Subject length lower bound = 10"#]), // 2:1420
        c(br#"line\nbreak"#, 0x500, &[r#"First code unit = 'l'"#, r#"Last code unit = 'k'"#, r#"Subject length lower bound = 10"#]), // 2:1425
        c(br#"(?i)(?-i)AbCd"#, 0x0, &[r#"First code unit = 'A'"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 4"#]), // 2:1430
        c(br#"(?i:a)(?i:b)(?i:c)(?i:d)(?i:e)(?i:f)(?i:g)(?i:h)(?i:i)(?i:j)(k)(?i:l)A\1B"#, 0x0, &[r#"First code unit = 'a' (caseless)"#, r#"Last code unit = 'B'"#, r#"Subject length lower bound = 15"#]), // 2:1441
        c(br#"(?P<n0>a)(?P<n1>b)(?P<n2>c)(?P<n3>d)(?P<n4>e)(?P<n5>f)(?P<n6>g)(?P<n7>h)(?P<n8>i)(?P<n9>j)(?P<n10>k)(?P<n11>l)A\11B"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'B'"#, r#"Subject length lower bound = 15"#]), // 2:1444
        c(br#"(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)A\11B"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'B'"#, r#"Subject length lower bound = 15"#]), // 2:1447
        c(br#"(?P<name0>a)(?P<name1>a)(?P<name2>a)(?P<name3>a)(?P<name4>a)(?P<name5>a)(?P<name6>a)(?P<name7>a)(?P<name8>a)(?P<name9>a)(?P<name10>a)(?P<name11>a)(?P<name12>a)(?P<name13>a)(?P<name14>a)(?P<name15>a)(?P<name16>a)(?P<name17>a)(?P<name18>a)(?P<name19>a)(?P<name20>a)(?P<name21>a)(?P<name22>a)(?P<name23>a)(?P<name24>a)(?P<name25>a)(?P<name26>a)(?P<name27>a)(?P<name28>a)(?P<name29>a)(?P<name30>a)(?P<name31>a)(?P<name32>a)(?P<name33>a)(?P<name34>a)(?P<name35>a)(?P<name36>a)(?P<name37>a)(?P<name38>a)(?P<name39>a)(?P<name40>a)(?P<name41>a)(?P<name42>a)(?P<name43>a)(?P<name44>a)(?P<name45>a)(?P<name46>a)(?P<name47>a)(?P<name48>a)(?P<name49>a)(?P<name50>a)(?P<name51>a)(?P<name52>a)(?P<name53>a)(?P<name54>a)(?P<name55>a)(?P<name56>a)(?P<name57>a)(?P<name58>a)(?P<name59>a)(?P<name60>a)(?P<name61>a)(?P<name62>a)(?P<name63>a)(?P<name64>a)(?P<name65>a)(?P<name66>a)(?P<name67>a)(?P<name68>a)(?P<name69>a)(?P<name70>a)(?P<name71>a)(?P<name72>a)(?P<name73>a)(?P<name74>a)(?P<name75>a)(?P<name76>a)(?P<name77>a)(?P<name78>a)(?P<name79>a)(?P<name80>a)(?P<name81>a)(?P<name82>a)(?P<name83>a)(?P<name84>a)(?P<name85>a)(?P<name86>a)(?P<name87>a)(?P<name88>a)(?P<name89>a)(?P<name90>a)(?P<name91>a)(?P<name92>a)(?P<name93>a)(?P<name94>a)(?P<name95>a)(?P<name96>a)(?P<name97>a)(?P<name98>a)(?P<name99>a)(?P<name100>a)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 101"#]), // 2:1450
        c(br#"(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)(a)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 101"#]), // 2:1453
        c(br#"[^()]*(?:\((?R)\)[^()]*)*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1456
        c(br#"[^()]*(?:\((?>(?R))\)[^()]*)*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1461
        c(br#"[^()]*(?:\((?R)\))*[^()]*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1465
        c(br#"(?:\((?R)\))*[^()]*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1469
        c(br#"(?:\((?R)\))|[^()]*"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1474
        c(br#"\x{0000ff}"#, 0x0, &[r#"First code unit = \xff"#, r#"Subject length lower bound = 1"#]), // 2:1480
        c(br#"^((?P<A>a1)|(?P<A>a2)b)"#, 0x40, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:1484
        c(br#"(?|(?<a>)(?<b>)(?<a>)|(?<a>)(?<b>)(?<a>))"#, 0x40, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:1489
        c(br#"^(?P<A>a)(?P<A>b)"#, 0x40, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:1491
        c(br#"^(?P<A>a)(?P<A>b)|cd"#, 0x40, &[r#"Starting code units: a c"#, r#"Subject length lower bound = 2"#]), // 2:1494
        c(br#"^(?P<A>a)(?P<A>b)|cd(?P<A>ef)(?P<A>gh)"#, 0x40, &[r#"Starting code units: a c"#, r#"Subject length lower bound = 2"#]), // 2:1498
        c(br#"^((?P<A>a1)|(?P<A>a2)b)"#, 0x40, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:1501
        c(br#"^(?P<A>a)(?P<A>b)"#, 0x40, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:1506
        c(br#"^(?P<A>a)(?P<A>b)|cd"#, 0x40, &[r#"Starting code units: a c"#, r#"Subject length lower bound = 2"#]), // 2:1509
        c(br#"^(?P<A>a)(?P<A>b)|cd(?P<A>ef)(?P<A>gh)"#, 0x40, &[r#"Starting code units: a c"#, r#"Subject length lower bound = 2"#]), // 2:1513
        c(br#"(?J)^((?P<A>a1)|(?P<A>a2)b)"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:1516
        c(br#"^(?P<A>a) (?J:(?P<B>b)(?P<B>c)) (?P<C>d)"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 6"#]), // 2:1526
        c(br#"^(?P<A>a)?(?(A)a|b)"#, 0x0, &[r#"ANCHORED"#, r#"Subject length lower bound = 1"#]), // 2:1529
        c(br#"(?:(?(ZZ)a|b)(?P<ZZ>X))+"#, 0x0, &[r#"Last code unit = 'X'"#, r#"Subject length lower bound = 2"#]), // 2:1535
        c(br#"(?:(?(ZZ)a|b)(?(ZZ)a|b)(?P<ZZ>X))+"#, 0x0, &[r#"Last code unit = 'X'"#, r#"Subject length lower bound = 3"#]), // 2:1542
        c(br#"(?:(?(ZZ)a|\(b\))\\(?P<ZZ>X))+"#, 0x0, &[r#"Last code unit = 'X'"#, r#"Subject length lower bound = 3"#]), // 2:1545
        c(br#"(?:(?(A)(?P=A)a|b)(?P<A>X|Y))+"#, 0x0, &[r#"Subject length lower bound = 2"#]), // 2:1550
        c(br#"()()()()()()()()()(?:(?(A)(?P=A)a|b)(?P<A>X|Y))+"#, 0x0, &[r#"Subject length lower bound = 2"#]), // 2:1554
        c(br#"\s*,\s*"#, 0x0, &[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20 ,"#, r#"Last code unit = ','"#, r#"Subject length lower bound = 1"#]), // 2:1557
        c(br#"^abc"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:1561
        c(br#"^abc"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]).nl(3), // 2:1571
        c(br#"^abc"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]).nl(1), // 2:1577
        c(br#".*"#, 0x0, &[r#"May match empty string"#, r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 0"#]), // 2:1585
        c(br#".*"#, 0x0, &[r#"May match empty string"#, r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 0"#]).nl(1), // 2:1590
        c(br#".*"#, 0x0, &[r#"May match empty string"#, r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 0"#]).nl(3), // 2:1595
        c(br#"\w+(.)(.)?def"#, 0x20, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Last code unit = 'f'"#, r#"Subject length lower bound = 5"#]), // 2:1600
        c(br#"(?P<B>25[0-5]|2[0-4]\d|[01]?\d?\d)(?:\.(?P>B)){3}"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9"#, r#"Last code unit = '.'"#, r#"Subject length lower bound = 7"#]), // 2:1605
        c(b"()()()()()()()()()()()()()()()()()()()()\x0a ()()()()()()()()()()()()()()()()()()()()\x0a ()()()()()()()()()()()()()()()()()()()()\x0a ()()()()()()()()()()()()()()()()()()()()\x0a ()()()()()()()()()()()()()()()()()()()()\x0a (.(.))", 0x80, &[r#"Subject length lower bound = 2"#]), // 2:1607
        c(br#"(a*b|(?i:c*(?-i)d))"#, 0x0, &[r#"Starting code units: C a b c d"#, r#"Subject length lower bound = 1"#]), // 2:1615
        c(br#"()[ab]xyz"#, 0x0, &[r#"Starting code units: a b"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 4"#]), // 2:1617
        c(br#"(|)[ab]xyz"#, 0x0, &[r#"Starting code units: a b"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 4"#]), // 2:1619
        c(br#"(|c)[ab]xyz"#, 0x0, &[r#"Starting code units: a b c"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 4"#]), // 2:1621
        c(br#"(|c?)[ab]xyz"#, 0x0, &[r#"Starting code units: a b c"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 4"#]), // 2:1623
        c(br#"(d?|c?)[ab]xyz"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 4"#]), // 2:1625
        c(br#"(d?|c)[ab]xyz"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 4"#]), // 2:1627
        c(br#"^a*b\d"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: a b"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1629
        c(br#"^a*+b\d"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: a b"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1631
        c(br#"^a*?b\d"#, 0x0, &[r#"ANCHORED"#, r#"Starting code units: a b"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:1633
        c(br#"^a+A\d"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Last code unit = 'A'"#, r#"Subject length lower bound = 3"#]), // 2:1635
        c(br#"^a*A\d"#, 0x8, &[r#"ANCHORED"#, r#"First code unit = 'A' (caseless)"#, r#"Subject length lower bound = 2"#]), // 2:1640
        c(br#"(a*|b*)[cd]"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Subject length lower bound = 1"#]), // 2:1645
        c(br#"(a+|b*)[cd]"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Subject length lower bound = 1"#]), // 2:1647
        c(br#"(a*|b+)[cd]"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Subject length lower bound = 1"#]), // 2:1649
        c(br#"(a+|b+)[cd]"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 2"#]), // 2:1651
        c(b"((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((\x0a ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((\x0a (((\x0a a\x0a ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))\x0a ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))\x0a )))\x0a", 0x80, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:1653
        c(br#"(?P<abc>x)(?P<xyz>y)"#, 0x0, &[r#"First code unit = 'x'"#, r#"Last code unit = 'y'"#, r#"Subject length lower bound = 2"#]), // 2:1795
        c(br#"(?<abc>x)(?'xyz'y)"#, 0x0, &[r#"First code unit = 'x'"#, r#"Last code unit = 'y'"#, r#"Subject length lower bound = 2"#]), // 2:1798
        c(br#"^\W*(?:(?<one>(?<two>.)\W*(?&one)\W*\k<two>|)|(?<three>(?<four>.)\W*(?&three)\W*\k'four'|\W*.\W*))\W*$"#, 0x8, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:1866
        c(br#"(?=(\w+))\1:"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Last code unit = ':'"#, r#"Subject length lower bound = 2"#]), // 2:1874
        c(br#"(?=(?'abc'\w+))\k<abc>:"#, 0x0, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"Last code unit = ':'"#, r#"Subject length lower bound = 2"#]), // 2:1877
        c(br#"(?(DEFINE) abc) xyz"#, 0x80, &[r#"First code unit = 'x'"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 3"#]), // 2:1908
        c(br#"(?&abc)X(?<abc>P)"#, 0x0, &[r#"Last code unit = 'P'"#, r#"Subject length lower bound = 3"#]), // 2:2057
        c(br#"(?1)X(?<abc>P)"#, 0x0, &[r#"Last code unit = 'P'"#, r#"Subject length lower bound = 3"#]), // 2:2060
        c(br#"a\Rb"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]).bsr(2), // 2:2372
        c(br#"a\Rb"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:2380
        c(br#"a\R?b"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]).bsr(2), // 2:2387
        c(br#"a\R?b"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:2395
        c(br#"a\R{2,4}b"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 4"#]).bsr(2), // 2:2402
        c(br#"a\R{2,4}b"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 4"#]), // 2:2410
        c(br#"(*BSR_ANYCRLF)a\Rb"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:2419
        c(br#"(*BSR_UNICODE)a\Rb"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:2423
        c(br#"(*BSR_ANYCRLF)(*CRLF)a\Rb"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:2426
        c(br#"(*CRLF)(*BSR_UNICODE)a\Rb"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 2:2430
        c(br#"(*CRLF)(*BSR_ANYCRLF)(*CR)ab"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:2433
        c(br#"(abc|pqr|123){0}[xyz]"#, 0x0, &[r#"Starting code units: x y z"#, r#"Subject length lower bound = 1"#]), // 2:2570
        c(br#"(?(?=.*b)b|^)"#, 0x4, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:2572
        c(br#"(?(?=b).*b|^d)"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:2576
        c(br#"(?(?=.*b).*b|^d)"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:2578
        c(br#"(a|bc)\1"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 2"#]), // 2:2905
        c(br#"(a|bc)\1{2,3}"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 3"#]), // 2:2907
        c(br#"(a|bc)(?1)"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 2"#]), // 2:2909
        c(br#"(a|b\1)(a|b\1)"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 2"#]), // 2:2911
        c(br#"(a|b\1){2}"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 2"#]), // 2:2913
        c(br#"(a|bbbb\1)(a|bbbb\1)"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 2"#]), // 2:2915
        c(br#"(a|bbbb\1){2}"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 2"#]), // 2:2917
        c(br#"^From +([^ ]+) +[a-zA-Z][a-zA-Z][a-zA-Z] +[a-zA-Z][a-zA-Z][a-zA-Z] +[0-9]?[0-9] +[0-9][0-9]:[0-9][0-9]"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'F'"#, r#"Last code unit = ':'"#, r#"Subject length lower bound = 22"#]), // 2:2919
        c(br#"<tr([\w\W\s\d][^<>]{0,})><TD([\w\W\s\d][^<>]{0,})>([\d]{0,}\.)(.*)((<BR>([\w\W\s\d][^<>]{0,})|[\s]{0,}))<\/a><\/TD><TD([\w\W\s\d][^<>]{0,})>([\w\W\s\d][^<>]{0,})<\/TD><TD([\w\W\s\d][^<>]{0,})>([\w\W\s\d][^<>]{0,})<\/TD><\/TR>"#, 0x28, &[r#"First code unit = '<'"#, r#"Last code unit = '>'"#, r#"Subject length lower bound = 47"#]), // 2:2921
        c(br#"(?>.*/)foo"#, 0x0, &[r#"Last code unit = 'o'"#, r#"Subject length lower bound = 4"#]), // 2:2923
        c(br#"(?(?=[^a-z]+[a-z])  \d{2}-[a-z]{3}-\d{2}  |  \d{2}-\d{2}-\d{2} ) "#, 0x80, &[r#"Last code unit = '-'"#, r#"Subject length lower bound = 8"#]), // 2:2925
        c(br#"(?:(?:(?:(?:(?:(?:(?:(?:(?:(a|b|c))))))))))"#, 0x8, &[r#"Starting code units: A B C a b c"#, r#"Subject length lower bound = 1"#]), // 2:2927
        c(br#"(?:c|d)(?:)(?:aaaaaaaa(?:)(?:bbbbbbbb)(?:bbbbbbbb(?:))(?:bbbbbbbb(?:)(?:bbbbbbbb)))"#, 0x0, &[r#"Starting code units: c d"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 41"#]), // 2:2929
        c(b"<a[\\s]+href[\\s]*=[\\s]*          # find <a href=\x0a ([\\\"\\'])?                       # find single or double quote\x0a (?(1) (.*?)\\1 | ([^\\s]+))       # if quote found, match up to next matching\x0a                                 # quote, otherwise match up to next space\x0a", 0xa8, &[r#"First code unit = '<'"#, r#"Last code unit = '='"#, r#"Subject length lower bound = 9"#]), // 2:2931
        c(b"^(?!:)                       # colon disallowed at start\x0a  (?:                         # start of item\x0a    (?: [0-9a-f]{1,4} |       # 1-4 hex digits or\x0a    (?(1)0 | () ) )           # if null previously matched, fail; else null\x0a    :                         # followed by colon\x0a  ){1,7}                      # end item; 1-7 of them required\x0a  [0-9a-f]{1,4} $             # final hex number at end of string\x0a  (?(1)|.)                    # check that there was an empty component\x0a  ", 0x88, &[r#"ANCHORED"#, r#"Last code unit = ':'"#, r#"Subject length lower bound = 2"#]), // 2:2937
        c(br#"(?|(?<a>A)|(?<a>B))"#, 0x0, &[r#"Starting code units: A B"#, r#"Subject length lower bound = 1"#]), // 2:2947
        c(b"(?:a(?<quote> (?<apostrophe>')|(?<realquote>\")) |\x0a    b(?<quote> (?<apostrophe>')|(?<realquote>\")) )\x0a    (?('quote')[a-z]+|[0-9]+)", 0xc0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 3"#]), // 2:2953
        c(br#"^(?|(a)(b)(c)(?<D>d)|(?<D>e)) (?('D')X|Y)"#, 0xc0, &[r#"ANCHORED"#, r#"Starting code units: a e"#, r#"Subject length lower bound = 2"#]), // 2:2969
        c(br#"(?<A>a) (b)(c)  (?<A>d  (?(R&A)$ | (?4)) )"#, 0xc0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 4"#]), // 2:2976
        c(br#"(\3)(\1)(a)"#, 0x241, &[r#"Last code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:3006
        c(br#"(\3)(\1)(a)"#, 0x0, &[r#"Last code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:3009
        c(br#"i(?(DEFINE)(?<s>a))"#, 0x0, &[r#"First code unit = 'i'"#, r#"Subject length lower bound = 1"#]), // 2:3013
        c(br#"()i(?(1)a)"#, 0x0, &[r#"First code unit = 'i'"#, r#"Subject length lower bound = 1"#]), // 2:3016
        c(br#"(a)++1234"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = '4'"#, r#"Subject length lower bound = 5"#]), // 2:3261
        c(br#"([abc])++1234"#, 0x0, &[r#"Starting code units: a b c"#, r#"Last code unit = '4'"#, r#"Subject length lower bound = 5"#]), // 2:3263
        c(br#"(^ab)"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:3267
        c(br#"(^ab)++"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:3269
        c(br#"(^ab|^)+"#, 0x0, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:3271
        c(br#"(^ab|^)++"#, 0x0, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:3273
        c(br#"(?:^ab)"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:3275
        c(br#"(?:^ab)++"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:3277
        c(br#"(?:^ab|^)+"#, 0x0, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:3279
        c(br#"(?:^ab|^)++"#, 0x0, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:3281
        c(br#"(.*ab)"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:3283
        c(br#"(.*ab)++"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:3285
        c(br#"(.*ab|.*)+"#, 0x0, &[r#"May match empty string"#, r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 0"#]), // 2:3287
        c(br#"(.*ab|.*)++"#, 0x0, &[r#"May match empty string"#, r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 0"#]), // 2:3289
        c(br#"(?:.*ab)"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:3291
        c(br#"(?:.*ab)++"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:3293
        c(br#"(?:.*ab|.*)+"#, 0x0, &[r#"May match empty string"#, r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 0"#]), // 2:3295
        c(br#"(?:.*ab|.*)++"#, 0x0, &[r#"May match empty string"#, r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 0"#]), // 2:3297
        c(br#"(?=a)[bcd]"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:3299
        c(br#"((?=a))[bcd]"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:3301
        c(br#"((?=a))+[bcd]"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:3303
        c(br#"((?=a))++[bcd]"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:3305
        c(br#"(?=a+)[bcd]"#, 0x8, &[r#"First code unit = 'a' (caseless)"#, r#"Subject length lower bound = 1"#]), // 2:3307
        c(br#"(?=a+?)[bcd]"#, 0x8, &[r#"First code unit = 'a' (caseless)"#, r#"Subject length lower bound = 1"#]), // 2:3309
        c(br#"(?=a++)[bcd]"#, 0x8, &[r#"First code unit = 'a' (caseless)"#, r#"Subject length lower bound = 1"#]), // 2:3311
        c(br#"(?=a{3})[bcd]"#, 0x8, &[r#"First code unit = 'A' (caseless)"#, r#"Subject length lower bound = 1"#]), // 2:3313
        c(br#"(?(DEFINE)(a(?2)|b)(b(?1)|a))(?:(?1)|(?2))"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:3403
        c(br#"(a(?2)|b)(b(?1)|a)(?:(?1)|(?2))"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 3"#]), // 2:3405
        c(br#"(a(?2)|b)(b(?1)|a)(?1)(?2)"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 4"#]), // 2:3407
        c(br#"(abc)(?1)"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 6"#]), // 2:3409
        c(br#"\btype\b\W*?\btext\b\W*?\bjavascript\b"#, 0x0, &[r#"First code unit = 't'"#, r#"Last code unit = 't'"#, r#"Subject length lower bound = 18"#]), // 2:3455
        c(br#"\btype\b\W*?\btext\b\W*?\bjavascript\b|\burl\b\W*?\bshell:|<input\b.*?\btype\b\W*?\bimage\b|\bonkeyup\b\W*?\="#, 0x0, &[r#"Starting code units: < o t u"#, r#"Subject length lower bound = 8"#]), // 2:3457
        c(br#"a(*SKIP)c|b(*ACCEPT)|"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:3459
        c(br#"a(*SKIP)c|b(*ACCEPT)cd(*ACCEPT)|x"#, 0x0, &[r#"Starting code units: a b x"#, r#"Subject length lower bound = 1"#]), // 2:3462
        c(br#"(*ACCEPT)a"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:3471
        c(br#"z(*ACCEPT)a"#, 0x0, &[r#"First code unit = 'z'"#, r#"Subject length lower bound = 1"#]), // 2:3474
        c(br#"(?>.*?a)(?<=ba)"#, 0x0, &[r#"Last code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:3753
        c(br#"(?:.*?a)(?<=ba)"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:3755
        c(br#".*?a(*PRUNE)b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:3757
        c(br#".*?a(*PRUNE)b"#, 0x20, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:3759
        c(br#"^a(*PRUNE)b"#, 0x20, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:3761
        c(br#".*?a(*SKIP)b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:3763
        c(br#"(?>.*?a)b"#, 0x20, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:3765
        c(br#"(?>.*?a)b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:3767
        c(br#"(?>^a)b"#, 0x20, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 2"#]), // 2:3769
        c(br#"(?>.*?)(?<=(abcd)|(wxyz))"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:3771
        c(br#"(?>.*)(?<=(abcd)|(wxyz))"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:3773
        c(br#"(?>.*)foo"#, 0x0, &[r#"Last code unit = 'o'"#, r#"Subject length lower bound = 3"#]), // 2:3775
        c(br#"(?>.*?)foo"#, 0x0, &[r#"Last code unit = 'o'"#, r#"Subject length lower bound = 3"#]), // 2:3777
        c(br#"(?>^abc)"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:3779
        c(br#"(?>.*abc)"#, 0x400, &[r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:3781
        c(br#"(?:.*abc)"#, 0x400, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:3783
        c(br#"(?|(?<n>f)|(?<n>b))"#, 0x40, &[r#"Starting code units: b f"#, r#"Subject length lower bound = 1"#]), // 2:3874
        c(br#"(?<a>abc)(?<a>z)\k<a>()"#, 0x40, &[r#"First code unit = 'a'"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 5"#]), // 2:3876
        c(br#"[a-c]*d"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 1"#]), // 2:3967
        c(br#"[a-c]+d"#, 0x0, &[r#"Starting code units: a b c"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 2"#]), // 2:3969
        c(br#"[a-c]?d"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 1"#]), // 2:3971
        c(br#"[a-c]{4,6}d"#, 0x0, &[r#"Starting code units: a b c"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 5"#]), // 2:3973
        c(br#"[a-c]{0,6}d"#, 0x0, &[r#"Starting code units: a b c d"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 1"#]), // 2:3975
        c(br#"(?(VERSION>=10.0)yes|no)"#, 0x0, &[r#"Subject length lower bound = 2"#]), // 2:4155
        c(br#"(?(VERSION=8)yes){3}"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:4161
        c(br#"(?(VERSION=8)yes|no){3}"#, 0x0, &[r#"Subject length lower bound = 6"#]), // 2:4164
        c(br#"(?:(?<VERSION>abc)|xyz)(?(VERSION)yes|no)"#, 0x0, &[r#"Starting code units: a x"#, r#"Subject length lower bound = 5"#]), // 2:4169
        c(br#"abcd"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 4"#]), // 2:4187
        c(br#"abcd"#, 0x10000, &[]), // 2:4190
        c(br#"abcd"#, 0x0, &[]).optim(3), // 2:4192
        c(br#"abcd"#, 0x0, &[]).optim(0), // 2:4194
        c(br#"(|ab)*?d"#, 0x0, &[r#"Starting code units: a d"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 1"#]), // 2:4196
        c(br#"(|ab)*?d"#, 0x10000, &[]), // 2:4200
        c(br#"^abc"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:4465
        c(br#"^abc"#, 0x8000, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:4467
        c(br#"^abc"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]).optim(5), // 2:4469
        c(br#".*abc"#, 0x0, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:4472
        c(br#".*abc"#, 0x0, &[r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]).optim(5), // 2:4474
        c(br#".*abc"#, 0x0, &[]).optim(3), // 2:4476
        c(br#".*abc"#, 0x0, &[]).optim(0), // 2:4478
        c(br#".*abc"#, 0x8000, &[r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:4480
        c(br#".*\d"#, 0x4, &[r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 1"#]), // 2:4482
        c(br#".*\d"#, 0x8004, &[r#"Subject length lower bound = 1"#]), // 2:4486
        c(br#".*\d"#, 0x20, &[r#"ANCHORED"#, r#"Subject length lower bound = 1"#]), // 2:4490
        c(br#".*\d"#, 0x8020, &[r#"Subject length lower bound = 1"#]), // 2:4492
        c(br#"(*NO_DOTSTAR_ANCHOR)(?s).*\d"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:4494
        c(br#"((?2){73}(?2))((?1))"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:4654
        c(b"(?x:((?'a')) # comment (with parentheses) and | vertical\x0a(?-x:#not a comment (?'b')) # this is a comment ()\x0a(?'c')) # not a comment (?'d')", 0x0, &[r#"First code unit = '#'"#, r#"Last code unit = ' '"#, r#"Subject length lower bound = 32"#]), // 2:4686
        c(br#"(?|(?'a')(2)(?'b')|(?'a')(?'a')(3))"#, 0x40, &[r#"Starting code units: 2 3"#, r#"Subject length lower bound = 1"#]), // 2:4690
        c(br#"((?x)(?#))#(?'abc')"#, 0x0, &[r#"First code unit = '#'"#, r#"Subject length lower bound = 1"#]), // 2:4736
        c(br#"[[:\\](?'abc')[a:]"#, 0x0, &[r#"Starting code units: : [ \"#, r#"Subject length lower bound = 2"#]), // 2:4740
        c(br#"(?(?C{\Q})(?!(?'abc')))"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:4752
        c(br#"(?1){3918}(((((0(\k'R'))))(?J)(?'R'(?'R'\3){99})))"#, 0x0, &[r#"Last code unit = '0'"#, r#"Subject length lower bound = 65535"#]), // 2:4754
        c(br#"(?|(aaa)|(b))\g{1}"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 2:4756
        c(br#"(?|(aaa)|(b))(?1)"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 4"#]), // 2:4758
        c(br#"(?|(aaa)|(b))"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 2:4760
        c(br#"(?|(?'a'aaa)|(?'a'b))\k'a'"#, 0x0, &[r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 2:4762
        c(br#"(?|(?'a'aaa)|(?'a'b))(?'a'cccc)\k'a'"#, 0x40, &[r#"Starting code units: a b"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 5"#]), // 2:4764
        c(br#"^(o(\1{72}{\"{\\{00000059079}\d*){74}}){19}"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'o'"#, r#"Last code unit = '}'"#, r#"Subject length lower bound = 65535"#]), // 2:5045
        c(br#"(?<!a{65535})x"#, 0x0, &[r#"First code unit = 'x'"#, r#"Subject length lower bound = 1"#]), // 2:5056
        c(b"(.*)\x0a((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\x0a((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\x0a((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))", 0x80, &[r#"May match empty string"#, r#"First code unit at start or follows newline"#, r#"Subject length lower bound = 0"#]), // 2:5083
        c(b"(?<=a()\x0a((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\x0a((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\x0a((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\x0aa)", 0x80, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:5088
        c(b"(?|()|())(.*)\x0a((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\x0a((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\x0a((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))", 0x80, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:5094
        c(br#"()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()()"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:5108
        c(br#"(A{65000})\1{65000}"#, 0x0, &[r#"First code unit = 'A'"#, r#"Last code unit = 'A'"#, r#"Subject length lower bound = 65535"#]), // 2:5112
        c(br#"(?|()+|(a)+)"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:5116
        c(br#"(?|(a)+|()+)"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:5118
        c(br#"(?|()|(a))"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:5120
        c(br#"(?|(a)|())"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:5122
        c(br#"(?=.*[A-Z])"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:5323
        c(br#"()X|((((((((()))))))((((())))))\2())((((((\2\2)))\2)(\22((((\2\2)2))\2)))(2\ZZZ)+:)Z^|91ZiZZnter(ZZ |91Z(ZZ ZZ(\r2Z( or#(\Z2(Z\Z(\2\2)2))\2Z)Z(\22Z((\Z2(Z\Z(\2\2)2))\2Z+:)Z|91Z(ZZ ZZ(\r2Z( or#(\Z2(Z\Z((Z*(\2(Z\':))\0)i|||||||||||||||loZ\2\2)2))\2Z)Z(\22Z((\Z2(Z\Z(\2\2)2))\2Z)))int \)\0nte!rnal errpr\2\\21r(2\ZZZ)+:)Z!|91Z(ZZ ZZ(\r2Z( or#(\Z2(Z\Z(\2\2)2))\2Z)Z(\22Z((\Z2(Z\Z(\2\2)2))\2Z)))int \)\0(2\ZZZ)+:)Z^|91ZiZZnter(ZZ |91Z(ZZ ZZ(\r2Z( or#(\Z2(Z\Z(\2\2)2))\2Z)Z(\22Z((\Z2(Z\Z(\2\2)2))\2Z)))int \)\0(2\ZZZ)+:)Z^)))int \)\0(2\ZZZ)+:)Z^|91ZiZZnter(ZZernZal ZZ(\r2Z( or#(\Z2(Z\Z(\2\2)2))\2Z)Z(\22Z((\Z2(Z\Z(\2\2)2))\2Z)))int \))\ZZ(\r2Z( or#(\Z2(Z\Z(\2\2)2))\2Z)Z(\22Z((\Z2(Z\Z(\2\2)))\2))))((((((\2\2))))))"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 2:5373
        c(b"\xc1\\x00\\x00\\x00\x17\x9a(\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\2*\\x00k\\d+\\x00\xe2\x80\x8e\\x00\\x00\\x00\\x00\\x00\\2*\\x00\\x00\\1*.){36}int^\\x00\\x00\x08\xff\xff\\x00\x9a(\\1{50779}?)J\\w2", 0x0, &[r#"First code unit = \xc1"#, r#"Last code unit = '2'"#, r#"Subject length lower bound = 65535"#]), // 2:5400
        c(br#"(a)(b)\2\1\1\1\1"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 7"#]), // 2:5402
        c(br#"(?<a>a)(?<b>b)\g{b}\g{a}\g{a}\g{a}\g{a}(?<a>xx)(?<b>zz)"#, 0x40, &[r#"First code unit = 'a'"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 11"#]), // 2:5404
        c(br#"(?(DEFINE)(a))^bc"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:5492
        c(br#"(a){0}.*bc"#, 0x20, &[r#"ANCHORED"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 2"#]), // 2:5494
        c(br#"(?(VERSION>=999)yes)^bc"#, 0x0, &[r#"ANCHORED"#, r#"Subject length lower bound = 2"#]), // 2:5499
        c(br#"(?(VERSION>=999)yes|no)^bc"#, 0x0, &[r#"Last code unit = 'c'"#, r#"Subject length lower bound = 4"#]), // 2:5503
        c(br#"(*LIMIT_HEAP=0)xxx"#, 0x0, &[r#"First code unit = 'x'"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 3"#]), // 2:5505
        c(br#"[a b c]"#, 0x1000000, &[r#"Starting code units: a b c"#, r#"Subject length lower bound = 1"#]), // 2:5707
        c(br#"[a b c]"#, 0x1000080, &[r#"Starting code units: a b c"#, r#"Subject length lower bound = 1"#]), // 2:5709
        c(br#"\N{\c"#, 0x0, &[r#"First code unit = 'N'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]).x(0x2), // 2:5728
        c(br#"cat|dog"#, 0x0, &[r#"Starting code units: c d"#, r#"Subject length lower bound = 3"#]).x(0x4), // 2:5783
        c(br#"(cat)|dog"#, 0x2000000, &[r#"ANCHORED"#, r#"First code unit = '('"#, r#"Subject length lower bound = 9"#]).x(0x8), // 2:5790
        c(br#"(cat)|dog"#, 0x2000000, &[r#"First code unit = '('"#, r#"Last code unit = 'g'"#, r#"Subject length lower bound = 9"#]).optim(6), // 2:5799
        c(br#"(cat)|dog"#, 0x2000000, &[r#"First code unit = '('"#, r#"Last code unit = 'g'"#, r#"Subject length lower bound = 9"#]).optim(5), // 2:5804
        c(br#"(cat)|dog"#, 0x2000000, &[]).optim(0), // 2:5809
        c(br#"(?<=(a))\1?b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5852
        c(br#"(?=(a))\1?b"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:5856
        c(br#"(?(?=^))b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5919
        c(br#"(?(?=^)|)b"#, 0x0, &[r#"First code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5922
        c(br#"(?(?=^)|^)b"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5925
        c(br#"(?(1)^|^())"#, 0x0, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Subject length lower bound = 0"#]), // 2:5930
        c(br#"(?(1)^())b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5932
        c(br#"(?(1)^())+b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5934
        c(br#"(?(1)^()|^)+b"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5937
        c(br#"(?(1)^()|^)*b"#, 0x0, &[r#"First code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5942
        c(br#"(?(1)^())+b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5947
        c(br#"(?(1)^a()|^a)+b"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 2:5950
        c(br#"(?(1)^|^(a))+b"#, 0x0, &[r#"ANCHORED"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5955
        c(br#"(?(1)^a()|^a)*b"#, 0x0, &[r#"Last code unit = 'b'"#, r#"Subject length lower bound = 1"#]), // 2:5960
        c(br#"(*:XX)^abc"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:6061
        c(br#"(*COMMIT:XX)^abc"#, 0x0, &[r#"ANCHORED"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 3"#]), // 2:6063
        c(br#"(*ACCEPT:XX)^abc"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:6065
        c(br#"(?=abc)"#, 0x0, &[r#"May match empty string"#, r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 2"#]), // 2:6095
        c(br#"(?|(X)|(XY))\1abc"#, 0x0, &[r#"First code unit = 'X'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 4"#]), // 2:6097
        c(br#"(?|(a)|(bcde))(c)\2"#, 0x0, &[r#"Starting code units: a b"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:6099
        c(br#"(?|(a)|(bcde))(c)\1"#, 0x0, &[r#"Starting code units: a b"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 2"#]), // 2:6101
        c(br#"(?|(?'A'a)|(?'A'bcde))(?'B'c)\k'B'(?'A')"#, 0x40, &[r#"Starting code units: a b"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:6103
        c(br#"(?|(?'A'a)|(?'A'bcde))(?'B'c)\k'A'(?'A')"#, 0x40, &[r#"Starting code units: a b"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 2"#]), // 2:6105
        c(br#"((a|)+)+Z"#, 0x0, &[r#"Starting code units: Z a"#, r#"Last code unit = 'Z'"#, r#"Subject length lower bound = 1"#]), // 2:6107
        c(br#"((?=a))[abcd]"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:6109
        c(br#"A(?:(*ACCEPT))?B"#, 0x0, &[r#"First code unit = 'A'"#, r#"Subject length lower bound = 1"#]), // 2:6111
        c(br#"(?<=(?<=a)b)c.*"#, 0x0, &[r#"First code unit = 'c'"#, r#"Subject length lower bound = 1"#]), // 2:6117
        c(br#"(?<=ab)c.*"#, 0x0, &[r#"First code unit = 'c'"#, r#"Subject length lower bound = 1"#]), // 2:6122
        c(br#"(?<=a(?<=a|a)c)"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:6127
        c(br#"(?<=a(?<=a|ba)c)"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:6129
        c(br#"(?<=(?<=a)b)(?<!abcd)"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:6131
        c(br#"(?<=(?<=a)b)(?<!abcd)(?<=(?<=a)bcde)"#, 0x0, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 2:6133
        c(br#"(*napla:^x|^y)"#, 0x0, &[r#"May match empty string"#, r#"ANCHORED"#, r#"Starting code units: x y"#, r#"Subject length lower bound = 1"#]), // 2:6189
        c(br#"(*napla:abc|abd)"#, 0x0, &[r#"May match empty string"#, r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:6191
        c(br#"\A\s*(a|(?:[^`]{28500}){4})"#, 0x0, &[r#"ANCHORED"#, r#"Subject length lower bound = 1"#]), // 2:6248
        c(br#"\A\s*((?:[^`]{28500}){4})"#, 0x0, &[r#"ANCHORED"#, r#"Subject length lower bound = 65535"#]), // 2:6251
        c(br#"\A\s*((?:[^`]{28500}){4}|a)"#, 0x0, &[r#"ANCHORED"#, r#"Subject length lower bound = 1"#]), // 2:6253
        c(br#"[cc]abcd"#, 0x0, &[r#"First code unit = 'c'"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 5"#]), // 2:6270
        c(br#"[Cc]abcd"#, 0x0, &[r#"First code unit = 'C' (caseless)"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 5"#]), // 2:6272
        c(br#"[c]abcd"#, 0x0, &[r#"First code unit = 'c'"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 5"#]), // 2:6274
        c(br#"(?:c|C)abcd"#, 0x0, &[r#"First code unit = 'C' (caseless)"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 5"#]), // 2:6276
        c(br#"(a)?a"#, 0x0, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 2:6278
        c(br#"[Aa]{2}"#, 0x0, &[r#"First code unit = 'A' (caseless)"#, r#"Last code unit = 'A' (caseless)"#, r#"Subject length lower bound = 2"#]), // 2:6475
        c(br#"A{2}"#, 0x8, &[r#"First code unit = 'A' (caseless)"#, r#"Last code unit = 'A' (caseless)"#, r#"Subject length lower bound = 2"#]), // 2:6478
        c(br#"[Aa]{2,3}"#, 0x0, &[r#"First code unit = 'A' (caseless)"#, r#"Last code unit = 'A' (caseless)"#, r#"Subject length lower bound = 2"#]), // 2:6481
        c(br#"a?(?=b(*COMMIT)c|)d"#, 0x0, &[r#"Starting code units: a d"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 1"#]), // 2:6608
        c(br#"(?=b(*COMMIT)c|)d"#, 0x0, &[r#"First code unit = 'd'"#, r#"Subject length lower bound = 1"#]), // 2:6611
        c(br#"a?(?=b(*COMMIT)c|)d"#, 0x10000, &[]), // 2:6614
        c(br#"(?=b(*COMMIT)c|)d"#, 0x10000, &[]), // 2:6617
        c(br#"a?(?=bc|)d"#, 0x4, &[r#"Starting code units: a d"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 1"#]), // 2:6620
        c(br#"a?(?=bc|)\bd"#, 0x0, &[r#"Starting code units: a d"#, r#"Last code unit = 'd'"#, r#"Subject length lower bound = 1"#]), // 2:6623
        c(br#"abc"#, 0x0, &[]).optim(0), // 2:6931
        c(br#"abc"#, 0x0, &[]).optim(1), // 2:6933
        c(br#"abc"#, 0x0, &[]).optim(3), // 2:6935
        c(br#"abc"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]).optim(4), // 2:6937
        c(br#"abc"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:6939
        c(br#"abc"#, 0x4000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:6944
        c(br#"abc"#, 0x8000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'c'"#, r#"Subject length lower bound = 3"#]), // 2:6946
        c(br#"abc"#, 0x10000, &[]), // 2:6948
    ];
    check("testoutput2", cases);
}

/// The `/I` blocks of `testinput5` (UTF and UCP).
#[test]
fn testoutput5() {
    #[rustfmt::skip]
    let cases = vec![
        c(br#"\65535"#, 0x90000, &[]), // 5:80
        c(br#"\65536"#, 0x90000, &[]), // 5:82
        c(br#"\x{0041}\x{2262}\x{0391}\x{002e}"#, 0x80000, &[r#"First code unit = 'A'"#, r#"Last code unit = '.'"#, r#"Subject length lower bound = 4"#]), // 5:115
        c(br#".{3,5}X"#, 0x80000, &[r#"Last code unit = 'X'"#, r#"Subject length lower bound = 4"#]), // 5:118
        c(br#".{3,5}?"#, 0x80000, &[r#"Subject length lower bound = 3"#]), // 5:121
        c(br#"^[ab]"#, 0x80000, &[r#"ANCHORED"#, r#"Starting code units: a b"#, r#"Subject length lower bound = 1"#]), // 5:124
        c(br#"\x{100}*"#, 0x80000, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 5:141
        c(br#"a\x{100}*"#, 0x80000, &[r#"First code unit = 'a'"#, r#"Subject length lower bound = 1"#]), // 5:143
        c(br#"ab\x{100}*"#, 0x80000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 5:145
        c(br#"[\xFF]"#, 0x0, &[r#"First code unit = \xff"#, r#"Subject length lower bound = 1"#]), // 5:156
        c(br#"[^\xFF]"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 5:159
        c(br#"[^\x{100}]abc(xyz(?1))"#, 0x80000, &[r#"Last code unit = 'z'"#, r#"Subject length lower bound = 7"#]), // 5:177
        c(br#"(\x{100}(b(?2)c))?"#, 0x80000, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 5:179
        c(br#"(\x{100}(b(?2)c)){0,2}"#, 0x80000, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 5:181
        c(br#"(\x{100}(b(?1)c))?"#, 0x80000, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 5:183
        c(br#"(\x{100}(b(?1)c)){0,2}"#, 0x80000, &[r#"May match empty string"#, r#"Subject length lower bound = 0"#]), // 5:185
        c(b"^\\\xe1\x88\xb4", 0x90000, &[r#"ANCHORED"#]), // 5:197
        c(br#"a\Rb"#, 0x80000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]).bsr(2), // 5:304
        c(br#"a\Rb"#, 0x80000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 5:312
        c(br#"a\R?b"#, 0x80000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]).bsr(2), // 5:319
        c(br#"a\R?b"#, 0x80000, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 2"#]), // 5:327
        c(br#"[^\x{1234}]+"#, 0x80008, &[r#"Subject length lower bound = 1"#]), // 5:678
        c(br#"[^\x{1234}]+?"#, 0x80008, &[r#"Subject length lower bound = 1"#]), // 5:680
        c(br#"[^\x{1234}]++"#, 0x80008, &[r#"Subject length lower bound = 1"#]), // 5:682
        c(br#"[^\x{1234}]{2}"#, 0x80008, &[r#"Subject length lower bound = 2"#]), // 5:684
        c(br#"(?<=\x{1234}\x{1234})\bxy"#, 0x80000, &[r#"First code unit = 'x'"#, r#"Last code unit = 'y'"#, r#"Subject length lower bound = 2"#]), // 5:811
        c(br#"[\p{L}]"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 5:839
        c(br#"[\p{^L}]"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 5:841
        c(br#"[\P{L}]"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 5:843
        c(br#"[\P{^L}]"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 5:845
        c(br#"[abc\p{L}\x{0660}]"#, 0x80000, &[r#"Subject length lower bound = 1"#]), // 5:847
        c(br#"[\p{Nd}]"#, 0x80000, &[r#"Subject length lower bound = 1"#]), // 5:849
        c(br#"[\p{Nd}+-]+"#, 0x80000, &[r#"Subject length lower bound = 1"#]), // 5:852
        c(br#"A\x{3a3}B"#, 0x80008, &[r#"First code unit = 'A' (caseless)"#, r#"Last code unit = 'B' (caseless)"#, r#"Subject length lower bound = 3"#]), // 5:1426
        c(br#"^s?c"#, 0x80408, &[r#"First code unit at start or follows newline"#, r#"Last code unit = 'c' (caseless)"#, r#"Subject length lower bound = 1"#]), // 5:1626
        c(b"(?'\xf0\x91\xa0\x85ABC'...)", 0x80000, &[r#"Subject length lower bound = 3"#]), // 5:2147
        c(br#"\p{Any}*xyz"#, 0x0, &[r#"ANCHORED"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 3"#]), // 5:2160
    ];
    check("testoutput5", cases);
}

/// The `/I` blocks of `testinput10` (UTF-8 specific).
#[test]
fn testoutput10() {
    #[rustfmt::skip]
    let cases = vec![
        c(br#"\x{100}"#, 0x80000, &[r#"First code unit = \xc4"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]), // 10:147
        c(br#"\x{1000}"#, 0x80000, &[r#"First code unit = \xe1"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]), // 10:149
        c(br#"\x{10000}"#, 0x80000, &[r#"First code unit = \xf0"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]), // 10:151
        c(br#"\x{100000}"#, 0x80000, &[r#"First code unit = \xf4"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]), // 10:153
        c(br#"\x{10ffff}"#, 0x80000, &[r#"First code unit = \xf4"#, r#"Last code unit = \xbf"#, r#"Subject length lower bound = 1"#]), // 10:155
        c(br#"[\x{ff}]"#, 0x80000, &[r#"First code unit = \xc3"#, r#"Last code unit = \xbf"#, r#"Subject length lower bound = 1"#]), // 10:157
        c(br#"[\x{100}]"#, 0x80000, &[r#"First code unit = \xc4"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]), // 10:159
        c(br#"\x80"#, 0x80000, &[r#"First code unit = \xc2"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]), // 10:161
        c(br#"\xff"#, 0x80000, &[r#"First code unit = \xc3"#, r#"Last code unit = \xbf"#, r#"Subject length lower bound = 1"#]), // 10:163
        c(br#"\x{D55c}\x{ad6d}\x{C5B4}"#, 0x80000, &[r#"First code unit = \xed"#, r#"Last code unit = \xb4"#, r#"Subject length lower bound = 3"#]), // 10:165
        c(br#"\x{65e5}\x{672c}\x{8a9e}"#, 0x80000, &[r#"First code unit = \xe6"#, r#"Last code unit = \x9e"#, r#"Subject length lower bound = 3"#]), // 10:168
        c(br#"\x{80}"#, 0x80000, &[r#"First code unit = \xc2"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]), // 10:171
        c(br#"\x{084}"#, 0x80000, &[r#"First code unit = \xc2"#, r#"Last code unit = \x84"#, r#"Subject length lower bound = 1"#]), // 10:173
        c(br#"\x{104}"#, 0x80000, &[r#"First code unit = \xc4"#, r#"Last code unit = \x84"#, r#"Subject length lower bound = 1"#]), // 10:175
        c(br#"\x{861}"#, 0x80000, &[r#"First code unit = \xe0"#, r#"Last code unit = \xa1"#, r#"Subject length lower bound = 1"#]), // 10:177
        c(br#"\x{212ab}"#, 0x80000, &[r#"First code unit = \xf0"#, r#"Last code unit = \xab"#, r#"Subject length lower bound = 1"#]), // 10:179
        c(br#"[^ab\xC0-\xF0]"#, 0x80000, &[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y"#, r#"  Z [ \ ] ^ _ ` c d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f"#, r#"  \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf \xd0"#, r#"  \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde \xdf"#, r#"  \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed \xee"#, r#"  \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd"#, r#"  \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 10:181
        c(br#"(\x{100}+|x)"#, 0x80000, &[r#"Starting code units: x \xc4"#, r#"Subject length lower bound = 1"#]), // 10:190
        c(br#"(\x{100}*a|x)"#, 0x80000, &[r#"Starting code units: a x \xc4"#, r#"Subject length lower bound = 1"#]), // 10:192
        c(br#"(\x{100}{0,2}a|x)"#, 0x80000, &[r#"Starting code units: a x \xc4"#, r#"Subject length lower bound = 1"#]), // 10:194
        c(br#"(\x{100}{1,2}a|x)"#, 0x80000, &[r#"Starting code units: x \xc4"#, r#"Subject length lower bound = 1"#]), // 10:196
        c(br#"\x{100}"#, 0x80000, &[r#"First code unit = \xc4"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]), // 10:198
        c(br#"a\x{100}\x{101}*"#, 0x80000, &[r#"First code unit = 'a'"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 2"#]), // 10:200
        c(br#"a\x{100}\x{101}+"#, 0x80000, &[r#"First code unit = 'a'"#, r#"Last code unit = \x81"#, r#"Subject length lower bound = 3"#]), // 10:202
        c(br#"[^\x{c4}]"#, 0x0, &[r#"Subject length lower bound = 1"#]), // 10:204
        c(br#"[\x{100}]"#, 0x80000, &[r#"First code unit = \xc4"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]), // 10:206
        c(br#"[\xff]"#, 0x80000, &[r#"First code unit = \xc3"#, r#"Last code unit = \xbf"#, r#"Subject length lower bound = 1"#]), // 10:211
        c(br#"[^\xff]"#, 0x80000, &[r#"Subject length lower bound = 1"#]), // 10:214
        c(br#"\x{100}abc(xyz(?1))"#, 0x80000, &[r#"First code unit = \xc4"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 7"#]), // 10:216
        c(br#"\777"#, 0x80000, &[r#"First code unit = \xc7"#, r#"Last code unit = \xbf"#, r#"Subject length lower bound = 1"#]), // 10:218
        c(br#"\x{100}+\x{200}"#, 0x80000, &[r#"First code unit = \xc4"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 2"#]), // 10:222
        c(br#"\x{100}+X"#, 0x80000, &[r#"First code unit = \xc4"#, r#"Last code unit = 'X'"#, r#"Subject length lower bound = 2"#]), // 10:224
        c(br#"(*CRLF)(*UTF)(*BSR_UNICODE)a\Rb"#, 0x0, &[r#"First code unit = 'a'"#, r#"Last code unit = 'b'"#, r#"Subject length lower bound = 3"#]), // 10:249
        c(br#"\h"#, 0x80000, &[r#"Starting code units: \x09 \x20 \xc2 \xe1 \xe2 \xe3"#, r#"Subject length lower bound = 1"#]), // 10:251
        c(br#"\v"#, 0x80000, &[r#"Starting code units: \x0a \x0b \x0c \x0d \xc2 \xe2"#, r#"Subject length lower bound = 1"#]), // 10:262
        c(br#"\h*A"#, 0x80000, &[r#"Starting code units: \x09 \x20 A \xc2 \xe1 \xe2 \xe3"#, r#"Last code unit = 'A'"#, r#"Subject length lower bound = 1"#]), // 10:270
        c(br#"\v+A"#, 0x80000, &[r#"Starting code units: \x0a \x0b \x0c \x0d \xc2 \xe2"#, r#"Last code unit = 'A'"#, r#"Subject length lower bound = 2"#]), // 10:273
        c(br#"\s?xxx\s"#, 0x80000, &[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20 x"#, r#"Last code unit = 'x'"#, r#"Subject length lower bound = 4"#]), // 10:275
        c(br#"\x{1234}+"#, 0x80008, &[r#"Starting code units: \xe1"#, r#"Subject length lower bound = 1"#]), // 10:296
        c(br#"\x{1234}+?"#, 0x80008, &[r#"Starting code units: \xe1"#, r#"Subject length lower bound = 1"#]), // 10:298
        c(br#"\x{1234}++"#, 0x80008, &[r#"Starting code units: \xe1"#, r#"Subject length lower bound = 1"#]), // 10:300
        c(br#"\x{1234}{2}"#, 0x80008, &[r#"Starting code units: \xe1"#, r#"Subject length lower bound = 2"#]), // 10:302
        c(br#"[^\x{c4}]"#, 0x80000, &[r#"Subject length lower bound = 1"#]), // 10:304
        c(br#"X+\x{200}"#, 0x80000, &[r#"First code unit = 'X'"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 2"#]), // 10:306
        c(br#"\R"#, 0x80000, &[r#"Starting code units: \x0a \x0b \x0c \x0d \xc2 \xe2"#, r#"Subject length lower bound = 1"#]), // 10:308
        c(br#"\777"#, 0x80000, &[r#"First code unit = \xc7"#, r#"Last code unit = \xbf"#, r#"Subject length lower bound = 1"#]), // 10:310
        c(br#"A\x{391}\x{10427}\x{ff3a}\x{1fb0}"#, 0x80008, &[r#"First code unit = 'A' (caseless)"#, r#"Subject length lower bound = 5"#]), // 10:360
        c(br#"A\x{391}\x{10427}\x{ff3a}\x{1fb0}"#, 0x80000, &[r#"First code unit = 'A'"#, r#"Last code unit = \xb0"#, r#"Subject length lower bound = 5"#]), // 10:362
        c(br#"AB\x{1fb0}"#, 0x80000, &[r#"First code unit = 'A'"#, r#"Last code unit = \xb0"#, r#"Subject length lower bound = 3"#]), // 10:364
        c(br#"AB\x{1fb0}"#, 0x80008, &[r#"First code unit = 'A' (caseless)"#, r#"Last code unit = 'B' (caseless)"#, r#"Subject length lower bound = 3"#]), // 10:366
        c(br#"\x{401}\x{420}\x{421}\x{422}\x{423}\x{424}\x{425}\x{426}\x{427}\x{428}\x{429}\x{42a}\x{42b}\x{42c}\x{42d}\x{42e}\x{42f}"#, 0x80008, &[r#"Starting code units: \xd0 \xd1"#, r#"Subject length lower bound = 17"#]), // 10:368
        c(br#"\h"#, 0x0, &[r#"Starting code units: \x09 \x20 \xa0"#, r#"Subject length lower bound = 1"#]), // 10:376
        c(br#"\v"#, 0x0, &[r#"Starting code units: \x0a \x0b \x0c \x0d \x85"#, r#"Subject length lower bound = 1"#]), // 10:378
        c(br#"\R"#, 0x0, &[r#"Starting code units: \x0a \x0b \x0c \x0d \x85"#, r#"Subject length lower bound = 1"#]), // 10:380
        c(br#"\x{212a}+"#, 0x80008, &[r#"Starting code units: K k \xe2"#, r#"Subject length lower bound = 1"#]), // 10:384
        c(br#"s+"#, 0x80008, &[r#"Starting code units: S s \xc5"#, r#"Subject length lower bound = 1"#]), // 10:387
        c(br#"\x{100}*A"#, 0x80000, &[r#"Starting code units: A \xc4"#, r#"Last code unit = 'A'"#, r#"Subject length lower bound = 1"#]), // 10:390
        c(br#"\x{100}*\d(?R)"#, 0x80000, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 \xc4"#, r#"Subject length lower bound = 1"#]), // 10:393
        c(br#"[Z\x{100}]"#, 0x80000, &[r#"Starting code units: Z \xc4"#, r#"Subject length lower bound = 1"#]), // 10:395
        c(br#"[z-\x{100}]"#, 0x80000, &[r#"Starting code units: z { | } ~ \x7f \xc2 \xc3 \xc4"#, r#"Subject length lower bound = 1"#]), // 10:400
        c(b"[z\\Qa-d]\xc4\x80\\E]", 0x80000, &[r#"Starting code units: - ] a d z \xc4"#, r#"Subject length lower bound = 1"#]), // 10:402
        c(br#"[ab\x{100}]abc(xyz(?1))"#, 0x80000, &[r#"Starting code units: a b \xc4"#, r#"Last code unit = 'z'"#, r#"Subject length lower bound = 7"#]), // 10:406
        c(br#"\x{100}*\s"#, 0x80000, &[r#"Starting code units: \x09 \x0a \x0b \x0c \x0d \x20 \xc4"#, r#"Subject length lower bound = 1"#]), // 10:408
        c(br#"\x{100}*\d"#, 0x80000, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 \xc4"#, r#"Subject length lower bound = 1"#]), // 10:410
        c(br#"\x{100}*\w"#, 0x80000, &[r#"Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P"#, r#"  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z"#, r#"  \xc4"#, r#"Subject length lower bound = 1"#]), // 10:412
        c(br#"\x{100}*\D"#, 0x80000, &[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^ _ ` a b c"#, r#"  d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f \xc0 \xc1 \xc2"#, r#"  \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1"#, r#"  \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0"#, r#"  \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed \xee \xef"#, r#"  \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe"#, r#"  \xff"#, r#"Subject length lower bound = 1"#]), // 10:414
        c(br#"\x{100}*\S"#, 0x80000, &[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x0e \x0f"#, r#"  \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19 \x1a \x1b \x1c \x1d \x1e"#, r#"  \x1f ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4 5 6 7 8 9 : ; < = > ? @ A B C"#, r#"  D E F G H I J K L M N O P Q R S T U V W X Y Z [ \ ] ^ _ ` a b c d e f g h"#, r#"  i j k l m n o p q r s t u v w x y z { | } ~ \x7f \xc0 \xc1 \xc2 \xc3 \xc4"#, r#"  \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3"#, r#"  \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2"#, r#"  \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1"#, r#"  \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 10:416
        c(br#"\x{100}*\W"#, 0x80000, &[r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / : ; < = >"#, r#"  ? @ [ \ ] ^ ` { | } ~ \x7f \xc0 \xc1 \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9"#, r#"  \xca \xcb \xcc \xcd \xce \xcf \xd0 \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8"#, r#"  \xd9 \xda \xdb \xdc \xdd \xde \xdf \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7"#, r#"  \xe8 \xe9 \xea \xeb \xec \xed \xee \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6"#, r#"  \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 10:418
        c(br#"[\x{105}-\x{109}]"#, 0x80008, &[r#"Starting code units: \xc4"#, r#"Subject length lower bound = 1"#]), // 10:420
        c(br#"[z-\x{100}]"#, 0x80008, &[r#"Starting code units: Z z { | } ~ \x7f \xc2 \xc3 \xc4 \xc5 \xce \xe1 \xe2"#, r#"Subject length lower bound = 1"#]), // 10:428
        c(br#"[z-\x{100}]"#, 0x80008, &[r#"Starting code units: Z z { | } ~ \x7f \xc2 \xc3 \xc4 \xc5 \xce \xe1 \xe2"#, r#"Subject length lower bound = 1"#]), // 10:443
        c(br#"\x{3a3}B"#, 0x80008, &[r#"Starting code units: \xce \xcf"#, r#"Last code unit = 'B' (caseless)"#, r#"Subject length lower bound = 2"#]), // 10:445
        c(br#"(?<=(a)(?-1))x"#, 0x80000, &[r#"First code unit = 'x'"#, r#"Subject length lower bound = 1"#]), // 10:450
        c(br#"\x{d800}"#, 0x80000, &[r#"First code unit = \xed"#, r#"Last code unit = \x80"#, r#"Subject length lower bound = 1"#]).x(0x1), // 10:473
        c(br#"^[^ab]"#, 0x80000, &[r#"ANCHORED"#, r#"Starting code units: \x00 \x01 \x02 \x03 \x04 \x05 \x06 \x07 \x08 \x09 \x0a"#, r#"  \x0b \x0c \x0d \x0e \x0f \x10 \x11 \x12 \x13 \x14 \x15 \x16 \x17 \x18 \x19"#, r#"  \x1a \x1b \x1c \x1d \x1e \x1f \x20 ! " # $ % & ' ( ) * + , - . / 0 1 2 3 4"#, r#"  5 6 7 8 9 : ; < = > ? @ A B C D E F G H I J K L M N O P Q R S T U V W X Y"#, r#"  Z [ \ ] ^ _ ` c d e f g h i j k l m n o p q r s t u v w x y z { | } ~ \x7f"#, r#"  \xc2 \xc3 \xc4 \xc5 \xc6 \xc7 \xc8 \xc9 \xca \xcb \xcc \xcd \xce \xcf \xd0"#, r#"  \xd1 \xd2 \xd3 \xd4 \xd5 \xd6 \xd7 \xd8 \xd9 \xda \xdb \xdc \xdd \xde \xdf"#, r#"  \xe0 \xe1 \xe2 \xe3 \xe4 \xe5 \xe6 \xe7 \xe8 \xe9 \xea \xeb \xec \xed \xee"#, r#"  \xef \xf0 \xf1 \xf2 \xf3 \xf4 \xf5 \xf6 \xf7 \xf8 \xf9 \xfa \xfb \xfc \xfd"#, r#"  \xfe \xff"#, r#"Subject length lower bound = 1"#]), // 10:481
        c(br#"(*UTF)(?=\x{123})"#, 0x0, &[r#"May match empty string"#, r#"First code unit = \xc4"#, r#"Last code unit = \xa3"#, r#"Subject length lower bound = 1"#]), // 10:608
        c(br#"[\x{c1}\x{e1}]X[\x{145}\x{146}]"#, 0x80000, &[r#"Starting code units: \xc3"#, r#"Last code unit = 'X'"#, r#"Subject length lower bound = 3"#]), // 10:610
        c(b"[\xf3\xbf\xbe\x9f,]", 0x80000, &[r#"Starting code units: , \xf3"#, r#"Subject length lower bound = 1"#]), // 10:612
        c(br#"[\x{fff4}-\x{ffff8}]"#, 0x80000, &[r#"Starting code units: \xef \xf0 \xf1 \xf2 \xf3"#, r#"Subject length lower bound = 1"#]), // 10:614
        c(br#"[\x{fff4}-\x{afff8}\x{10ffff}]"#, 0x80000, &[r#"Starting code units: \xef \xf0 \xf1 \xf2 \xf4"#, r#"Subject length lower bound = 1"#]), // 10:616
        c(br#"[\xff\x{ffff}]"#, 0x80000, &[r#"Starting code units: \xc3 \xef"#, r#"Subject length lower bound = 1"#]), // 10:618
        c(br#"[\xff\x{ff}]"#, 0x80000, &[r#"Starting code units: \xc3"#, r#"Subject length lower bound = 1"#]), // 10:620
        c(br#"[\xff\x{ff}]"#, 0x0, &[r#"First code unit = \xff"#, r#"Subject length lower bound = 1"#]), // 10:623
        c(br#"[Ss]"#, 0x0, &[r#"First code unit = 'S' (caseless)"#, r#"Subject length lower bound = 1"#]), // 10:626
        c(br#"[Ss]"#, 0x80000, &[r#"Starting code units: S s"#, r#"Subject length lower bound = 1"#]), // 10:628
        c(br#"(?:\x{ff}|\x{3000})"#, 0x80000, &[r#"Starting code units: \xc3 \xe3"#, r#"Subject length lower bound = 1"#]), // 10:630
        c(br#"\x{c1}+\x{e1}"#, 0x20008, &[r#"First code unit = \xc1 (caseless)"#, r#"Last code unit = \xe1 (caseless)"#, r#"Subject length lower bound = 2"#]), // 10:638
        c(br#"a|\x{c1}"#, 0x20008, &[r#"Starting code units: A a \xc1 \xe1"#, r#"Subject length lower bound = 1"#]), // 10:642
        c(br#"a|\x{c1}"#, 0x80008, &[r#"Starting code units: A a \xc3"#, r#"Subject length lower bound = 1"#]), // 10:645
        c(br#"\x{c1}|\x{e1}"#, 0x20008, &[r#"First code unit = \xc1 (caseless)"#, r#"Subject length lower bound = 1"#]), // 10:648
    ];
    check("testoutput10", cases);
}

// ---- Facts the tables do not show ----

/// A class of two case partners is the first character written, matched
/// caselessly (`testinput2` line 6268); only two literal characters count,
/// as upstream looks at the parsed class (#125).
#[test]
fn case_pair_class_is_the_first_character_written() {
    let i = info(br"[aA]b[cC]", &CompileOptions::default());
    assert_eq!(i.first_code_type, CodeUnitKind::Fixed);
    assert_eq!(
        (i.first_code_unit, i.first_code_caseless),
        (u32::from(b'a'), true)
    );
    assert_eq!(
        (i.last_code_unit, i.last_code_caseless),
        (u32::from(b'c'), true)
    );
    assert_eq!(i.min_length, 3);
    let i = info(br"[Cc]abcd", &CompileOptions::default());
    assert_eq!(i.first_code_unit, u32::from(b'C'));
    // Three items, a range, or a nested class: a class, so a bitmap.
    for p in [&br"[aaA]x"[..], br"[A-Aa]x", br"[[a][A]]x"] {
        let i = info(p, &CompileOptions::with_options(ALT_EXTENDED_CLASS));
        assert_eq!(i.first_code_type, CodeUnitKind::Fixed, "{p:?}");
        assert_eq!(
            (i.first_code_unit, i.first_code_caseless),
            (u32::from(b'A'), true),
            "{p:?}: the bitmap of A and a reduces to the lower one"
        );
    }
}

/// Only a negated class of one literal character is `OP_NOT`, which has no
/// start bits; `(?i)[^aA]` is a class with a bitmap.
#[test]
fn negated_class_of_one_character() {
    let i = info(br"[^a]", &CompileOptions::with_options(CASELESS));
    assert_eq!(i.first_bitmap, None);
    let i = info(br"[^aA]", &CompileOptions::with_options(CASELESS));
    let map = i.first_bitmap.unwrap_or_else(|| panic!("no bitmap"));
    let has = |c: u8| map[usize::from(c / 8)] & (1 << (c % 8)) != 0;
    assert!(!has(b'a') && !has(b'A') && has(b'b') && has(0xff));
}

/// Type escapes take their start bits from the tables' `cbits`, as
/// upstream's `set_type_bits()`, even where `ctypes` (what `\s` matches)
/// differ: here `\x0b` is not a space in `ctypes`.
#[test]
fn type_start_bits_come_from_cbits() {
    let mut tables = cg_pcre2::tables::DEFAULT_TABLES;
    tables[cg_pcre2::tables::CTYPES_OFFSET + 0x0b] &= !cg_pcre2::tables::CTYPE_SPACE;
    let options = |o: u32| CompileOptions {
        tables: Some(std::sync::Arc::new(tables)),
        ..CompileOptions::with_options(o)
    };
    let bits = |i: &Info| -> Vec<u8> {
        let map = i.first_bitmap.unwrap_or_else(|| panic!("no bitmap"));
        (0..=255u8)
            .filter(|&c| map[usize::from(c / 8)] & (1 << (c % 8)) != 0)
            .collect()
    };
    for o in [0, UTF] {
        let i = info(br"\sx", &options(o));
        assert_eq!(bits(&i), [0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x20]);
        let i = info(br"\Sx", &options(o));
        assert!(!bits(&i).contains(&0x0b));
    }
}

/// An extended class that upstream keeps as `OP_ECLASS` (an operation on
/// two classes with characters above 255) has no start bitmap; one it
/// folds into a plain class does.
#[test]
fn extended_class_start_bits() {
    let o = |options: u32| CompileOptions::with_options(options | ALT_EXTENDED_CLASS);
    let kept = info("[[a-z\\x{100}-\\x{200}]&&[k-\\x{150}]]".as_bytes(), &o(UTF));
    assert_eq!(kept.first_bitmap, None);
    assert_eq!(kept.min_length, 1);
    let folded = info(br"[\w&&[^a]]", &o(UTF));
    assert!(folded.first_bitmap.is_some());
    let folded = info(br"[\w&&[^a]]", &o(0));
    assert!(folded.first_bitmap.is_some());
    // An operand with property tests that survives folding: no bitmap.
    let props = info(br"[\p{Lu}&&[^\x{100}]]", &o(UTF));
    assert_eq!(props.first_bitmap, None);
}

/// `PCRE2_INFO_FIRSTBITMAP` is upstream's layout: bit `c % 8` of byte
/// `c / 8`.
#[test]
fn start_bitmap_layout() {
    let i = info(br"[ab]x|d|\x{ff}", &CompileOptions::default());
    let mut want = [0u8; 32];
    want[12] = 0b0001_0110; // a b d
    want[31] = 0b1000_0000; // 0xff
    assert_eq!(i.first_bitmap, Some(want));
    assert_eq!(i.first_code_type, CodeUnitKind::None);
    // Two case partners become a caseless first code unit instead.
    let i = info(br"[Aa]bc|abd", &CompileOptions::with_options(0));
    assert_eq!(i.first_bitmap, None);
    assert_eq!(
        (i.first_code_unit, i.first_code_caseless),
        (u32::from(b'A'), true)
    );
}

#[test]
fn start_optimization_off() {
    for options in [
        CompileOptions::with_options(NO_START_OPTIMIZE),
        CompileOptions {
            optimization_flags: OPTIMIZATION_ALL & !OPTIM_START_OPTIMIZE,
            ..CompileOptions::default()
        },
    ] {
        let i = info(br"^abc|^x", &options);
        assert_eq!(i.first_code_type, CodeUnitKind::None);
        assert_eq!(i.last_code_type, CodeUnitKind::None);
        assert_eq!((i.first_bitmap, i.min_length), (None, 0));
        // Anchoring and MATCHEMPTY do not depend on it.
        assert_ne!(i.all_options & ANCHORED, 0);
        assert!(info(br"a?", &options).match_empty);
    }
    let i = info(br"(*NO_START_OPT)abc", &CompileOptions::default());
    assert_eq!((i.first_code_type, i.min_length), (CodeUnitKind::None, 0));
}

#[test]
fn dotstar_anchoring() {
    let dotall = CompileOptions::with_options(DOTALL);
    assert_ne!(info(br".*a", &dotall).all_options & ANCHORED, 0);
    let plain = info(br".*a", &CompileOptions::default());
    assert_eq!(plain.all_options & ANCHORED, 0);
    assert_eq!(plain.first_code_type, CodeUnitKind::StartOfLine);
    // Turned off by the option, the optimization flag, the start item,
    // (*PRUNE) or (*SKIP), an atomic group, or a backreference.
    let off = [
        info(
            br".*a",
            &CompileOptions::with_options(DOTALL | NO_DOTSTAR_ANCHOR),
        ),
        info(
            br".*a",
            &CompileOptions {
                options: DOTALL,
                optimization_flags: OPTIMIZATION_ALL & !OPTIM_DOTSTAR_ANCHOR,
                ..CompileOptions::default()
            },
        ),
        info(br"(*NO_DOTSTAR_ANCHOR).*a", &dotall),
        info(br".*a(*PRUNE)", &dotall),
        info(br".*(*SKIP)a", &dotall),
        info(br"(?>.*)a", &dotall),
        info(br"(.*)a\1", &dotall),
    ];
    for i in off {
        assert_eq!(i.all_options & ANCHORED, 0);
    }
    // Explicit anchors are not affected.
    assert_ne!(
        info(br"(*NO_DOTSTAR_ANCHOR)^a|\Ab|\Gc", &dotall).all_options & ANCHORED,
        0
    );
    // Multiline ^ is a start-of-line rule, not anchoring.
    let m = info(br"^a|^b", &CompileOptions::with_options(MULTILINE));
    assert_eq!(m.all_options & ANCHORED, 0);
    assert_eq!(m.first_code_type, CodeUnitKind::StartOfLine);
}

#[test]
fn caller_anchored_keeps_last_unit_only_after_a_variable_item() {
    let anchored = CompileOptions::with_options(ANCHORED);
    let i = info(br"abc", &anchored);
    assert_eq!(i.last_code_type, CodeUnitKind::None);
    let i = info(br"ab+c", &anchored);
    assert_eq!(
        (i.last_code_type, i.last_code_unit),
        (CodeUnitKind::Fixed, u32::from(b'c'))
    );
}

#[test]
fn caseless_and_utf_units() {
    let i = info(br"(?i)ab", &CompileOptions::default());
    assert!(i.first_code_caseless && i.last_code_caseless);
    // A digit has no other case, so the flag is not reported.
    let i = info(br"1", &CompileOptions::with_options(CASELESS));
    assert!(!i.first_code_caseless);
    // UTF-8: the first and last code units of a multibyte character.
    let i = info("é".as_bytes(), &CompileOptions::with_options(UTF));
    assert_eq!((i.first_code_unit, i.last_code_unit), (0xc3, 0xa9));
    assert_eq!(i.min_length, 1);
}

#[test]
fn jchanged() {
    assert!(info(br"(?J)(?<n>a)|(?<n>b)", &CompileOptions::default()).jchanged);
    assert!(info(br"(?-J)x", &CompileOptions::with_options(DUPNAMES)).jchanged);
    assert!(!info(br"(?<n>a)|(?<n>b)", &CompileOptions::with_options(DUPNAMES)).jchanged);
    assert!(!info(br"abc", &CompileOptions::default()).jchanged);
    // Any J in a setting counts, even one that changes nothing or that
    // nothing follows.
    let dupnames = CompileOptions::with_options(DUPNAMES);
    for (pattern, options) in [
        (&br"(?J)x"[..], &CompileOptions::default()),
        (br"(?J)x", &dupnames),
        (br"(?-J)x", &CompileOptions::default()),
        (br"a(?J)", &CompileOptions::default()),
        (br"(?J:x)", &CompileOptions::default()),
        (br"(?-J:x)", &dupnames),
        (br"(?^J)", &CompileOptions::default()),
        (br"(?i-sJ)a", &CompileOptions::default()),
        (br"(?:a(?J))", &CompileOptions::default()),
        (br"(?(DEFINE)(?J))a", &CompileOptions::default()),
        (br"a{0}(?J)", &CompileOptions::default()),
    ] {
        assert!(info(pattern, options).jchanged, "{pattern:?}");
    }
    // A J outside a setting's letters is not a setting.
    for pattern in [
        &br"J"[..],
        br"(?i:J)",
        br"(?i)J",
        br"(?<J>a)",
        br"\QJ\E",
        br"[J]",
        br"(?#J)",
        br"(?C'J')",
    ] {
        assert!(!info(pattern, &dupnames).jchanged, "{pattern:?}");
    }
}

// ---- Limits (negative tests: each limit trips as upstream's does) ----

fn repeat(item: &str, n: usize) -> Vec<u8> {
    item.repeat(n).into_bytes()
}

/// find_minlength() gives up after 1000 calls; the minimum then comes from
/// the first and last code units alone.
#[test]
fn minimum_length_call_limit() {
    let i = info(&repeat("(?:a)", 900), &CompileOptions::default());
    assert_eq!(i.min_length, 900);
    let i = info(&repeat("(?:a)", 1200), &CompileOptions::default());
    assert_eq!(i.min_length, 2);
    // A large repeat of a group is charged per copy without walking them;
    // the start bitmap still implies one character.
    let i = info(br"(?:ab|cd){60000}", &CompileOptions::default());
    assert_eq!(i.min_length, 1);
    let i = info(br"(?:ab|cd){400}", &CompileOptions::default());
    assert_eq!(i.min_length, 800);
}

/// The minimum length saturates at 65535.
#[test]
fn minimum_length_saturates() {
    let i = info(br"a{65535}b{65535}", &CompileOptions::default());
    assert_eq!(i.min_length, 65535);
}

/// No minimum length when a backreference names a group above 128.
#[test]
fn minimum_length_backreference_limit() {
    let mut p = repeat("(a)", 129);
    p.extend_from_slice(br"\129");
    let i = info(&p, &CompileOptions::default());
    assert_eq!(i.min_length, 2);
    let mut p = repeat("(a)", 128);
    p.extend_from_slice(br"\128");
    let i = info(&p, &CompileOptions::default());
    assert_eq!(i.min_length, 129);
}

/// set_start_bits() gives up after 1000 calls.
#[test]
fn start_bitmap_call_limit() {
    let mut p = repeat("(?:x?)", 999);
    p.push(b'y');
    assert!(info(&p, &CompileOptions::default()).first_bitmap.is_some());
    let mut p = repeat("(?:x?)", 1000);
    p.push(b'y');
    assert_eq!(info(&p, &CompileOptions::default()).first_bitmap, None);
}

/// Recursion and mutual recursion end, and their branches do not set the
/// minimum.
#[test]
fn recursion_terminates() {
    let i = info(br"(a|b(?1))", &CompileOptions::default());
    assert_eq!(i.min_length, 1);
    let i = info(br"(a(?2)|x)(b(?1)|y)", &CompileOptions::default());
    assert_eq!(i.min_length, 2);
    let i = info(br"(?R)?a", &CompileOptions::default());
    assert_eq!(i.min_length, 1);
}

/// A non-capturing group whose only item is a recursion is measured at the
/// level of the branch around it, as upstream's find_minlength() does (its
/// `once_fudge`, #2434): the recursion marks that branch, whose length then
/// does not lower the minimum. Each value is libpcre2 10.49's.
#[test]
fn lone_recursion_group_marks_the_branch() {
    for (pattern, min) in [
        (&br"yyy|(?:(?R))\X"[..], 3),
        (br"yyy|(?:(?R)){2}\X", 3),
        (br"(yyy|(?:(?1))\X)", 3),
        (br"a(yyy|(?:(?1)))b", 5),
        (br"yyy|(?:(?R)){2,3}\X", 3),
        (br"yyy|(?:(?R)){2}?\X", 3),
        (br"yyy|(?:(?R)){1,3}\X", 3),
        (br"yyy|(?:(?R)){2,}\X", 3),
        (br"yyy|(?:(?R)){2,}?\X", 3),
        (br"yyy|(?:(?R){1})\X", 3),
        (br"yyy|(?i:(?R))\X", 3),
        (br"yyy|(?:(?R)(?#c))\X", 3),
        (br"yyy|(?:(?R))\X|zz", 2),
        (br"a(yyy|(?:(?1)){2})b", 5),
        (br"a(yyy|(?:(?1)){2,})b", 5),
        // Not fudged: no group, or the group is more than the recursion,
        // optional, possessive, or unlimited from one copy.
        (br"yyy|(?R)\X", 3),
        (br"(yyy|(?1)\X)", 3),
        (br"yyy|(?:(?:(?R)))\X", 1),
        (br"yyy|(?>(?R))\X", 1),
        (br"yyy|((?R))\X", 1),
        (br"yyy|(?:(?R)x)\X", 2),
        (br"yyy|(?:(?R)|z)\X", 1),
        (br"yyy|(?:(?R))?\X", 1),
        (br"yyy|(?:(?R))*\X", 1),
        (br"yyy|(?:(?R))+\X", 1),
        (br"yyy|(?:(?R))+?\X", 1),
        (br"yyy|(?:(?R)){0,2}\X", 1),
        (br"yyy|(?:(?R)){2}+\X", 1),
        (br"yyy|(?:(?R)){2,}+\X", 1),
        (br"yyy|(?:(?R){1}+)\X", 1),
        (br"yyy|(?:(?R){2})\X", 1),
        (br"yyy|(?:(?C1)(?R))\X", 1),
        (br"a(yyy|(?:(?1))+)b", 2),
        // The copies' lengths, as before.
        (br"(a)(?:(?1)){3}", 4),
        (br"(a)(?:(?2)){2,}(bc)", 5),
        (br"(abc)(?:(?1)){2,5}", 9),
        (br"(?:(?1)){2,}(abc)", 6),
    ] {
        let i = info(pattern, &CompileOptions::default());
        assert_eq!(i.min_length, min, "{:?}", String::from_utf8_lossy(pattern));
    }
}

/// A recursion repeated possessively a bounded number of times compiles to
/// an `OP_ONCE` around its copies, which upstream's find_minlength()
/// measures in a call of its own (#2441): a simple or mutual recursion
/// there adds 0 and does not mark the branch around it, and the call is
/// charged. Each value is libpcre2 10.49's.
#[test]
fn possessive_recursion_is_measured_in_its_once() {
    for (pattern, min) in [
        (&br"yyy|(?R){2}+\X"[..], 1),
        (br"yyy|(?R){1}+\X", 1),
        (br"(?:a|(?R){1}+)b", 1),
        (br"yyy|(?R){3}+\X", 1),
        (br"yyy|(?R){1,2}+\X", 1),
        (br"yyy|(?R){2,3}+\X", 1),
        (br"(yyy|(?1){1}+\X)", 1),
        (br"(yyy|(?1){2}+\X)", 1),
        (br"(?<n>yyy|(?&n){1}+\X)", 1),
        (br"(?<n>yyy|(?&n){2}+\X)", 1),
        (br"a(yyy|(?1){1}+)b", 2),
        (br"a(yyy|(?1){2}+)b", 2),
        (br"yyy|x(?R){1}+\X", 2),
        (br"yyy|(?R){1}+x\X", 2),
        (br"yyy|(?R){1}+\X|zz", 1),
        (br"(?:yyy|(?R){1}+\X)", 1),
        (br"(?:yyy|(?R){1}+)\X", 1),
        (br"yyy|(?R){1}+(?R){1}+\X", 1),
        (br"yyy|(?i)(?R){1}+\X", 1),
        (br"yyy|(?R){1}+(?#c)\X", 1),
        (br"yyy|(?C1)(?R){1}+\X", 1),
        (br"(yyy|(?1){1}+)\X", 1),
        (br"yyyy|(?R){1}+\X\X", 2),
        (br"yyy|(?R){1}+a|bb", 1),
        (br"(?|(yyy|(?1){1}+\X)|(zz))", 1),
        (br"(?<x>ab|(?&x){1}+c)", 1),
        (br"(?:yyy|(?R){1}+\X)+z", 2),
        (br"yyy|(?R){1}+(?R){2}+\X", 1),
        // Unchanged: not possessive, unlimited (its copies end in
        // `OP_KETRPOS`, not inside an `OP_ONCE`), optional, a group, or a
        // call that is not a recursion, whose length counts as before.
        (br"yyy|(?R){2}\X", 3),
        (br"yyy|(?R){1}\X", 3),
        (br"a(?R){2}+b|c", 1),
        (br"yyy|(?R){2,}+\X", 3),
        (br"yyy|(?R)++\X", 1),
        (br"yyy|(?R)?+\X", 1),
        (br"yyy|(?R){0,2}+\X", 1),
        (br"yyy|(?R)(?R){1}+\X", 3),
        (br"yyy|(?R){1}+(?R)\X", 3),
        (br"yyy|(?:(?R){1}+)\X", 1),
        (br"(a)(?1){2}+", 3),
        (br"(abc)(?1){2,5}+", 9),
        (br"(?1){2}+(abc)", 9),
        (br"(a)(?2){2,}+(bc)", 7),
        (br"(a)(?1){2}+(?1)", 4),
        (br"(a)(?1)(?1){2}+", 4),
        (br"(a(?2){1}+c)(b(?1){1}+)", 9),
        (br"(abc)(?1){1000}+", 3003),
    ] {
        let i = info(pattern, &CompileOptions::default());
        assert_eq!(i.min_length, min, "{:?}", String::from_utf8_lossy(pattern));
    }
    // Each `(?1){1}+` is two calls, the `OP_ONCE`'s and the recursion's
    // (its call does not remember the group's length for the next one),
    // so 499 of them fit in upstream's call limit and 500 do not, where
    // 1000 plain `(?1)` still fit.
    // A `(?1)` after them is one call more, as the frame does not remember
    // the length the `OP_ONCE`'s call found; one before them does not
    // spare their calls, as each `OP_ONCE`'s call has its own memory.
    // A call of an S bracket (`(a?)*` is `OP_SCBRA`) is 0 without a call
    // of its own, so each `(?1){1}+` of it is one call, the `OP_ONCE`'s:
    // 1000 fit and 1001 do not.
    for (head, n, tail, min) in [
        (&b"(a)"[..], 499, &b""[..], 500),
        (b"(a)", 500, b"", 1),
        (b"(a)(b)", 498, b"(?1)", 501),
        (b"(a)(b)", 499, b"(?1)", 2),
        (b"(a)(b)(?1)", 498, b"", 501),
        (b"(a)(b)(?1)", 499, b"", 2),
        (b"(a?)*", 1000, b"xyz", 3),
        (b"(a?)*", 1001, b"xyz", 1),
    ] {
        let mut pattern = head.to_vec();
        for _ in 0..n {
            pattern.extend_from_slice(b"(?1){1}+");
        }
        pattern.extend_from_slice(tail);
        let i = info(&pattern, &CompileOptions::default());
        assert_eq!(
            i.min_length,
            min,
            "{:?} (?1){{1}}+ x {n}",
            String::from_utf8_lossy(head)
        );
    }
}

/// A branch with an optional reference back into its group sets the
/// minimum, which upstream's does not (ABI-043, #560): the branch matches
/// without the reference. A required one still does not, as upstream's.
#[test]
fn optional_self_reference_sets_the_minimum() {
    for (pattern, min, upstream) in [
        (&br"cA|((e|\1?)|1)\W"[..], 1, 2),
        (br"(e|\1?)\W", 1, 2),
        (br"(e|\1*)\W", 1, 2),
        (br"(e|\1{0,2})\W", 1, 2),
        (br"(aa|\1?b)", 1, 2),
        (br"(e|\1??)\W", 1, 2),
        (br"(?:aa(\W{0,2}a|\1{0,2})e)", 3, 4),
        // Lower than upstream's, where upstream's is a bound too: the
        // group matches one character, and the `\1` after it is counted 0
        // (upstream's backreference cache), though it takes one more.
        (br"(a\W|\W{1,3}\1?){1,3}\1", 1, 2),
        // Upstream's already.
        (br"A|(\1?|1)\W", 1, 1),
        (br"A|(e|\1?)\W", 1, 1),
        (br"(e|(?1)?)\W", 1, 1),
        (br"(e|\1)\W", 2, 2),
        (br"((a|\1)|1)\W", 2, 2),
    ] {
        let i = info(pattern, &CompileOptions::default());
        assert_eq!(
            i.min_length,
            min,
            "{:?} (upstream {upstream})",
            String::from_utf8_lossy(pattern)
        );
    }
}

/// Deep nesting is handled without native recursion: the study runs on a
/// small stack.
#[test]
fn deep_nesting_on_a_small_stack() {
    let n = 20_000;
    let mut p = repeat("(", n);
    p.push(b'a');
    p.extend(repeat(")", n));
    let options = CompileOptions {
        parens_nest_limit: 100_000,
        ..CompileOptions::default()
    };
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || info(&p, &options))
        .unwrap_or_else(|e| panic!("spawn: {e}"));
    let i = handle.join().unwrap_or_else(|_| panic!("study panicked"));
    assert_eq!((i.first_code_unit, i.min_length), (u32::from(b'a'), 1));
}

/// The call limits count a group around a sequence once, as upstream's
/// one bracket, though the study reads the group and its sequence as two
/// nodes with the same branches (#191).
#[test]
fn call_limits_with_grouped_sequences() {
    let mut p = repeat("(?:x?z?)", 999);
    p.push(b'y');
    assert!(info(&p, &CompileOptions::default()).first_bitmap.is_some());
    let mut p = repeat("(?:x?z?)", 1000);
    p.push(b'y');
    assert_eq!(info(&p, &CompileOptions::default()).first_bitmap, None);
    let i = info(&repeat("(?:az)", 1000), &CompileOptions::default());
    assert_eq!(i.min_length, 2000);
    let i = info(&repeat("(?:az)", 1200), &CompileOptions::default());
    assert_eq!(i.min_length, 2);
    let i = info(&repeat("(az)", 1200), &CompileOptions::default());
    assert_eq!(i.min_length, 2);
}

/// A pattern that starts with a literal, outside UTF and UCP, has a first
/// code unit and no start bitmap, on the fast tier (which skips the study
/// for it) and on the full compile alike (`study::lit_start`). In
/// `a(?(DEFINE)b)*a` the repeat resets `compile_regex()`'s first code unit,
/// and the study's start bits give it back.
#[test]
fn a_pattern_that_starts_with_a_literal_has_no_start_bitmap() {
    let patterns: [&[u8]; 9] = [
        br"union(?:\s|%20|\+|\/\*\*\/)+(?:all(?:\s|%20|\+)+)?select",
        br"\/wp-login\.php(?:\?|$)",
        br"\.php\?(?:[^&]*&)*(?:cmd|exec|command)=(?:id|whoami|uname|cat)\b",
        br"\(\)\s*\{\s*[^}]*\x3b\s*\}\s*\x3b",
        br"(?#c1)uid=\d+\([a-z_][a-z0-9_-]*\) gid=\d+\(",
        br"a(?:b|c)*\d{2,}(?<=x)",
        br"^Apache\/2\.(?:2\.\d+|4\.(?:[0-9]|[1-3][0-9]|4[0-8]))(?:\s|$)",
        br"1[^x]",
        br"a(?(DEFINE)b)*a",
    ];
    for p in patterns {
        for o in [0, CASELESS, MULTILINE] {
            let options = CompileOptions::with_options(o);
            let re = Regex::new(p, &options).unwrap_or_else(|e| panic!("{e:?}"));
            let name = String::from_utf8_lossy(p);
            assert_eq!(
                re.info_current().first_bitmap,
                None,
                "{name} ({o:#x}): fast tier"
            );
            let full = re.info();
            assert_eq!(full.first_bitmap, None, "{name} ({o:#x}): full compile");
            assert!(
                full.first_code_type != CodeUnitKind::None || full.all_options & ANCHORED != 0,
                "{name} ({o:#x}): no first code unit"
            );
        }
    }
}

/// A pattern whose first item is a class: the fast tier takes the class's
/// characters as its start bitmap without the study
/// (`study::class_start_of`), and they are the full compile's study's,
/// with every option that changes what the study finds.
#[test]
fn a_pattern_that_starts_with_a_class_keeps_the_study_bitmap() {
    let patterns: [&[u8]; 18] = [
        br"[?&][a-z_]+=\d+(?:'|%27)?(?:\s|%20|\+)+(?:or|and)(?:\s|%20|\+)+\d+=\d+",
        br"[?&]action=(?:revslider_show_image|duplicator_download|wpgdprc_process_action)(?:&|$)",
        br"[?&](?:c|z0|data)=(?:[A-Za-z0-9+\/]{4}){8,}(?:[A-Za-z0-9+\/]{2}==|[A-Za-z0-9+\/]{3}=)?(?:&|$)",
        br"[?&][a-z]{1,8}=[0-9a-f]{64,}(?:&|$)",
        br"[?&]id=[0-9]*(?:'|%27|\x22|%22)",
        br"[?&]page=\d{1,2}(?:[&\s])",
        br"[ab]c(?(DEFINE)b)*a",
        br"[aA]x",
        br"[kK]x",
        br"[^a]b",
        br"[^ab]c",
        br"[\x00-\xff]a",
        br"[a-z]",
        br"[\d_]x",
        br"[[:alpha:]-]x",
        br"[\w-]+x",
        br"[ab]{1}c|d",
        br"[\x80-\xff]x",
    ];
    for p in patterns {
        for o in [0, CASELESS, MULTILINE, ANCHORED, NO_START_OPTIMIZE] {
            let options = CompileOptions::with_options(o);
            let re = Regex::new(p, &options).unwrap_or_else(|e| panic!("{e:?}"));
            let name = String::from_utf8_lossy(p);
            let fast = re.info_current().first_bitmap;
            let full = re.info().first_bitmap;
            assert_eq!(fast, full, "{name} ({o:#x})");
            if p[0] == b'[' && p[1] == b'?' && o & NO_START_OPTIMIZE == 0 {
                assert!(fast.is_some(), "{name} ({o:#x}): no bitmap");
            }
        }
    }
}

/// With the caller's tables the fast tier runs the study for a pattern
/// that starts with a literal: here `x` and `y` are swapped in the case
/// maps, so `Y`'s start bits `{Y, y}` are not a case pair the study makes
/// a first code unit, and both tiers keep them as a bitmap.
#[test]
fn caller_tables_keep_the_study_for_a_literal_start() {
    let mut tables = cg_pcre2::maketables::build(&cg_pcre2::maketables::CLocale);
    tables.swap(usize::from(b'x'), usize::from(b'y'));
    tables.swap(256 + usize::from(b'x'), 256 + usize::from(b'y'));
    let options = CompileOptions {
        tables: Some(std::sync::Arc::new(tables)),
        ..CompileOptions::with_options(CASELESS)
    };
    let re = Regex::new(br"Y(?(DEFINE)b)*a", &options).unwrap_or_else(|e| panic!("{e:?}"));
    let fast = re.info_current().first_bitmap;
    let full = re.info().first_bitmap;
    assert!(full.is_some(), "full compile: no bitmap");
    assert_eq!(fast, full, "fast tier");
}

/// A lookbehind or negative lookahead repeated exactly `{n}`, `n >= 1`,
/// is `n` copies of the assertion in upstream's bytecode, which
/// find_firstassertedcu() skips like one, so a following lookahead gives
/// the first code unit (#2486). A repeat with a larger maximum leaves an
/// OP_BRAZERO, and a possessive one an OP_ONCE, which stop the scan. The
/// rows are libpcre2 10.49's `pcre2_pattern_info`.
#[test]
fn repeated_assertion_before_a_lookahead() {
    let first = &[
        "May match empty string",
        "First code unit = 'a'",
        "Subject length lower bound = 1",
    ];
    let caseless = &[
        "May match empty string",
        "First code unit = 'a' (caseless)",
        "Subject length lower bound = 1",
    ];
    check(
        "repeated assertion",
        vec![
            c(br"(?<=b){1}(?=a)", 0, first),
            c(br"(?<=b){1}(?=a)", CASELESS, caseless),
            c(br"(?<=b){2}(?=a)", CASELESS, caseless),
            c(br"(?<=b){2}?(?=a)", 0, first),
            c(br"(?<!b){2}(?=a)", CASELESS, caseless),
            c(br"(?!b){1}(?=a)", CASELESS, caseless),
            c(br"(?!b){3}(?=a)", 0, first),
            c(br"(?!){1}(?=a)", 0, first),
            c(br"(?<=b){1}(?<!c){2}(?=a)", 0, first),
            c(
                br"(?<=b){1}(*pla:abc)",
                CASELESS,
                &[
                    "May match empty string",
                    "First code unit = 'a' (caseless)",
                    "Last code unit = 'c' (caseless)",
                    "Subject length lower bound = 2",
                ],
            ),
            c(
                br"(?<=b){1,2}(?=a)",
                0,
                &["May match empty string", "Subject length lower bound = 0"],
            ),
            // The start bitmap's single unit, which does not raise the
            // minimum length.
            c(
                br"(?<=b){1}+(?=a)",
                0,
                &[
                    "May match empty string",
                    "First code unit = 'a'",
                    "Subject length lower bound = 0",
                ],
            ),
            // The anchoring scan does not skip assertions, copies or not.
            c(
                br"(?<=x){1}^a",
                0,
                &["First code unit = 'a'", "Subject length lower bound = 1"],
            ),
            c(
                br"(?!x){2}^a",
                0,
                &["First code unit = 'a'", "Subject length lower bound = 1"],
            ),
        ],
    );
}

// A negative lookahead whose body is only option settings that change an
// option, `(?!(?i))`, is a real OP_ASSERT_NOT group upstream, not the
// OP_FAIL of `(?!)`, so the study skips it and reports what follows
// (#2487). Bodies that change no option are still `(?!)`. libpcre2 10.49's
// pattern_info.
#[test]
fn option_only_negative_lookahead() {
    let digits = &[
        "Starting code units: 0 1 2 3 4 5 6 7 8 9",
        "Subject length lower bound = 1",
    ];
    let fail = &["Subject length lower bound = 1"];
    check(
        "option-only negative lookahead",
        vec![
            c(br"(?!(?i))\d", 0, digits),
            c(br"(?!(?U))\d", 0, digits),
            c(br"(?!(?n))\d", 0, digits),
            c(br"(?!(?i)(?s))\d", 0, digits),
            c(br"(?!(?-i))\d", CASELESS, digits),
            c(
                br"(?!(?s))[ab]c",
                0,
                &[
                    "Starting code units: a b",
                    "Last code unit = 'c'",
                    "Subject length lower bound = 2",
                ],
            ),
            c(
                br"(?!(?r))(*napla:\w+\n){3,}",
                0,
                &[
                    "May match empty string",
                    "Starting code units: 0 1 2 3 4 5 6 7 8 9 A B C D E F G H I J K L M N O P",
                    "  Q R S T U V W X Y Z _ a b c d e f g h i j k l m n o p q r s t u v w x y z",
                    "Subject length lower bound = 1",
                ],
            ),
            // `(?!)` still: no change of option.
            c(br"(?!)\d", 0, fail),
            c(br"(?!(?#c))\d", 0, fail),
            c(br"(?i)(?!(?i))\d", 0, fail),
            c(br"(?!(?-i))\d", 0, fail),
        ],
    );
}
