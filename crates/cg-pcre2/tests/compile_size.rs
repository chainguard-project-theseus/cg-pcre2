//! Huge counted repeats (#129, ABI-007). libpcre2 (LINK_SIZE 2) copies a
//! repeated group once per count and fails with error 120 "regular
//! expression is too large" when its bytecode outgrows the link size.
//! cg-pcre2 has no such cap: counted repeats are loops, so the program grows
//! with the pattern text, compile memory is bounded by the pattern length
//! and `max_pattern_compiled_length`, and matching by the `Budget`.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::options::{CG_PCRE2_EXTRA_NO_LINEAR, UCP, UNSET};
use cg_pcre2::{CompileError, CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};

/// php's ext/pcre/tests/bug74183.phpt, whose `{1,300}` libpcre2 refuses
/// with error 120. The non-ASCII letters are UTF-8 bytes, as in php's
/// source file (the pattern has no `u` modifier).
const BUG74183: &str = "([A-Z]|[a-z]|[0-9]| |Ñ|ñ|!|&quot;|%|&amp;|'|´|-|:|;|>|=|&lt;|@|_|,|\\{|\\}|`|~|á|é|í|ó|ú|Á|É|Í|Ó|Ú|ü|Ü){1,300}";

/// Every nesting of `{65535}` (upstream's largest count) up to `depth`
/// levels: `(?:(?:a){65535}){65535}`...
fn nested(depth: usize) -> Vec<u8> {
    let mut p = b"a".to_vec();
    for _ in 0..depth {
        p = [&b"(?:"[..], &p, b"){65535}"].concat();
    }
    p
}

fn size(pattern: &[u8], options: &CompileOptions) -> usize {
    match Regex::new(pattern, options) {
        Ok(re) => re.info().size,
        Err(e) => panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)),
    }
}

fn limited(limit: usize) -> CompileOptions {
    CompileOptions {
        max_pattern_compiled_length: limit,
        ..CompileOptions::default()
    }
}

// The bug74183 pattern compiles and matches, and its count does not change
// the compiled size.
#[test]
fn bug74183_compiles() {
    let opts = CompileOptions::default();
    let p300 = BUG74183.as_bytes();
    let p2 = BUG74183.replace("{1,300}", "{1,2}");
    assert_eq!(size(p300, &opts), size(p2.as_bytes(), &opts));
    let re = Regex::new(p300, &opts).unwrap_or_else(|e| panic!("{e:?}"));
    let mut ov = vec![UNSET; 4];
    let mut st = MatchState::new();
    let out = re
        .match_at(
            b"Hello World!",
            0,
            &MatchOptions::default(),
            &mut st,
            &mut ov,
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(out.status, MatchStatus::Matched);
    assert_eq!(&ov[..2], &[0, 12]);
}

// Negative: nesting counted repeats multiplies upstream's copies (65535^4
// here) but adds a constant to cg-pcre2's program, so compile memory never
// follows the counts. Each level costs the same few instructions.
#[test]
fn nested_huge_repeats_stay_linear() {
    for opts in [
        CompileOptions::default(),
        CompileOptions {
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::default()
        },
    ] {
        let sizes: Vec<usize> = (0..5).map(|d| size(&nested(d), &opts)).collect();
        let step = sizes[2] - sizes[1];
        for w in sizes[1..].windows(2) {
            assert_eq!(w[1] - w[0], step, "{sizes:?}");
        }
        assert!(sizes[4] < 4096, "{sizes:?}");
    }
}

// Negative: max_pattern_compiled_length is what caps a compile. A limit
// one byte under a huge repeat's size refuses it with error 201 at
// offset 0, not error 120.
#[test]
fn huge_repeat_obeys_compiled_length_limit() {
    let p = nested(4);
    let n = size(&p, &CompileOptions::default());
    assert!(Regex::new(&p, &limited(n)).is_ok());
    assert_eq!(
        Regex::new(&p, &limited(n - 1)).unwrap_err(),
        CompileError {
            code: codes::ERROR_PATTERN_COMPILED_SIZE_TOO_BIG,
            offset: 0
        }
    );
    let n = size(BUG74183.as_bytes(), &CompileOptions::default());
    assert_eq!(
        Regex::new(BUG74183.as_bytes(), &limited(n - 1))
            .unwrap_err()
            .code,
        codes::ERROR_PATTERN_COMPILED_SIZE_TOO_BIG
    );
}

// The compiled size (Info::size) is the program's size plus what the
// verifier builds beside it: a memoizing pattern's plan (#192), the
// class tables (#308) and the decoded repeats (#1879). A limit one byte
// under it refuses the pattern.
#[test]
fn compiled_size_counts_what_verify_builds() {
    use cg_pcre2::compile::{self, Settings};
    use cg_pcre2_syntax::ir::{self, LowerOptions};
    use cg_pcre2_syntax::parse::{self, ParseOptions};
    for pattern in [
        &b"^(?:(?>a|aa)a?)*b"[..],
        b"(?=[\\p{L}a-c]+c)\\w",
        b"x[\\p{L}\\p{N}]+",
        b"abc",
        b"[a-c]+x",
        b"(?i)a+z",
    ] {
        let ast =
            parse::parse(pattern, &ParseOptions::default()).unwrap_or_else(|e| panic!("{e:?}"));
        let ir = ir::lower(&ast, &LowerOptions::new(pattern)).unwrap_or_else(|e| panic!("{e:?}"));
        let prog =
            compile::compile::<u8>(&ir, &Settings::default()).unwrap_or_else(|e| panic!("{e:?}"));
        let program = compile::compiled_size(&prog, 0);
        let verified = cg_pcre2::vm::verify(prog).unwrap_or_else(|e| panic!("{e:?}"));
        let side = verified.side_size();
        // The decoded repeats (#1879): one 20-byte entry per instruction,
        // decoded or not, inside the side size; none at all when no
        // `RepeatOne` is decoded (#2006).
        let rep = verified.rep_info_size();
        let decoded = rep > 0;
        assert!(
            rep == 0 || rep == verified.insts.len() * 20,
            "/{}/",
            String::from_utf8_lossy(pattern)
        );
        assert_eq!(
            decoded,
            matches!(pattern, b"[a-c]+x" | b"(?i)a+z"),
            "/{}/",
            String::from_utf8_lossy(pattern)
        );
        assert!(side >= rep, "/{}/", String::from_utf8_lossy(pattern));
        let opts = CompileOptions::default();
        let n = size(pattern, &opts);
        let shown = String::from_utf8_lossy(pattern);
        assert_eq!(n, program + side, "/{shown}/");
        let plan = verified.memo_plan();
        if plan.points() > 0 {
            assert!(side >= plan.size() && plan.size() > 0, "/{shown}/");
        }
        assert_eq!(
            Regex::new(pattern, &limited(n - 1)).unwrap_err().code,
            codes::ERROR_PATTERN_COMPILED_SIZE_TOO_BIG,
            "/{shown}/"
        );
    }
    // The first pattern memoizes.
    let ast = parse::parse(b"^(?:(?>a|aa)a?)*b", &ParseOptions::default())
        .unwrap_or_else(|e| panic!("{e:?}"));
    let ir = ir::lower(&ast, &LowerOptions::new(b"^(?:(?>a|aa)a?)*b"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    let prog =
        compile::compile::<u8>(&ir, &Settings::default()).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        cg_pcre2::vm::verify(prog)
            .unwrap_or_else(|e| panic!("{e:?}"))
            .memo_plan()
            .points()
            > 0
    );
}

// The class tables the verifier adds (#308) are in the compiled size
// (Info::size) and under max_pattern_compiled_length: one per repeated
// class with ranges or properties, and an index for every repeated
// one-unit item, a class or a character (#316, #407). Each pair has the
// same instructions and classes, with the class repeated in the first
// pattern and a character in the second, so both have one index.
#[test]
fn class_tables_are_counted_in_the_compiled_size() {
    let ucp = CompileOptions {
        options: UCP,
        ..CompileOptions::default()
    };
    let plain = CompileOptions::default();
    let run = cg_pcre2::vm::verify::CLASS_RUN_SIZE;
    let tables = cg_pcre2::vm::verify::CLASS_TABLE_SIZE;
    for (repeated, single, opts, want) in [
        ("x[\\p{L}\\p{N}]+", "[\\p{L}\\p{N}]x+", &plain, tables),
        ("x[^\\p{L}a-c]*", "[^\\p{L}a-c]x*", &plain, tables),
        ("x[\\w\\d]+?", "[\\w\\d]x+?", &ucp, tables),
        // No table, but the repeated class is decoded (#1879) and the
        // repeated character is not, so only the first has the decoded
        // repeats, one 20-byte entry for each of its 4 instructions
        // (#2006).
        ("x[a-z]+", "[a-z]x+", &plain, 4 * 20),
    ] {
        let (r, s) = (
            size(repeated.as_bytes(), opts),
            size(single.as_bytes(), opts),
        );
        assert_eq!(r - s, want, "/{repeated}/ against /{single}/");
    }
    // The index: a repeated `.` and character have one, a repeated `\R`
    // none.
    assert_eq!(size(b".+", &plain) - size(b"\\R+", &plain), run);
    assert_eq!(size(b"x+", &plain) - size(b"\\R+", &plain), run);
    // Repeated twice, two tables.
    let two = size(b"x[\\p{L}\\p{N}]+y[\\p{L}\\p{N}]+", &plain);
    let none = size(b"[\\p{L}\\p{N}]x+[\\p{L}\\p{N}]y+", &plain);
    assert_eq!(two - none, 2 * tables);
    // Negative: the limit sees the table. A limit one byte under the
    // repeated pattern's size refuses it, and its single pair fits.
    let n = size(b"x[\\p{L}\\p{N}]+", &plain);
    assert_eq!(
        Regex::new(b"x[\\p{L}\\p{N}]+", &limited(n - 1)).unwrap_err(),
        CompileError {
            code: codes::ERROR_PATTERN_COMPILED_SIZE_TOO_BIG,
            offset: 0
        }
    );
    assert!(Regex::new(b"[\\p{L}\\p{N}]x+", &limited(n - 1)).is_ok());
}

// Negative: matching a huge repeat is bounded by the Budget. On both
// engines a subject the pattern cannot match ends in a no-match, and on
// the VM a small heap limit trips before the repeat's backtrack points
// outgrow it.
#[test]
fn huge_repeat_match_is_budgeted() {
    let p = nested(4);
    for extra in [0, CG_PCRE2_EXTRA_NO_LINEAR] {
        let opts = CompileOptions {
            extra_options: extra,
            ..CompileOptions::default()
        };
        let re = Regex::new(&p, &opts).unwrap_or_else(|e| panic!("{e:?}"));
        let mut ov = vec![UNSET; 2];
        let mut st = MatchState::new();
        let out = re
            .match_at(&[b'a'; 1000], 0, &MatchOptions::default(), &mut st, &mut ov)
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(out.status, MatchStatus::NoMatch);
    }
    let opts = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::default()
    };
    let re = Regex::new(b"(?:(a)|b){65535}", &opts).unwrap_or_else(|e| panic!("{e:?}"));
    let mut ov = vec![UNSET; 4];
    let mut st = MatchState::new();
    let mut mopts = MatchOptions::default();
    mopts.limits.heap_limit = 64;
    let err = re
        .match_at(&[b'a'; 65535], 0, &mopts, &mut st, &mut ov)
        .unwrap_err();
    assert_eq!(err.code, codes::ERROR_HEAPLIMIT);
}
