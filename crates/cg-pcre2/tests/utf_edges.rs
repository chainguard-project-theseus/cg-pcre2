//! UTF edge cases from PCRE2 10.49's testinput5, 7 and 10 (#50, #123):
//! surrogate literals under `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES`, encoded
//! surrogates in an unchecked subject (backtracking VM and DFA), and
//! lookbehind at invalid UTF under `PCRE2_MATCH_INVALID_UTF`.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::dfa::DfaPattern;
use cg_pcre2::options::{
    ALT_BSUX, CodeUnitKind, EXTRA_ALLOW_SURROGATE_ESCAPES, MATCH_INVALID_UTF, NO_UTF_CHECK, UTF,
};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};

fn opts(options: u32, extra: u32) -> CompileOptions {
    let mut co = CompileOptions::with_options(options);
    co.extra_options = extra;
    co
}

fn compile(pattern: &[u8], co: &CompileOptions) -> Regex {
    Regex::new(pattern, co)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)))
}

/// Group 0 of a match from `start`, `None` for no match, the error code
/// for an error.
fn find(re: &Regex, subject: &[u8], start: usize, options: u32) -> Result<Option<[usize; 2]>, i32> {
    let mut ov = [usize::MAX; 2];
    let mut st = MatchState::new();
    let out = re
        .match_at(
            subject,
            start,
            &MatchOptions::with_options(options),
            &mut st,
            &mut ov,
        )
        .map_err(|e| e.code)?;
    Ok((out.status == MatchStatus::Matched).then_some(ov))
}

fn dfa_find(
    pattern: &[u8],
    co: &CompileOptions,
    subject: &[u8],
    options: u32,
) -> Option<[usize; 2]> {
    let p = DfaPattern::new(pattern, co).unwrap_or_else(|e| panic!("{e:?}"));
    let mut ws = vec![0i32; 1000];
    let mut ov = [usize::MAX; 2];
    let out = p
        .dfa_match(
            subject,
            0,
            &MatchOptions::with_options(options),
            &mut ws,
            &mut ov,
            None,
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    (out.status == MatchStatus::Matched).then_some(ov)
}

// testinput10 473 (#123): a surrogate literal compiles to its three-byte
// form (upstream's ord2utf) and matches it in an unchecked subject.
#[test]
fn surrogate_literals_compile_and_match() {
    let co = opts(UTF, EXTRA_ALLOW_SURROGATE_ESCAPES);
    let re = compile(b"\\x{d800}", &co);
    let info = re.info();
    assert_eq!(info.first_code_type, CodeUnitKind::Fixed);
    assert_eq!(info.first_code_unit, 0xed);
    assert_eq!(info.last_code_type, CodeUnitKind::Fixed);
    assert_eq!(info.last_code_unit, 0x80);
    assert_eq!(
        find(&re, b"\xed\xa0\x80", 0, NO_UTF_CHECK),
        Ok(Some([0, 3]))
    );
    // Negative: a checked subject with a surrogate is a UTF error.
    assert_eq!(
        find(&re, b"\xed\xa0\x80", 0, 0),
        Err(codes::ERROR_UTF8_ERR14)
    );

    // testinput10 476: \u and an octal escape, both surrogates.
    let re = compile(
        b"\\udfff\\o{157401}",
        &opts(UTF | ALT_BSUX, EXTRA_ALLOW_SURROGATE_ESCAPES),
    );
    let s = b"\xed\xbf\xbf\xed\xbc\x81";
    assert_eq!(find(&re, s, 0, NO_UTF_CHECK), Ok(Some([0, 6])));

    // Without the extra option a surrogate escape is still a compile error.
    let err = Regex::new(b"\\x{d800}", &opts(UTF, 0)).unwrap_err();
    assert_eq!(err.code, codes::ERROR_UNICODE_DISALLOWED_CODE_POINT);
}

// testinput5 929 and testinput7 850: \p{Cs} matches an encoded surrogate
// in an unchecked subject, in both matchers, as upstream's decoder reads
// it.
#[test]
fn encoded_surrogates_have_category_cs() {
    let co = opts(UTF, 0);
    let re = compile(b"^\\p{Cs}", &co);
    assert_eq!(
        find(&re, b"\xed\xbf\xbf", 0, NO_UTF_CHECK),
        Ok(Some([0, 3]))
    );
    assert_eq!(find(&re, b"\xc2\x9f", 0, 0), Ok(None));
    assert_eq!(
        dfa_find(b"^\\p{Cs}", &co, b"\xed\xbf\xbf", NO_UTF_CHECK),
        Some([0, 3])
    );
    assert_eq!(dfa_find(b"^\\p{Cs}", &co, b"\xc2\x9f", 0), None);
    // Backwards too: a lookbehind steps over the three bytes as one
    // character.
    let re = compile(b"(?<=\\p{Cs})x", &co);
    assert_eq!(
        find(&re, b"\xed\xa0\x80x", 0, NO_UTF_CHECK),
        Ok(Some([3, 4]))
    );
    // Negative: other ill-formed sequences still decode to nothing.
    let re = compile(b"^\\P{L}", &co);
    for bad in [&b"\xed\xa0"[..], b"\xc0\x80", b"\xf4\x90\x80\x80"] {
        assert_eq!(find(&re, bad, 0, NO_UTF_CHECK), Ok(None), "{bad:x?}");
    }
}

// testinput10 555: under MATCH_INVALID_UTF a lookbehind never steps back
// over an invalid sequence.
#[test]
fn invalid_utf_lookbehind_stops_at_invalid_sequences() {
    let re = compile(b"(?<=..)X", &opts(MATCH_INVALID_UTF, 0));
    assert_eq!(find(&re, b"AB\x80AQXYZ", 0, 0), Ok(Some([5, 6])));
    assert_eq!(find(&re, b"AB\x80AQXYZ", 5, 0), Ok(Some([5, 6])));
    assert_eq!(find(&re, b"AB\x80\x80AXYZXC", 5, 0), Ok(Some([8, 9])));
    for (s, start) in [
        (&b"AB\x80XYZ"[..], 0),
        (b"AB\x80XYZ", 3),
        (b"AB\xfeXYZ", 0),
        (b"AB\xffXYZ", 3),
        (b"AB\x80AXYZ", 0),
        (b"AB\x80AXYZ", 4),
        (b"AB\x80\x80AXYZ", 5),
    ] {
        assert_eq!(find(&re, s, start, 0), Ok(None), "{s:x?} at {start}");
    }
}

// The linear engine (design 4.4) agrees with the VM on encoded surrogates
// in an unchecked subject: classes and properties that contain
// surrogates match their three-byte forms, others do not.
#[test]
fn linear_engine_matches_encoded_surrogates_like_the_vm() {
    use cg_pcre2::linear;
    use cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR;
    let subjects: [&[u8]; 5] = [
        b"\xed\xa0\x80",
        b"\xed\xbf\xbfx",
        b"a\xed\xaf\xbf\xed\xb0\x80b",
        b"\xed\x9f\xbf",
        b"\xee\x80\x80",
    ];
    for pattern in [
        &b"^\\p{Cs}"[..],
        b"\\p{Cs}+",
        b"^[^a]",
        b"^\\P{L}+",
        b"[\\x{d7ff}-\\x{e000}]",
        b"^.",
        b"^\\p{L}",
        b"\\W",
    ] {
        let fast = compile(pattern, &opts(UTF, 0));
        let slow = compile(pattern, &opts(UTF, CG_PCRE2_EXTRA_NO_LINEAR));
        assert!(
            linear::is_linear(&fast),
            "{:?}",
            String::from_utf8_lossy(pattern)
        );
        assert!(!linear::is_linear(&slow));
        for s in subjects {
            assert_eq!(
                find(&fast, s, 0, NO_UTF_CHECK),
                find(&slow, s, 0, NO_UTF_CHECK),
                "{:?} on {s:x?}",
                String::from_utf8_lossy(pattern)
            );
        }
    }
    let re = compile(b"\\p{Cs}+", &opts(UTF, 0));
    assert_eq!(
        find(&re, b"a\xed\xaf\xbf\xed\xb0\x80b", 0, NO_UTF_CHECK),
        Ok(Some([1, 7]))
    );
}
