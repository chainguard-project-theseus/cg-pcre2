//! The subject's UTF-8 check through `Regex::match_at` (what `pcre2_match`
//! calls) after the standard-library fast path (#189): an invalid subject
//! gets upstream's `UTF8_ERRn` code and offset from both the backtracking
//! VM and the linear engine (design 4.4), with valid prefixes long enough
//! that the fast path finds the error region.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::linear::{is_linear, runs_linear};
use cg_pcre2::options::{CG_PCRE2_EXTRA_NO_LINEAR, NO_UTF_CHECK, UTF};
use cg_pcre2::{CompileOptions, MatchError, MatchOptions, MatchState, MatchStatus, Regex};

fn compile(pattern: &[u8], extra: u32) -> Regex {
    let mut co = CompileOptions::with_options(UTF);
    co.extra_options = extra;
    Regex::new(pattern, &co)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)))
}

fn run(re: &Regex, subject: &[u8], start: usize, options: u32) -> Result<bool, MatchError> {
    let mut ov = [usize::MAX; 2];
    let mut st = MatchState::new();
    re.match_at(
        subject,
        start,
        &MatchOptions::with_options(options),
        &mut st,
        &mut ov,
    )
    .map(|out| out.status == MatchStatus::Matched)
}

/// One invalid tail per `UTF8_ERRn`, with the offset of the bad character
/// within it.
const TAILS: &[(&[u8], i32, usize)] = &[
    (b"ab\xc2", codes::ERROR_UTF8_ERR1, 2),
    (b"ab\xe0", codes::ERROR_UTF8_ERR2, 2),
    (b"\xf0", codes::ERROR_UTF8_ERR3, 0),
    (b"\xf8", codes::ERROR_UTF8_ERR4, 0),
    (b"\xfc", codes::ERROR_UTF8_ERR5, 0),
    (b"a\xc2a", codes::ERROR_UTF8_ERR6, 1),
    (b"a\xe2\x82a", codes::ERROR_UTF8_ERR7, 1),
    (b"a\xf0\x9f\x98a", codes::ERROR_UTF8_ERR8, 1),
    (b"\xf8\x88\x80\x80a", codes::ERROR_UTF8_ERR9, 0),
    (b"\xfc\x84\x80\x80\x80a", codes::ERROR_UTF8_ERR10, 0),
    (b"\xfb\xbf\xbf\xbf\xbf", codes::ERROR_UTF8_ERR11, 0),
    (b"\xfd\xbf\xbf\xbf\xbf\xbf", codes::ERROR_UTF8_ERR12, 0),
    (b"\xf4\x90\x80\x80", codes::ERROR_UTF8_ERR13, 0),
    (b"\xed\xbf\xbf", codes::ERROR_UTF8_ERR14, 0),
    (b"\xc1\xbf", codes::ERROR_UTF8_ERR15, 0),
    (b"\xe0\x9f\xbf", codes::ERROR_UTF8_ERR16, 0),
    (b"\xf0\x8f\xbf\xbf", codes::ERROR_UTF8_ERR17, 0),
    (b"\xf8\x87\xbf\xbf\xbf", codes::ERROR_UTF8_ERR18, 0),
    (b"\xfc\x83\xbf\xbf\xbf\xbf", codes::ERROR_UTF8_ERR19, 0),
    (b"\xc3\xa9\xbf", codes::ERROR_UTF8_ERR20, 2),
    (b"\xc3\xa9\xff", codes::ERROR_UTF8_ERR21, 2),
];

#[test]
fn invalid_subjects_get_the_same_error_from_the_vm_and_the_linear_engine() {
    let prefixes: Vec<Vec<u8>> = [0, 1, 15, 16, 31, 32, 33, 100]
        .iter()
        .flat_map(|&n| {
            [
                vec![b'x'; n],
                "\u{e9}\u{4e2d}\u{1f600}".repeat(n).into_bytes(),
            ]
        })
        .collect();
    for pattern in [&b"q"[..], b"\\w+z", b"[^\\d]\\d"] {
        let linear = compile(pattern, 0);
        let vm = compile(pattern, CG_PCRE2_EXTRA_NO_LINEAR);
        assert!(is_linear(&linear), "{:?}", String::from_utf8_lossy(pattern));
        assert!(!is_linear(&vm));
        assert!(runs_linear(&linear, &MatchOptions::with_options(0)));
        for prefix in &prefixes {
            for &(tail, code, offset) in TAILS {
                // Text after the error, except where the error is a
                // truncation at the end (ERR1..ERR5).
                let after: &[u8] = if code >= codes::ERROR_UTF8_ERR5 {
                    &[]
                } else {
                    "ok \u{e9}".as_bytes()
                };
                let subject = [prefix.as_slice(), tail, after].concat();
                let want = Err(MatchError {
                    code,
                    offset: prefix.len() + offset,
                });
                // From the start, and from the last boundary before the
                // error (no lookbehind: nothing before it is checked).
                for start in [0, prefix.len()] {
                    assert_eq!(run(&vm, &subject, start, 0), want, "VM {subject:x?}");
                    assert_eq!(
                        run(&linear, &subject, start, 0),
                        want,
                        "linear {subject:x?}"
                    );
                }
                // NO_UTF_CHECK is unchanged: no error, the same result.
                assert_eq!(
                    run(&vm, &subject, 0, NO_UTF_CHECK).is_ok(),
                    run(&linear, &subject, 0, NO_UTF_CHECK).is_ok(),
                );
                assert!(run(&vm, &subject, 0, NO_UTF_CHECK).is_ok());
            }
            // A valid subject is not an error.
            let valid = [prefix.as_slice(), b"ok"].concat();
            assert!(run(&vm, &valid, 0, 0).is_ok());
            assert!(run(&linear, &valid, 0, 0).is_ok());
        }
    }
}
