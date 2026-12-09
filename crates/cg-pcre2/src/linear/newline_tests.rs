//! Newlines of more than one unit (#1270): the lowering takes a pattern
//! that does not read the newline, and every call answers as the VM's,
//! whose CRLF advance skips the LF of a CRLF after a failed attempt at
//! the CR ([`Facts::crlf`], [`crlf_skips`]).

use super::*;
use crate::options::{
    ANCHORED, CG_PCRE2_EXTRA_NO_LINEAR, CompileOptions, DOLLAR_ENDONLY, DOTALL, FIRSTLINE,
    MATCH_INVALID_UTF, MULTILINE, NO_UTF_CHECK, NOTEMPTY, NOTEMPTY_ATSTART, UCP, UTF,
};
use crate::regex::MatchState;

const CRLF: u32 = 3;
const ANY: u32 = 4;
const ANYCRLF: u32 = 5;

fn compile(pattern: &[u8], options: u32, newline: u32, linear: bool) -> Option<Regex> {
    let mut co = CompileOptions::with_options(options);
    co.newline = newline;
    if !linear {
        co.extra_options = CG_PCRE2_EXTRA_NO_LINEAR;
    }
    Regex::new_tiered_up(pattern, &co).ok()
}

fn run(re: &Regex, subject: &[u8], start: usize, options: u32) -> Result<Vec<usize>, i32> {
    let mut st = MatchState::new();
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    match re.match_at(
        subject,
        start,
        &MatchOptions::with_options(options),
        &mut st,
        &mut ov,
    ) {
        Ok(o) if o.status == MatchStatus::Matched => Ok(ov),
        Ok(_) => Ok(vec![]),
        Err(e) => Err(e.code),
    }
}

/// The linear engine's own answer at `start` (`None`: it gave the call to
/// the VM).
fn linear_only(re: &Regex, subject: &[u8], start: usize) -> Option<Vec<usize>> {
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    let out = exec(
        re.program().linear()?,
        re.program().facts(),
        &LinearPrefilter::<u8>::none(),
        subject,
        start,
        &MatchOptions::default(),
        &mut Cache::default(),
        &mut ov,
    )
    .ok()??;
    Some(if out.status == MatchStatus::Matched {
        ov
    } else {
        vec![]
    })
}

/// What a newline of more than one unit lowers, and what it leaves to the
/// VM: whatever reads the newline, and FIRSTLINE.
#[test]
fn a_multi_unit_newline_lowers_what_does_not_read_it() {
    for nl in [CRLF, ANY, ANYCRLF] {
        for (p, options, lowers) in [
            (&b"(\\w+)=(\"[^\"]*\"|\\S+)"[..], UTF | UCP, true),
            (b"[\\w.+-]+@[\\w-]+(?:\\.[\\w-]+)+", UTF | UCP, true),
            (b"\\b(\\d{1,3})\\.(\\d{1,3})\\b", UTF | UCP, true),
            (b"\\s*[,;|]\\s*|\\s+", UTF | UCP, true),
            (b"(?s).x", 0, true),
            (b"a$", DOLLAR_ENDONLY, true),
            (b"^a\\z", 0, true),
            (b"\\r\\nx", 0, true),
            (b".x", 0, false),
            (b"\\Nx", 0, false),
            (b"a$", 0, false),
            (b"a\\Z", 0, false),
            (b"^a", MULTILINE, false),
            (b"a$", MULTILINE, false),
            (b"ab", FIRSTLINE, false),
        ] {
            let re = compile(p, options, nl, true).unwrap();
            assert_eq!(
                re.program().linear().is_some(),
                lowers,
                "{} newline {nl}",
                String::from_utf8_lossy(p)
            );
        }
    }
}

/// The CRLF advance: the VM fails at the CR and skips the LF, so `\sx`
/// does not match at the LF; the linear engine gives such a match to the
/// VM. With an explicit CR or LF there is no advance.
#[test]
fn a_match_at_the_lf_of_a_crlf_goes_to_the_vm() {
    for nl in [CRLF, ANY, ANYCRLF] {
        let re = compile(b"\\sx", 0, nl, true).unwrap();
        assert!(re.program().linear().unwrap().facts.crlf);
        assert_eq!(linear_only(&re, b"a\r\nx", 0), None, "newline {nl}");
        assert_eq!(run(&re, b"a\r\nx", 0, 0), Ok(vec![]), "newline {nl}");
        // From the LF itself the start offset is tried.
        assert_eq!(run(&re, b"a\r\nx", 2, 0), Ok(vec![2, 4]), "newline {nl}");
        assert_eq!(run(&re, b"a \nx", 0, 0), Ok(vec![2, 4]), "newline {nl}");
        // A match at the CR is the linear engine's.
        let re = compile(b"\\s+", 0, nl, true).unwrap();
        assert_eq!(
            linear_only(&re, b"a\r\nx", 0),
            Some(vec![1, 3]),
            "newline {nl}"
        );
        // `\n` in the pattern: no advance.
        let re = compile(b"[\\s\\n]x", 0, nl, true).unwrap();
        assert!(!re.program().linear().unwrap().facts.crlf);
        assert_eq!(run(&re, b"a\r\nx", 0, 0), Ok(vec![2, 4]), "newline {nl}");
        assert_eq!(
            linear_only(&re, b"a\r\nx", 0),
            Some(vec![2, 4]),
            "newline {nl}"
        );
    }
}

/// Every call of every pattern, at every start offset and with the match
/// options that change where a search starts or what it takes, answers as
/// the VM's, over subjects with CRs and LFs where a match could start
/// between them, empty matches at a CRLF, and invalid UTF around one.
#[test]
fn multi_unit_newlines_answer_as_the_vm() {
    let patterns: &[&[u8]] = &[
        b"\\sx",
        b"\\s+",
        b"\\s*[,;|]\\s*|\\s+",
        b"\\s*",
        b"x*",
        b"",
        b"\\vy?",
        b"[^a]x",
        b"\\Hx|\\h",
        b"(\\w+)=(\"[^\"]*\"|\\S+)",
        b"\\b\\w+\\b",
        b"\\B",
        b"(?s).x|x",
        b"(?s)\\C",
        b"\\p{Cc}x?",
        b"[[:cntrl:]]+x",
        b"\\r?\\n",
        b"[\\x00-\\x0c]x",
        b"^\\s",
        b"x$",
    ];
    let subjects: &[&[u8]] = &[
        b"",
        b"\r\n",
        b"\n\r",
        b"a\r\nx",
        b"\r\nx",
        b"\r\r\nx",
        b"\n\r\nx",
        b"x\r\n\r\nx",
        b"a=b\r\nc=d \"e f\"",
        b"\r\n\r\n",
        "\u{e9}\r\nx\u{85}x".as_bytes(),
        b"\xff\r\nx",
        b"\r\n\xc3",
        b"\xc3\r\nx",
    ];
    let mut lin_answers = 0;
    for nl in [CRLF, ANY, ANYCRLF] {
        for &copts in &[0, UTF, UTF | UCP, UTF | MATCH_INVALID_UTF, DOTALL] {
            for p in patterns {
                let (Some(re), Some(vm)) =
                    (compile(p, copts, nl, true), compile(p, copts, nl, false))
                else {
                    continue;
                };
                for s in subjects {
                    let valid = core::str::from_utf8(s).is_ok();
                    for start in 0..=s.len() {
                        for &mopts in &[0, NOTEMPTY_ATSTART, NOTEMPTY, ANCHORED, NO_UTF_CHECK] {
                            if mopts == NO_UTF_CHECK && (copts & UTF == 0 || !valid) {
                                continue;
                            }
                            let got = run(&re, s, start, mopts);
                            let want = run(&vm, s, start, mopts);
                            assert_eq!(
                                got,
                                want,
                                "/{}/ {copts:#x} newline {nl} on {s:?} at {start}, options {mopts:#x}",
                                String::from_utf8_lossy(p)
                            );
                            if mopts == 0 && (copts & UTF == 0 || valid) {
                                if let Some(l) = linear_only(&re, s, start) {
                                    lin_answers += 1;
                                    assert_eq!(
                                        Ok(l),
                                        want,
                                        "/{}/ {copts:#x} newline {nl} on {s:?} at {start}, linear",
                                        String::from_utf8_lossy(p)
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(
        lin_answers > 1000,
        "the linear engine answered {lin_answers} calls"
    );
}

/// The one-pass table's NFA is read from the VM's program under a newline
/// of more than one unit too (OP1 item 8), with nothing that reads it.
#[test]
fn the_vm_program_is_read_under_a_multi_unit_newline() {
    for nl in [CRLF, ANY, ANYCRLF] {
        let re = compile(b"(\\d+)-(\\d+)", 0, nl, true).unwrap();
        let lin = re.program().linear().unwrap();
        assert!(lin.vm_nfa().is_some(), "newline {nl}");
        assert_eq!(run(&re, b"a\r\n12-34", 0, 0), Ok(vec![3, 8, 3, 5, 6, 8]));
    }
}
