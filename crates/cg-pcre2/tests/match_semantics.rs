//! Matching bugs found by the differential fuzzer (#198) against
//! libpcre2 10.49: (*SKIP:NAME) and marks (#244, #258), partial matching on
//! a back reference to an unset group (#257), multiline `^` with
//! MATCH_INVALID_UTF and a variable newline (#259), the match limit
//! (#240, #288), (*ACCEPT) reached by a call into an assertion (#239,
//! ABI-018), an invalid UTF-8 lead byte before a newline (#279), and
//! partial matching at repeats of any-code-unit items (#280) and of `\R`
//! (#281), partial MATCH_WORD on the empty subject (#300),
//! (*SKIP:NAME) names with a NUL (#315), quantified (*ACCEPT) (#338), the
//! recursion loop check (#341), the rc after a recursion return list
//! (#337, ABI-023), what a failing
//! repeat counts for the recursion loop check (#430), and an unrepeated
//! caseless character (#549), and a lookbehind
//! holding a conditional group without a "no" branch (#408), and the
//! Unicode word test of `[[:<:]]` under UCP with ASCII_BSW (#1743), and
//! `(*ACCEPT)` in a lookbehind compiled per branch (#2075), and a refused
//! `(*ACCEPT)` in a loop under `NOTEMPTY` (#2069); and the grammar
//! fuzzer's uncounted class runs (#316). Each expected result was checked with
//! PCRE2 10.49's `pcre2test` or its C API (for #239, with Perl).
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::dfa::dfa_match;
use cg_pcre2::options::DISABLE_RECURSELOOP_CHECK;
use cg_pcre2::options::{
    ALT_CIRCUMFLEX, ANCHORED, CASELESS, DOTALL, ENDANCHORED, EXTENDED, EXTRA_MATCH_WORD, FIRSTLINE,
    MATCH_INVALID_UTF, MULTILINE, NOTBOL, PARTIAL_HARD, PARTIAL_SOFT, UCP, UNGREEDY, UTF,
};
use cg_pcre2::options::{CodeUnitKind, EXTRA_ASCII_BSW, EXTRA_TURKISH_CASING, NOTEMPTY_ATSTART};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};

/// `PCRE2_NEWLINE_ANY` and `PCRE2_NEWLINE_ANYCRLF`.
const NEWLINE_ANY: u32 = 4;
const NEWLINE_ANYCRLF: u32 = 5;

/// What a match call returned: group 0 of a match, pair 0 of a partial
/// match, or no match, with the mark `pcre2_get_mark` reports.
#[derive(Clone, Debug, PartialEq, Eq)]
enum R {
    M(usize, usize, Option<&'static str>),
    P(usize, usize),
    No(Option<&'static str>),
}

use R::{M, No, P};

fn compile_with(pattern: &[u8], options: CompileOptions) -> Regex {
    match Regex::new(pattern, &options) {
        Ok(re) => re,
        Err(e) => panic!("{pattern:?}: {e:?}"),
    }
}

fn run(re: &Regex, subject: &[u8], options: u32) -> R {
    let mut ov = [usize::MAX; 20];
    let mut st = MatchState::new();
    let out = re
        .match_at(
            subject,
            0,
            &MatchOptions::with_options(options),
            &mut st,
            &mut ov,
        )
        .unwrap_or_else(|e| panic!("{subject:?}: {e:?}"));
    let mark = out.mark.and_then(|i| re.mark(i)).map(|m| {
        let s = String::from_utf8(m.to_vec()).unwrap_or_default();
        &*Box::leak(s.into_boxed_str())
    });
    match out.status {
        MatchStatus::Matched => M(ov[0], ov[1], mark),
        MatchStatus::Partial => P(ov[0], ov[1]),
        MatchStatus::NoMatch => No(mark),
    }
}

fn check(pattern: &str, options: u32, subject: &[u8], match_options: u32, want: R) {
    let re = compile_with(pattern.as_bytes(), CompileOptions::with_options(options));
    assert_eq!(
        run(&re, subject, match_options),
        want,
        "{pattern:?} on {subject:?}"
    );
}

/// #244: (*SKIP:NAME) finds a mark set inside a completed atomic group.
#[test]
fn skip_name_sees_mark_in_atomic_group() {
    check(r"^(?:(?>a(*:m))(*SKIP:m)x|.*)$", 0, b"ab", 0, No(Some("m")));
    check(r"^(?:(?>a(*:m))(*SKIP:m)x|.*)", 0, b"ab", 0, No(Some("m")));
    check(r"^(?:a(*:m)(*SKIP:m)x|.*)$", 0, b"ab", 0, No(Some("m")));
}

/// #258: after an anchored no match in which a (*SKIP:NAME) found no
/// mark, no mark is reported.
#[test]
fn skip_name_unmatched_no_mark() {
    check(r"^(?:a(*SKIP:m)x|a(*:n)d)", 0, b"aa", 0, No(None));
    check(r"^(?:(*SKIP:m)x|a(*:n)(*SKIP:n)d)", 0, b"aa", 0, No(None));
    check(
        r"^(?:a(*SKIP:m)x|ac(*:n)(*SKIP:n)d|ac)$",
        0,
        b"acacd",
        0,
        No(None),
    );
    check(r"^(?:ac(*:n)(*SKIP:n)d|ac)$", 0, b"acacd", 0, No(Some("n")));
}

/// #244, #258: upstream re-runs an attempt whose (*SKIP:NAME) found no
/// mark only when the search goes on: not when it is anchored (by `^`, by
/// PCRE2_ANCHORED at compile or match time), nor under PCRE2_FIRSTLINE at
/// a newline. Unanchored, a completed atomic group hides its marks.
#[test]
fn skip_name_unmatched_rerun_rules() {
    let pat = r"(?:a(*SKIP:m)x|a(*:n)d)";
    check(pat, ANCHORED, b"aa", 0, No(None));
    check(pat, 0, b"aa", ANCHORED, No(None));
    check(pat, MULTILINE, b"aa", 0, No(Some("n")));
    check(
        r"^(?:a(*SKIP:m)x|a(*:n)d)",
        MULTILINE,
        b"aa",
        0,
        No(Some("n")),
    );
    check(r"\Ga(*SKIP:m)x|a(*:n)d", 0, b"aa", 0, No(Some("n")));
    check(pat, FIRSTLINE, b"aa", 0, No(Some("n")));
    check(r"(?:(*SKIP:m)x|(*:n)\nd)", FIRSTLINE, b"\nd", 0, No(None));
    check(r"(?:(*SKIP:m)x|(*:n)\nd)", 0, b"\nd", 0, M(0, 2, Some("n")));
    check(r"(?>a(*:m))(*SKIP:m)x|.", 0, b"ab", 0, M(0, 1, None));
    check(r"a(*:m)(*SKIP:m)x|.", 0, b"ab", 0, M(1, 2, None));
    // The ignore count carries into the next MATCH_INVALID_UTF fragment.
    let opts = ANCHORED | UTF | MATCH_INVALID_UTF;
    check(pat, opts, b"aa\xffad", 0, M(3, 5, Some("n")));
    check(pat, opts, b"ax\xffad", 0, M(0, 2, None));
}

/// #1949: a (*SKIP:NAME) that finds no mark after an earlier one acted
/// with its skip confined (by a negative lookaround, a negative assertion
/// condition or a called group) re-runs the attempt ignoring both, so the
/// re-run can take another path. Each row was checked with libpcre2-8
/// 10.49's C API (Wolfi's libpcre2-8-0-10.49-r4).
#[test]
fn skip_name_unmatched_after_a_confined_skip_reruns() {
    use cg_pcre2::options::NO_START_OPTIMIZE;
    let neg = r"(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)";
    let behind = r"ac(?<!(*:A)a(*SKIP:A)b|ac)(?:(*SKIP:A)z|)";
    let cond = r"(?(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)|x)";
    let call = r"(?:(?&g)c(*COMMIT)(*F)|a)(?:c(*SKIP:A)z|c)(?(DEFINE)(?<g>(*:A)a(*SKIP:A)b|a))";
    for copts in [0, NO_START_OPTIMIZE] {
        check(neg, copts, b"ac", 0, No(Some("A")));
        check(neg, copts, b"xac", 0, No(Some("A")));
        check(behind, copts, b"ac", 0, No(Some("A")));
        check(cond, copts, b"ac", 0, No(Some("A")));
        check(call, copts, b"ac", 0, No(Some("A")));
    }
    // The control: a positive lookahead's skip is not confined.
    check(
        r"(?=(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)",
        0,
        b"ac",
        0,
        No(Some("A")),
    );
    // Anchored, there is no re-run: no match, as before.
    check(neg, 0, b"ac", ANCHORED, No(Some("A")));
    check(neg, 0, b"xac", ANCHORED, No(None));
    check(cond, 0, b"ac", ANCHORED, No(Some("A")));
    check(call, 0, b"ac", ANCHORED, No(Some("A")));
    // FIRSTLINE re-runs away from a newline.
    check(neg, FIRSTLINE, b"ac", 0, No(Some("A")));
    check(neg, FIRSTLINE, b"ac\nac", 0, No(Some("A")));
    check(neg, FIRSTLINE, b"\nac", 0, No(Some("A")));
    // Partial matching: the first run's partial match is the answer.
    check(neg, 0, b"ac", PARTIAL_SOFT, P(0, 2));
    check(neg, 0, b"a", PARTIAL_SOFT, P(0, 1));
    check(neg, 0, b"a", PARTIAL_HARD, P(0, 1));
    let neg_d = format!("{neg}d");
    check(&neg_d, 0, b"ac", PARTIAL_SOFT, P(0, 2));
    check(&neg_d, 0, b"ac", PARTIAL_HARD, P(0, 2));
    // After a forward (*SKIP), and with an ignore count carried (#88).
    let fwd = format!("x(*SKIP)y|{neg}");
    for copts in [0, NO_START_OPTIMIZE] {
        check(&fwd, copts, b"xac", 0, No(Some("A")));
        check(
            r"a(*SKIP)c(*SKIP:A)z|(?!(*:A)c(*SKIP:A)d|cx)c(?:x(*SKIP:A)z|x)",
            copts,
            b"acx",
            0,
            No(Some("A")),
        );
    }
    // Nested lookarounds.
    check(
        r"(?=(?!(*:A)a(*SKIP:A)b|ac))a(?:c(*SKIP:A)z|c)",
        0,
        b"ac",
        0,
        No(Some("A")),
    );
    check(
        r"(?!(?!(*:A)a(*SKIP:A)b|ac)x)a(?:c(*SKIP:A)z|c)",
        0,
        b"ac",
        0,
        M(0, 2, None),
    );
    check(
        r"(?!x|(?=(*:A)a(*SKIP:A)b|ac)y)a(?:c(*SKIP:A)z|c)",
        0,
        b"ac",
        0,
        M(0, 2, None),
    );
    // Two failing (*SKIP:NAME)s, and one reached in a loop.
    check(
        r"(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c(*SKIP:A)y|c)",
        0,
        b"ac",
        0,
        No(Some("A")),
    );
    let looped = r"(?:(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c))";
    check(&format!("{looped}+"), 0, b"acac", 0, No(Some("A")));
    check(&format!("{looped}{{2}}"), 0, b"acac", 0, No(Some("A")));
    check(&format!("{looped}{{2}}"), 0, b"acacac", 0, No(Some("A")));
    check(&format!("{looped}*$"), 0, b"acac", 0, M(4, 4, None));
    // The re-run takes another branch.
    check(&format!("{neg}|ac"), 0, b"ac", 0, M(0, 2, None));
    check(&format!("{neg}|."), 0, b"ac", 0, M(0, 1, None));
    // Another name fails after the confined one: both are ignored.
    check(
        r"(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:B)z|c)",
        0,
        b"ac",
        0,
        No(Some("A")),
    );
    check(
        r"(?!(*:B)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)",
        0,
        b"ac",
        0,
        No(Some("B")),
    );
}

/// #1949: the re-run under PCRE2_MATCH_INVALID_UTF, in the lazy first
/// fragment (`ac\xff`, `ac\xffac`) and in later ones, and each run's
/// fresh match count: libpcre2-8 10.49 answers with a limit of 7, which
/// each run of the attempt at 0 fits within but the two together do not,
/// and errs with 6. Checked with libpcre2-8 10.49's C API.
#[test]
fn skip_name_rerun_invalid_utf_and_match_limit() {
    let neg = r"(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)";
    let or_dot = format!("{neg}|.");
    let opts = UTF | MATCH_INVALID_UTF;
    for subject in [
        &b"\xffac"[..],
        b"x\xffac",
        b"ac\xffac",
        b"\xffxac",
        b"ac\xff",
        b"\xffac\xff",
    ] {
        check(neg, opts, subject, 0, No(Some("A")));
    }
    check(&or_dot, opts, b"\xffac", 0, M(1, 2, None));
    check(&or_dot, opts, b"x\xffac", 0, M(0, 1, None));
    check(&or_dot, opts, b"ac\xffac", 0, M(0, 1, None));
    check(&or_dot, opts, b"\xffxac", 0, M(1, 2, None));
    check(&or_dot, opts, b"ac\xff", 0, M(0, 1, None));
    check(&or_dot, opts, b"\xffac\xff", 0, M(1, 2, None));
    // The re-run while the lazy search's horizon is still live: the
    // invalid unit is past the first 64-unit chunk the horizon validates
    // before the attempt at 0. With `|ac\w*+` the re-run reads on to it
    // and matches up to it.
    let far = format!("{neg}|ac\\w*+");
    let skip_far = r"(?!(*:A)a(*SKIP:A)b|a)a\w*+(*SKIP:A)z|a";
    let x100 = "x".repeat(100);
    for tail in [&b"\xff"[..], b"\xffac", b" ac\xff"] {
        let subject = [b"ac", x100.as_bytes(), tail].concat();
        check(neg, opts, &subject, 0, No(Some("A")));
        check(&or_dot, opts, &subject, 0, M(0, 1, None));
        check(&far, opts, &subject, 0, M(0, 102, None));
        check(skip_far, opts, &subject, 0, M(0, 1, None));
    }
    let subject = [b"a", x100.as_bytes(), b" \xff"].concat();
    check(skip_far, opts, &subject, 0, M(0, 1, None));
    check(neg, opts, &subject, 0, No(None));
    let looped = r"(?:(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c))+";
    for pattern in [neg.as_bytes(), looped.as_bytes()] {
        for subject in [&b"ac"[..], b"acacac"] {
            assert_eq!(with_limit(pattern, 0, subject, 7), Ok(false));
            assert_eq!(
                with_limit(pattern, 0, subject, 6),
                Err(codes::ERROR_MATCHLIMIT)
            );
        }
    }
}

/// #257: a back reference to an unset group at the subject's end is a
/// partial match.
#[test]
fn partial_backref_to_unset_group() {
    for ps in [PARTIAL_SOFT, PARTIAL_HARD] {
        check(r"(\1)", 0, b"", ps, P(0, 0));
        check(r"((?+1)(\1))", 0, b"", ps, P(0, 0));
        check(r"((?+1)(\1))", 0, b"a", ps, P(1, 1));
        check(r"(?1)(\1)", 0, b"", ps, P(0, 0));
        check(r"((?2)(\1))", 0, b"", ps, P(0, 0));
    }
}

/// #259: multiline ^ after a stray continuation byte that follows a
/// newline, with MATCH_INVALID_UTF and a variable newline convention.
#[test]
fn invalid_utf_multiline_circumflex_after_newline() {
    let opts = MATCH_INVALID_UTF | MULTILINE;
    let with_nl = |pattern: &str, nl: u32, subject: &[u8], want: R| {
        let mut o = CompileOptions::with_options(opts);
        if nl != 0 {
            o.newline = nl;
        }
        let re = compile_with(pattern.as_bytes(), o);
        assert_eq!(run(&re, subject, 0), want, "{pattern:?} on {subject:?}");
    };
    with_nl("^b", NEWLINE_ANY, b"a\n\x80b", M(3, 4, None));
    with_nl("^b", NEWLINE_ANYCRLF, b"a\n\x80b", M(3, 4, None));
    with_nl("(*ANY)^b", 0, b"a\n\x80b", M(3, 4, None));
    with_nl("^b", NEWLINE_ANY, b"a\n\x80\x80b", M(4, 5, None));
    with_nl("^$", NEWLINE_ANY, b"xy\x0b\x80\x0d", M(4, 4, None));
    // The character stepped back to is read as upstream reads it, so an
    // overlong newline counts too.
    with_nl("^b", NEWLINE_ANY, b"\xc0\x8a\x80b", M(3, 4, None));
    with_nl("^b", NEWLINE_ANY, b"\xe0\x80\x8a\x80b", M(4, 5, None));
    with_nl("^b", NEWLINE_ANY, b"\xe2\x80\xa8\x80b", M(4, 5, None));
    with_nl("^b", NEWLINE_ANY, b"\xc2\x85\x80b", M(3, 4, None));
    with_nl("^\n", NEWLINE_ANY, b"\xc0\nb", M(1, 2, None));
    with_nl("^b", NEWLINE_ANYCRLF, b"\xc0\x8d\x80b", M(3, 4, None));
    with_nl("^b", NEWLINE_ANYCRLF, b"\xc2\x85\x80b", No(None));
    with_nl("^b", NEWLINE_ANY, b"a\x80b", No(None));
    with_nl("^b", 0, b"a\n\x80b", No(None));
    let re = compile_with(b"^b", {
        let mut o = CompileOptions::with_options(opts);
        o.newline = NEWLINE_ANY;
        o
    });
    assert_eq!(run(&re, b"a\n\x80b", NOTBOL), M(3, 4, None));
    // The start-of-line skip is off; the anchor alone decides.
    let mut o = CompileOptions::with_options(opts);
    o.newline = NEWLINE_ANY;
    o.optimization_flags = 0;
    let re = compile_with(b"^b", o);
    assert_eq!(run(&re, b"a\n\x80b", 0), M(3, 4, None));
}

/// #257: a reference repeated from zero is skipped when its group is
/// unset, with no partial match; other repeats, and a repeated group
/// around the reference, check for one.
#[test]
fn partial_repeated_backref_to_unset_group() {
    for ps in [PARTIAL_SOFT, PARTIAL_HARD] {
        check(r"(x)?a\1*", 0, b"a", ps, M(0, 1, None));
        check(r"(x)?a\1?", 0, b"a", ps, M(0, 1, None));
        check(r"(x)?a\1{0,3}", 0, b"a", ps, M(0, 1, None));
        check(r"(x)?a\1*+", 0, b"a", ps, M(0, 1, None));
        check(r"(x)?a\1+", 0, b"a", ps, P(0, 1));
        check(r"(x)?a\1", 0, b"a", ps, P(0, 1));
        check(r"(?i)(x)?a\1", 0, b"a", ps, P(0, 1));
        check(r"(x)?a(?:\1)*", 0, b"a", PARTIAL_HARD, P(0, 1));
        check(r"(x)?a(?:\1b)?", 0, b"a", PARTIAL_HARD, P(0, 1));
        check(r"(?J)(?<n>x)?(?<n>y)?a\k<n>*", 0, b"a", ps, M(0, 1, None));
    }
    // Set groups still repeat.
    check(r"(x)?a\1*", 0, b"xaxx", 0, M(0, 4, None));
    check(r"(x)?a\1*", 0, b"a", 0, M(0, 1, None));
}

/// Runs `pattern` on `subject` with `match_limit`: `Ok(true)` for a match,
/// `Ok(false)` for no match, or the error code.
fn with_limit(pattern: &[u8], options: u32, subject: &[u8], limit: u32) -> Result<bool, i32> {
    let re = compile_with(pattern, CompileOptions::with_options(options));
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = limit;
    let mut ov = [0usize; 30];
    re.match_at(subject, 0, &mo, &mut MatchState::new(), &mut ov)
        .map(|o| o.status == MatchStatus::Matched)
        .map_err(|e| e.code)
}

/// #240: chains of repeats count about as many match calls as upstream's
/// interpreter (`find_limits`). A loop iteration costs one call, not one
/// for its frame and one for its jump back, and a possessive `\R` or `\X`
/// repeat (here auto-possessified) costs no call for an atomic group.
/// Upstream's minimum limits: 7803, 2538 and 187.
#[test]
fn match_limit_repeat_chains() {
    let chain = br"(*NO_START_OPT)\D+\C+\C\w+\C.+\C\R+!";
    let subject = [b'r'; 24];
    assert_eq!(with_limit(chain, 0, &subject, 7803), Ok(false));
    assert_eq!(
        with_limit(chain, 0, &subject, 7000),
        Err(codes::ERROR_MATCHLIMIT)
    );
    // The general loop of a greedy \X+ still counts more than upstream's
    // single-item repeat (ABI-004), but well within twice as much.
    let ext = br"(*NO_START_OPT)\X+\D\X+\d\X+\S\X+\s\X+\W\X+\w\X+.\X+\R";
    assert_eq!(with_limit(ext, 0, &b"a1 ".repeat(8), 3807), Ok(false));
    let scs = br"(*NO_START_OPT)(\b\w{3,}+\b)(*scs:(1)\W*+(?:((.)\W*+(?2)+\W*\3|)|((.)\W*+(?4)\W*+\5|\W*+.\W*+))\W*+;)";
    let opts = UCP | UNGREEDY | CASELESS | ALT_CIRCUMFLEX;
    let subject = b"abcdefg gfedcbaxabcdefgfedcbab";
    assert_eq!(with_limit(scs, opts, subject, 280), Ok(false));
}

/// #239 (ABI-018): (*ACCEPT) in a group inside an assertion, run through a
/// subroutine call from outside it, ends the call, where libpcre2 leaks
/// its internal -999.
#[test]
fn accept_in_called_assertion_group() {
    for pattern in [r"(?1)(?=(b(*ACCEPT)))", r"(?1)(?*(b(*ACCEPT)))"] {
        let re = compile_with(pattern.as_bytes(), CompileOptions::default());
        assert_eq!(run(&re, b"b", 0), No(None), "{pattern}");
        let mut ov = [usize::MAX; 6];
        let out = re
            .match_at(
                b"xbb",
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{pattern}: {e:?}"));
        assert_eq!(out.status, MatchStatus::Matched, "{pattern}");
        assert_eq!(ov, [1, 2, 2, 3, usize::MAX, usize::MAX], "{pattern}");
    }
}

/// #1731 (ABI-018): every assertion kind, on `b` and `xbb`. libpcre2
/// 10.49's JIT gives these answers for the four atomic kinds (it does not
/// JIT-compile the two non-atomic ones); its interpreter returns -999 on
/// both subjects for all six.
#[test]
fn accept_in_called_assertion_group_every_kind() {
    const U: usize = usize::MAX;
    /// The ovector of a match, or `None` for no match.
    type Ov = Option<[usize; 4]>;
    // (pattern, answer on `b`, answer on `xbb`).
    let rows: [(&str, Ov, Ov); 6] = [
        (r"(?1)(?=(b(*ACCEPT)))", None, Some([1, 2, 2, 3])),
        (
            r"(?1)(?!(b(*ACCEPT)))",
            Some([0, 1, U, U]),
            Some([2, 3, U, U]),
        ),
        (
            r"(?1)(?<=(b(*ACCEPT)))",
            Some([0, 1, 0, 1]),
            Some([1, 2, 1, 2]),
        ),
        (r"(?1)(?<!(b(*ACCEPT)))", None, None),
        (r"(?1)(?*(b(*ACCEPT)))", None, Some([1, 2, 2, 3])),
        (
            r"(?1)(?<*(b(*ACCEPT)))",
            Some([0, 1, 0, 1]),
            Some([1, 2, 1, 2]),
        ),
    ];
    for (pattern, on_b, on_xbb) in rows {
        let re = compile_with(pattern.as_bytes(), CompileOptions::default());
        for (subject, want) in [(&b"b"[..], on_b), (&b"xbb"[..], on_xbb)] {
            let mut ov = [U; 4];
            let out = re
                .match_at(
                    subject,
                    0,
                    &MatchOptions::default(),
                    &mut MatchState::new(),
                    &mut ov,
                )
                .unwrap_or_else(|e| panic!("{pattern}: {e:?}"));
            match want {
                None => assert_ne!(out.status, MatchStatus::Matched, "{pattern} {subject:?}"),
                Some(w) => {
                    assert_eq!(out.status, MatchStatus::Matched, "{pattern} {subject:?}");
                    assert_eq!(ov, w, "{pattern} {subject:?}");
                }
            }
        }
    }
}

/// #2432 (ABI-018): the call into the (*ACCEPT) group is made inside
/// another assertion. The call returns and the calling assertion goes on,
/// so `\d` must still match. libpcre2 10.49's JIT gives these answers; its
/// interpreter ends the calling assertion instead and matches both
/// subjects at 0..0 with group 1 unset and group 2 at 0..1.
#[test]
fn accept_in_assertion_group_called_from_assertion() {
    const U: usize = usize::MAX;
    let pattern = r"(?=((?2))\d)(?=(a(*ACCEPT)))";
    let re = compile_with(pattern.as_bytes(), CompileOptions::default());
    // (subject, ovector of the match, or `None` for no match).
    let rows: [(&[u8], Option<[usize; 6]>); 2] = [(b"ab", None), (b"a1", Some([0, 0, 0, 1, 0, 1]))];
    for (subject, want) in rows {
        let mut ov = [U; 6];
        let out = re
            .match_at(
                subject,
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{subject:?}: {e:?}"));
        match want {
            None => assert_ne!(out.status, MatchStatus::Matched, "{subject:?}"),
            Some(w) => {
                assert_eq!(out.status, MatchStatus::Matched, "{subject:?}");
                assert_eq!(ov, w, "{subject:?}");
            }
        }
    }
}

/// #279: with MATCH_INVALID_UTF and the ANY or ANYCRLF newline, the check
/// for a newline before a position reads an invalid lead byte and the
/// byte after it as one character, unchecked, as upstream's
/// `was_newline` does: `\xc0\r` is U+000D and `\xc0K` U+000B.
#[test]
fn invalid_utf_lead_byte_before_newline() {
    let with_nl = |pattern: &str, options: u32, nl: u32, subject: &[u8], want: R| {
        let mut o = CompileOptions::with_options(MATCH_INVALID_UTF | options);
        o.newline = nl;
        let re = compile_with(pattern.as_bytes(), o);
        assert_eq!(run(&re, subject, 0), want, "{pattern:?} on {subject:?}");
    };
    with_nl("^$", MULTILINE, NEWLINE_ANYCRLF, b"\xc0\r", M(1, 1, None));
    with_nl("^$", MULTILINE, NEWLINE_ANY, b"\xc0\r", M(1, 1, None));
    // The start-of-line optimization of `.*` skips to after the newline.
    with_nl(".*K", ENDANCHORED, NEWLINE_ANY, b"\xc0K", M(1, 2, None));
    with_nl("^K", MULTILINE, NEWLINE_ANY, b"\xc0K", M(1, 2, None));
    // K is not a newline under ANYCRLF, nor under LF.
    with_nl("^K", MULTILINE, NEWLINE_ANYCRLF, b"\xc0K", No(None));
    with_nl("^K", MULTILINE, 2, b"\xc0K", No(None));
}

/// #280: upstream's `OP_ALLANY` repeat (outside UTF mode: `\C`, dotall
/// `.`, `\p{Any}`, a class of every byte) checks its minimum against the
/// units left before taking any, with the partial check at the current
/// position; `OP_ANYBYTE` (`\C` in UTF mode) makes none. So too few units
/// is no match unless something was inspected before (or the pattern can
/// match empty or looks behind). (`\C` no longer compiles in UTF mode,
/// ABI-031.)
#[test]
fn partial_any_unit_repeat_minimum() {
    let ps = PARTIAL_SOFT;
    check(r"\C{4},a", 0, b"d", ps, No(None));
    check(r".{4},a", DOTALL, b"d", ps, No(None));
    check(r"[\x00-\xff]{4},a", 0, b"d", ps, No(None));
    check(r"\p{Any}{4},a", 0, b"d", ps, No(None));
    // Something inspected before the repeat, or `\A` (a lookbehind of
    // one), makes it partial.
    check(r" \C+", 0, b" ", ps, P(0, 1));
    check(r"a\C{3}", 0, b"ab", ps, P(0, 2));
    check(r"\C{2}\A", 0, b"a", ps, P(0, 1));
    // A class that misses a byte is not `OP_ALLANY`: it takes the run.
    check(r"[^\x00]{4},a", 0, b"d", ps, P(0, 1));
    // Enough units: as before.
    check(r"\C{2}", 0, b"ab", ps, M(0, 2, None));
    check(r"a\C{2}", 0, b"ab", PARTIAL_HARD, P(0, 2));
}

/// #281: a `\R` repeat (upstream's repeated `OP_ANYNL`) takes a CR at the
/// end without the partial check a single `\R` makes there; past the
/// minimum, a greedy run stops after such a CR, before checking the end.
/// `\R{1,n}` starts with a single `\R`, as upstream compiles it.
#[test]
fn partial_hard_bsr_repeat_ending_in_cr() {
    let ph = PARTIAL_HARD;
    check(r"\R+?", 0, b"\r", ph, M(0, 1, None));
    check(r"\R+", UNGREEDY, b"\r", ph, M(0, 1, None));
    check(r"\R+", 0, b"\n\r", ph, M(0, 2, None));
    check(r"\R*", 0, b"\r", ph, M(0, 1, None));
    check(r"\R++", 0, b"\n\r", ph, M(0, 2, None));
    check(r"\R{2}", 0, b"\n\r", ph, M(0, 2, None));
    check(
        r"\R+",
        UTF,
        b"\t\x0e\xc2\x84\xc2\x86\xc2\x85\n\x0b\x0c\r",
        ph,
        M(6, 12, None),
    );
    // The end is checked for the next count, or by a single `\R`.
    check(r"\R+", 0, b"\r", ph, P(0, 1));
    check(r"\R{2,}", 0, b"\n\r", ph, P(0, 2));
    check(r"\R{1,2}", UNGREEDY, b"\r", ph, P(0, 1));
    check(r"(?:\R)+", 0, b"\r", ph, P(0, 1));
    check(r"\R", 0, b"\r", ph, P(0, 1));
    // A greedy run gives back a CRLF as one newline.
    check(r"\R+\n", 0, b"\r\n\r\n", 0, No(None));
    check(r"\R+\R", 0, b"\r\n\r\n", 0, M(0, 4, None));
    check(r"\R{2,}?\r", 0, b"\n\r\n\r", 0, M(0, 4, None));
}

/// #288: a non-atomic assertion's end finds its open frame without
/// walking (and charging) the body's frames. A scan-substring assertion
/// pays one match call for its body and one for what follows, as upstream
/// calls `match()` for each; a `(*napla:` lookahead only for its body, as
/// upstream's `OP_KET` goes on without a call. Upstream's minimum limits:
/// 431337 and 186243 (cg-pcre2 needed 1103118 and 955478 before).
#[test]
fn match_limit_non_atomic_assertions() {
    let mut subject = b"ab".to_vec();
    subject.extend_from_slice(&[b'H'; 40]);
    subject.extend_from_slice(b"x+#");
    for (pattern, upstream) in [
        (
            &br"([a-zA-Z]+)(*scs:(1).*?([A-Z]+)(*scs:(2).*.))#"[..],
            431_337,
        ),
        (br"([a-zA-Z]+)(*napla:.*?([A-Z]+)(*napla:.*.))#", 186_243),
    ] {
        assert_eq!(with_limit(pattern, 0, &subject, upstream), Ok(false));
        assert_eq!(
            with_limit(pattern, 0, &subject, upstream / 100 * 95),
            Err(codes::ERROR_MATCHLIMIT)
        );
    }
}

/// #288 (ABI-004): a recursion's return costs a match call, where
/// upstream's costs none, so `|(?0).` with ENDANCHORED, which returns
/// through every level once per level, counts about n²/2 calls where
/// upstream counts 2n. The 3225-byte subject of the fuzzer's reproducer
/// still answers under upstream's default limit, 10,000,000 (set here,
/// as the `hardened` build lowers the default).
#[test]
fn match_limit_recursion_returns() {
    let subject = [b'x'; 3225];
    assert_eq!(
        with_limit(b"|(?0).", ENDANCHORED, &subject, 10_000_000),
        Ok(true)
    );
    let short = [b'x'; 100];
    assert_eq!(with_limit(b"|(?0).", ENDANCHORED, &short, 5351), Ok(true));
    assert_eq!(
        with_limit(b"|(?0).", ENDANCHORED, &short, 5000),
        Err(codes::ERROR_MATCHLIMIT)
    );
}

/// #288: the recursion loop check looks up the innermost active
/// recursion into the called group instead of walking (and charging) the
/// chain of calls, so `(?3)` deep inside a chain of `(?1)` calls costs one
/// match call, as upstream's. On 3,000 `\xff`s upstream needs 24,009
/// calls; cg-pcre2 needed tens of millions before, n²/2 for the walk, and
/// needs 27,004: it also charges each recursion's return, and since #417
/// the entry of each capture group that does not start with a branch
/// point, as upstream's `OP_CBRA` does. The
/// differential fuzzer's subject needs 100,591 upstream and 75,406 before
/// #417 (24.4 million before #288).
#[test]
fn match_limit_loop_check_is_one_lookup() {
    let pattern = br"^(:?((.)(?1)\2z)|((.)(?3)\4|.))\xff";
    let subject = [0xffu8; 3000];
    assert_eq!(with_limit(pattern, 0, &subject, 27_004), Ok(true));
    assert_eq!(
        with_limit(pattern, 0, &subject, 27_003),
        Err(codes::ERROR_MATCHLIMIT)
    );
    // The loop check itself still trips.
    let re = compile_with(br"(a|(?R))", CompileOptions::default());
    let mut ov = [0usize; 6];
    let err = re
        .match_at(
            b"b",
            0,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
        )
        .map(|o| o.status);
    assert_eq!(err.map_err(|e| e.code), Err(codes::ERROR_RECURSELOOP));
}

/// #300: MATCH_WORD wraps an anchored `[\S\s]` (upstream's `OP_ALLANY`)
/// in `\b(?:...)\b`; on the empty subject the `\b` reaches the end and,
/// with a lookbehind in the pattern, that is a partial match (0..0).
#[test]
fn partial_match_word_anchored_empty_subject() {
    let word = |pattern: &str, options: u32, subject: &[u8], ps: u32| {
        let mut o = CompileOptions::with_options(options);
        o.extra_options = EXTRA_MATCH_WORD;
        run(&compile_with(pattern.as_bytes(), o), subject, ps)
    };
    for ps in [PARTIAL_SOFT, PARTIAL_HARD, PARTIAL_SOFT | PARTIAL_HARD] {
        for pattern in [r"[\S\s]", r"[\W\w]"] {
            assert_eq!(word(pattern, ANCHORED, b"", ps), P(0, 0), "{pattern}");
            assert_eq!(word(pattern, 0, b"", ps), P(0, 0), "{pattern}");
        }
        assert_eq!(word(r"[\S\s]{2}", ANCHORED, b"a", ps), P(0, 1));
        assert_eq!(word("a", ANCHORED, b"", ps), No(None));
    }
}

/// #315: upstream finds the mark of a `(*SKIP:NAME)` with `PRIV(strcmp)`,
/// which stops at a NUL, so `n\0`, `n\0x` and `n` are one name; the mark
/// it reports keeps its whole name.
#[test]
fn skip_name_compares_up_to_nul() {
    check("(*:n)(*SKIP:n\0)d|", 0, b"", 0, No(Some("n")));
    check("(*:n)(*SKIP:n\0x)d|", 0, b"", 0, No(Some("n")));
    check("(*:n\0x)(*SKIP:n)d|", 0, b"", 0, No(Some("n\0x")));
    check("(*:n\0x)(*SKIP:n\0y)d|", 0, b"", 0, No(Some("n\0x")));
    check("(*:n)a(*SKIP:n\0)b|.", 0, b"aab", 0, M(1, 3, Some("n")));
    check("(*:\0a)a(*SKIP:\0b)b|.", 0, b"aab", 0, M(1, 3, Some("\0a")));
    // A different name before the NUL is still a different name.
    check("(*:n)a(*SKIP:m\0)b|.", 0, b"aab", 0, M(0, 1, None));
}

/// #316: a run of a repeated class outside UTF mode that starts inside a
/// run scanned before in the same match call ends where that one did,
/// without a second scan. `\S*+` (`\S*` before `$`, possessified) runs to
/// the end of the subject once per count of the `{100}` group at each
/// start position, uncounted by `match_limit` as upstream's; the 20 KB
/// subject took about two minutes in a debug build, now well under a
/// second. Each repeat has its own entry, so several in one group do not
/// evict each other.
#[test]
fn repeated_class_runs_are_scanned_once() {
    let pattern = br"\((?U) (?:(?:\S*$ ab |[]a]\p{Ogham}[\xc3\xa9]\P{Nd}+ )*){100} \)[a-zA-Z0-9_]*";
    let mut subject = b"(0".repeat(5_000);
    subject.extend_from_slice(&b"0)".repeat(5_000));
    let start = std::time::Instant::now();
    assert_eq!(with_limit(pattern, EXTENDED, &subject, 251), Ok(false));
    assert_eq!(
        with_limit(pattern, EXTENDED, &subject, 10_000_000),
        Ok(false)
    );
    let took = start.elapsed();
    assert!(took.as_secs() < 30, "took {took:?}");
    // Five such repeats in one group, each with its own entry.
    let five = br"\((?U)(?:(?:\S*$ab|\S*$cd|\S*$ef|\S*$gh|\S*$ij)*){100}\)";
    let mut subject = b"(0".repeat(2_000);
    subject.extend_from_slice(&b"0)".repeat(2_000));
    let start = std::time::Instant::now();
    assert_eq!(with_limit(five, 0, &subject, 1_000), Ok(false));
    let took = start.elapsed();
    assert!(took.as_secs() < 30, "took {took:?}");
    // The runs found from a cached one end where a scan would: at a
    // mismatch, at the end (partial matching), past the minimum.
    let lazy = r"\((?U)(?:(?:\S*$ab|x)*){3}\)";
    check(lazy, 0, b"(0(0x(xx)0)", 0, M(5, 9, None));
    check(lazy, 0, b"(0(0x(0)0)ab", 0, No(None));
    let runs = r"(?:\d*+x|\d*+y|\d)+?z";
    check(runs, 0, b"123y456z", 0, M(0, 8, None));
    check(runs, 0, b"123", PARTIAL_SOFT, P(0, 3));
    check(runs, 0, b"123", PARTIAL_HARD, P(0, 3));
    check(runs, 0, b"12y34", PARTIAL_SOFT, P(0, 5));
    check(runs, 0, b"12y34", PARTIAL_HARD, P(0, 5));
    check(r"(?:\w*+;|){4}\.", 0, b"ab cd;ef;.", 0, M(3, 10, None));
    check(
        r"(\w*+)(*scs:(1)(?1)\z)\W",
        0,
        b"ab cd ef!",
        0,
        M(0, 3, None),
    );
    // Runs inside and outside a scan substring see different subjects.
    check(
        r"^(\w+)(?:(*scs:(1)[a-z]*+)[a-z]*+!|.)*$",
        0,
        b"abcdefgh!xyz",
        0,
        M(0, 12, None),
    );
    check(
        r"(\w+)(?:(*scs:(1)[a-z]*+\d)|[a-z]*+!)",
        0,
        b"ab cd! ef1",
        0,
        M(3, 6, None),
    );
    check(
        r"(?:\S*+\n|.){3}z",
        MULTILINE,
        b"a\nb\nzb",
        0,
        M(0, 5, None),
    );
    check(r"\w{2,4}+!", 0, b"abcdefg!", 0, M(3, 8, None));
    // A run from before a recorded one reaches it and stops where it did.
    check(r"(?:x|a)\d*+\.", 0, b"x12a345a6789!", 0, No(None));
    check(r"(?:x|a)\d*+\.", 0, b"a5x12345a6789.", 0, M(8, 14, None));
    check(r"(?:\d|^\d\d)\d{3,}+\.", 0, b"123456.", 0, M(0, 7, None));
}

/// #407: the runs of the other one-unit repeats (a class in UTF mode, a
/// character, caseless or not, negated or not, `.` and `\C`) are recorded
/// too, as a count of items from where the repeat had its minimum: a
/// repeat that stands there again in the match call takes the run
/// without scanning it, and tests the item after it. The UTF shape of
/// #316 took about 5 s at 4,000 units in a release build (libpcre2 1.5 s),
/// and each explicitly possessive run below scanned the rest of the
/// subject once per count of the `{100}` group at each start position.
#[test]
fn unit_runs_are_scanned_once() {
    let pattern = br"(*UTF)\((?U) (?:(?:\S*$ ab |x)*){100} \)";
    let mut subject = b"(0".repeat(2_000);
    subject.extend_from_slice(&b"0)".repeat(2_000));
    let start = std::time::Instant::now();
    assert_eq!(with_limit(pattern, EXTENDED, &subject, 251), Ok(false));
    let took = start.elapsed();
    assert!(took.as_secs() < 30, "took {took:?}");
    let shapes: [(&str, u32, &str); 9] = [
        (r"(?:(?:a*+$b|x)*){100}c", 0, "a"),
        (r"(?:(?:a*+$b|x)*){100}c", UTF, "a"),
        (r"(?:(?:a++$b|x)*){100}c", UTF, "a"),
        (r"(?i:(?:(?:A*+$b|x)*){100}c)", 0, "a"),
        (r"(?:(?:.*+$b|x)*){100}c", 0, "a"),
        (r"(?:(?:.*+$b|x)*){100}c", UTF, "\u{e9}"),
        (r"(?:(?:\C*+$b|x)*){100}c", 0, "a"),
        (r"(?:(?:[^b]*+$b|x)*){100}c", UTF, "\u{e9}"),
        (r"(?:(?:[^a]*+$a|x)*){100}c", 0, "b"),
    ];
    for (pattern, options, unit) in shapes {
        let mut subject = unit.repeat(2_000).into_bytes();
        subject.extend_from_slice(b"bc");
        let start = std::time::Instant::now();
        assert_eq!(
            with_limit(pattern.as_bytes(), options, &subject, 10_000_000),
            Ok(true),
            "{pattern:?}"
        );
        let took = start.elapsed();
        assert!(took.as_secs() < 30, "{pattern:?} took {took:?}");
    }
    // The runs found from a recorded one end where a scan would: at a
    // mismatch, at the end (partial matching), past the minimum, at the
    // count limit, in a scan substring.
    for (pattern, options) in [(r"(?:a*+x|a*+y|a)+?z", 0), (r"(?:a*+x|a*+y|a)+?z", UTF)] {
        check(pattern, options, b"aaayaaaz", 0, M(0, 8, None));
        check(pattern, options, b"aaya", PARTIAL_SOFT, P(0, 4));
        check(pattern, options, b"aaya", PARTIAL_HARD, P(0, 4));
    }
    check(
        r"(?:a{2,}+x|a{2,}+y|a)+?z",
        0,
        b"aaayaaaaz",
        0,
        M(0, 9, None),
    );
    check(
        r"(?:a{2,}+x|a{2,}+y|a)+?z",
        UTF,
        b"aaayaaaaz",
        0,
        M(0, 9, None),
    );
    check(
        r"(?:a{2,}+x|a{2,}+y|a)+?z",
        0,
        b"aaya",
        PARTIAL_HARD,
        P(0, 4),
    );
    check(r"(?:\d*+x|\d*+y|\d)+?z", UTF, b"123y456z", 0, M(0, 8, None));
    check(
        r"(?:\d*+x|\d*+y|\d)+?z",
        UTF,
        b"12y34",
        PARTIAL_SOFT,
        P(0, 5),
    );
    check(
        r"(?:\d*+x|\d*+y|\d)+?z",
        UTF,
        b"12y34",
        PARTIAL_HARD,
        P(0, 5),
    );
    let wide = r"(?:[^xyz]*+x|[^xyz]*+y|[^xyz])+?z";
    check(
        wide,
        UTF,
        "\u{e9}\u{e9}y\u{e0}\u{e0}z".as_bytes(),
        0,
        M(0, 10, None),
    );
    check(
        wide,
        UTF,
        "\u{e9}\u{e9}y\u{e0}\u{e0}".as_bytes(),
        PARTIAL_SOFT,
        P(0, 9),
    );
    check(
        wide,
        UTF,
        "\u{e9}\u{e9}y\u{e0}\u{e0}".as_bytes(),
        PARTIAL_HARD,
        P(0, 9),
    );
    check(r"(?:.*+x|.*+y|.)+?z", UTF, b"ab", PARTIAL_HARD, P(0, 2));
    check(r"(?:\C*+x|\C*+y|\C)+?z", 0, b"abyz", 0, M(0, 4, None));
    check(r"(?:\C*+x|\C*+y|\C)+?z", 0, b"ab", PARTIAL_HARD, P(0, 2));
    check(
        r"(?:[^a]*+x|[^a]*+y|[^a])+?z",
        UTF,
        "bcy\u{e9}z".as_bytes(),
        0,
        M(0, 6, None),
    );
    check(
        r"(?:[^a]*+x|[^a]*+y|[^a])+?z",
        UTF,
        "bc\u{e9}".as_bytes(),
        PARTIAL_HARD,
        P(0, 4),
    );
    check(
        r"(?:A*+x|A*+y|a)+?z",
        CASELESS,
        b"aAaYaAz",
        0,
        M(0, 7, None),
    );
    check(
        r"(?:A*+x|A*+y|a)+?z",
        CASELESS | UTF,
        b"aAaYaA",
        PARTIAL_SOFT,
        P(0, 6),
    );
    let lazy = r"(*UTF)\((?U)(?:(?:\S*$ab|x)*){3}\)";
    check(lazy, 0, b"(0(0x(xx)0)", 0, M(5, 9, None));
    check(lazy, 0, b"(0(0x(0)0)ab", 0, No(None));
    check(
        lazy,
        0,
        "(0\u{e9}(0x(\u{e9})0)ab".as_bytes(),
        PARTIAL_HARD,
        P(0, 15),
    );
    check(
        r"(\w+)(?:(*scs:(1)a*+\d)|a*+!)",
        0,
        b"aa aa! aa1",
        0,
        M(3, 6, None),
    );
    check(
        r"(\w+)(?:(*scs:(1)[a-z]*+\d)|[a-z]*+!)",
        UTF,
        b"ab cd! ef1",
        0,
        M(3, 6, None),
    );
    check(
        r"(\w+)(?:(*scs:(1).*+\d)|.*+!)",
        UTF,
        b"ab cd! ef1",
        0,
        No(None),
    );
    check(
        r"(?:.*+\n|.){3}z",
        MULTILINE | UTF,
        "\u{e9}\nb\nzb".as_bytes(),
        0,
        M(0, 6, None),
    );
    check(r"a{2,4}+!", 0, b"aaaaaaa!", 0, M(3, 8, None));
    check(r".{2,4}+!", UTF, "\u{e9}".repeat(7).as_bytes(), 0, No(None));
    check(
        r".{2,4}+!",
        UTF,
        format!("{}!", "\u{e9}".repeat(7)).as_bytes(),
        0,
        M(6, 15, None),
    );
    check(r"(?:x|a)a*+\.", 0, b"xaaaaaaaaaa!", 0, No(None));
    check(r"(?:x|a)a*+\.", 0, b"baxaaaa.", 0, M(2, 8, None));
    check(r"(?:a|^aa)a{3,}+\.", UTF, b"aaaaaa.", 0, M(0, 7, None));
    check(
        r"(?:.|^..).{3,}+!",
        UTF,
        "\u{e9}\u{e9}\u{e9}\u{e9}\u{e9}\u{e9}!".as_bytes(),
        0,
        No(None),
    );
    check(r"(?:(?:a*+$b|x)*){5}c", 0, b"aaaaabc", 0, M(6, 7, None));
    check(
        r"(?:(?:.*+$b|x)*){5}c",
        UTF,
        "\u{e9}\u{e9}\u{e9}\u{e9}".as_bytes(),
        PARTIAL_HARD,
        P(0, 8),
    );
    check(r"(?:(?:a*+$|x)*){5}c", 0, b"aaaa", PARTIAL_SOFT, P(0, 4));
    check(
        r"(?:(?:[\x{e9}]*+$|x)*){5}c",
        UTF,
        "\u{e9}\u{e9}\u{e9}\u{e9}".as_bytes(),
        PARTIAL_HARD,
        P(0, 8),
    );
}

/// #407: the inspected range (`leftchar`, `rightchar`) after a repeat
/// takes a recorded run that reaches the end of the subject, where the
/// match ends before it: inside a lookahead, before a failing item that
/// backtracks to another branch, and before a give-back. In each pattern
/// the attempt at 0 records the run from 2 (after `x` and the minimum's
/// one item) and fails on the condition; the attempt at 1 takes the run
/// whole (a character in and outside UTF mode, a class in UTF mode, `.`
/// and `\C`), marking nothing. Each range is main's, which scans the run
/// instead: a character's test marks the end of the run as inspected,
/// and so does standing there, which taking the run does too, so `.` and
/// `\C`, whose tests mark nothing, give the same range.
#[test]
fn taken_runs_keep_the_inspected_range() {
    fn range(
        pattern: &str,
        options: u32,
        subject: &[u8],
    ) -> (MatchStatus, [usize; 2], usize, usize, usize) {
        let re = compile_with(pattern.as_bytes(), CompileOptions::with_options(options));
        let mut ov = [usize::MAX; 4];
        let o = re
            .match_at(
                subject,
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        (
            o.status,
            [ov[0], ov[1]],
            o.startchar,
            o.leftchar,
            o.rightchar,
        )
    }
    let ascii = b"xaaaa";
    let wide = "x\u{e9}\u{e9}\u{e9}".as_bytes();
    for (shape, ov_ascii, ov_wide) in [
        ("(?=@++)", [1, 1], [1, 1]),
        ("(?:@++(*FAIL)|%)", [1, 2], [1, 3]),
        ("@+(?!\\z)", [1, 4], [1, 5]),
    ] {
        let tail = "(?(1)(?!)|)";
        for (item, options) in [
            ("a", 0),
            ("a", UTF),
            ("[^x]", UTF),
            (".", 0),
            (".", UTF),
            ("\\C", 0),
        ] {
            let body = shape.replace('@', item).replace('%', "a");
            let pattern = format!("(*NO_START_OPT)(x)?(?<=[xa]){body}{tail}");
            assert_eq!(
                range(&pattern, options, ascii),
                (MatchStatus::Matched, ov_ascii, 1, 0, 5),
                "{pattern:?} {options:#x}"
            );
        }
        for item in ["[^x]", "."] {
            let body = shape.replace('@', item).replace('%', "\\x{e9}");
            let pattern = format!("(*NO_START_OPT)(x)?(?<=[x\\x{{e9}}]){body}{tail}");
            assert_eq!(
                range(&pattern, UTF, wide),
                (MatchStatus::Matched, ov_wide, 1, 0, 7),
                "{pattern:?}"
            );
        }
    }
}

/// #1949, next to #407: the inspected range of an attempt that ran again
/// after a `(*SKIP:NAME)` found no mark is the last run's, as upstream
/// resets `start_used_ptr` and `last_used_ptr` before each `match()` call
/// (pcre2_match.c 7940, 8162-8164): the first run of `skip_far` reads the
/// `x`s, the re-run matches the first `a` through `|a` having looked one
/// unit past it. Each range was checked with pcre2test 10.49's
/// `allusedtext` (built from the 10.49 source against Wolfi's library).
#[test]
fn rerun_reports_the_last_runs_inspected_range() {
    fn range(pattern: &str, subject: &[u8]) -> (MatchStatus, [usize; 2], usize, usize) {
        let re = compile_with(pattern.as_bytes(), CompileOptions::with_options(0));
        let mut ov = [usize::MAX; 4];
        let o = re
            .match_at(
                subject,
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        (o.status, [ov[0], ov[1]], o.leftchar, o.rightchar)
    }
    let skip_far = r"(?!(*:A)a(*SKIP:A)b|a)a\w*+(*SKIP:A)z|a";
    let matched = MatchStatus::Matched;
    // pcre2test: ` 0: ax` with `>` under the `x`.
    assert_eq!(range(skip_far, b"axxx"), (matched, [0, 1], 0, 2));
    assert_eq!(range(skip_far, b"axxx z"), (matched, [0, 1], 0, 2));
    // ` 0: xax` with `<` under the first `x`, `>` under the second.
    let behind = r"(?<=x|)(?!(*:A)a(*SKIP:A)b|a)a\w*+(*SKIP:A)z|(?<=x)a";
    assert_eq!(range(behind, b"xaxxx"), (matched, [1, 2], 0, 3));
    let neg = r"(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)";
    // ` 0: ac`, nothing outside the match.
    assert_eq!(range(&format!("{neg}|ac"), b"ac"), (matched, [0, 2], 0, 2));
    assert_eq!(range(&format!("{neg}|ac"), b"xac"), (matched, [1, 3], 1, 3));
    // ` 0: ac` with `>` under the `c`.
    assert_eq!(range(&format!("{neg}|."), b"ac"), (matched, [0, 1], 0, 2));
}

/// A callout handler that lets every callout go on.
struct Proceed;

impl cg_pcre2::vm::CalloutHandler for Proceed {
    fn callout(&mut self, _: &cg_pcre2::vm::CalloutBlock<'_, u8>) -> i32 {
        0
    }
}

/// #316: a callout does not end the match call for the class run table,
/// so with a handler installed the runs still carry across start
/// positions (the callout flags it clears are not the call boundary).
#[test]
fn class_runs_survive_callouts() {
    let pattern =
        br"(?C1)\((?U) (?:(?:\S*$ ab |[]a]\p{Ogham}[\xc3\xa9]\P{Nd}+ )*){100} \)[a-zA-Z0-9_]*";
    let re = compile_with(pattern, CompileOptions::with_options(EXTENDED));
    let mut subject = b"(0".repeat(5_000);
    subject.extend_from_slice(&b"0)".repeat(5_000));
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = 251;
    let mut ov = [0usize; 2];
    let start = std::time::Instant::now();
    let out = re
        .match_with_callout(
            &subject,
            0,
            &mo,
            &mut MatchState::new(),
            &mut ov,
            Some(&mut Proceed),
        )
        .map(|o| o.status)
        .map_err(|e| e.code);
    let took = start.elapsed();
    assert_eq!(out, Ok(MatchStatus::NoMatch));
    assert!(took.as_secs() < 30, "took {took:?}");
}

/// #316: the class run table gives way to the heap limit (a run that does
/// not fit is not recorded; a table dropped at the limit stays off for the
/// call), so 300 class repeats give the same match from a heap limit of
/// 1 KiB up, where the table does not fit, to one where it does.
#[test]
fn class_run_table_gives_way_to_the_heap_limit() {
    let alts: Vec<String> = (0..300).map(|i| format!("[a-z]*+{i:03}")).collect();
    let pattern = format!("(?:{})x", alts.join("|"));
    let re = compile_with(pattern.as_bytes(), CompileOptions::default());
    let subject = format!("{}299x", "abcdefgh".repeat(200));
    for heap in [1, 2, 4, 16, 1000, 20_000_000] {
        let mut mo = MatchOptions::default();
        mo.limits.heap_limit = heap;
        let mut ov = [0usize; 2];
        let out = re
            .match_at(subject.as_bytes(), 0, &mo, &mut MatchState::new(), &mut ov)
            .unwrap_or_else(|e| panic!("heap {heap}: {e:?}"));
        assert_eq!(out.status, MatchStatus::Matched, "heap {heap}");
        assert_eq!(ov, [0, 1604], "heap {heap}");
    }
}

/// ABI-020 (#348): a repeated UTF class whose members are all at or above
/// U+0100 matches no ASCII character, where libpcre2 10.49 matches one
/// after the first repeat.
#[test]
fn wide_only_class_repeat_matches_no_ascii() {
    let class = r"[\x{100}-\x{7fff}\x{d7b0}\x{f7b1}\x{7b3}\x{d7b4}\x{7b6}\x{d7b7}\x{7b9}\x{d7ba}]";
    check(
        &format!("{class}{{2}}"),
        UTF,
        "\u{100}(".as_bytes(),
        0,
        No(None),
    );
    check(
        &format!("{class}{{3}}"),
        UTF,
        "\u{800}\u{7000}(".as_bytes(),
        0,
        No(None),
    );
    check(
        &format!("{class}+"),
        UTF,
        "\u{800}((".as_bytes(),
        0,
        M(0, 3, None),
    );
    check(
        &format!("{class}{{2}}"),
        UTF,
        "\u{100}\u{d7b0}(".as_bytes(),
        0,
        M(0, 5, None),
    );
}

/// ABI-020 (#2348): a negated caseless UTF class of code points at or
/// above U+0100 whose `\x{100}` folds to the range U+0100-U+0101 matches
/// an ASCII character, in a script run's pattern with partial matching
/// too, where libpcre2 10.49's interpreter gives no match (its JIT
/// agrees with cg-pcre2).
#[test]
fn caseless_negated_wide_class_matches_ascii() {
    let class = r"[^\x{6157}\x{2c00}\x{ff00}\x{ffff}\x{100}]";
    check(
        &format!("{class}b"),
        UTF | CASELESS,
        b"+b",
        0,
        M(0, 2, None),
    );
    check(
        &format!("{class}b"),
        UTF | CASELESS,
        b"+",
        PARTIAL_SOFT,
        P(0, 1),
    );
    check(
        &format!("{class}b^(*sr:.*)"),
        UTF | CASELESS,
        b"+",
        PARTIAL_SOFT,
        P(0, 1),
    );
}

/// One match's result, or the error code: [`run`] for patterns that can
/// fail with an error.
fn try_run(pattern: &str, options: u32, subject: &[u8], match_options: u32) -> Result<R, i32> {
    let re = compile_with(pattern.as_bytes(), CompileOptions::with_options(options));
    let mut ov = [usize::MAX; 20];
    let mut st = MatchState::new();
    let out = re
        .match_at(
            subject,
            0,
            &MatchOptions::with_options(match_options),
            &mut st,
            &mut ov,
        )
        .map_err(|e| e.code)?;
    Ok(match out.status {
        MatchStatus::Matched => M(ov[0], ov[1], None),
        MatchStatus::Partial => P(ov[0], ov[1]),
        MatchStatus::NoMatch => No(None),
    })
}

/// #338: a quantified (*ACCEPT) is a non-capturing group around the verb,
/// as upstream wraps it, so `(*ACCEPT)?x` can end the match at once with
/// an empty match and its start-of-match facts are those of
/// `(?:(*ACCEPT))?x`.
#[test]
fn quantified_accept_is_a_group() {
    for pattern in [
        r"(*ACCEPT)?x",
        r"(*ACCEPT)*x",
        r"(*ACCEPT)??x",
        r"(*ACCEPT)+x",
    ] {
        check(pattern, 0, b"", 0, M(0, 0, None));
        check(pattern, 0, b"ax", 0, M(0, 0, None));
    }
    // PCRE2_INFO_FIRSTCODETYPE, MATCHEMPTY and MINLENGTH, as libpcre2's.
    let info = |pattern: &str| {
        let re = compile_with(pattern.as_bytes(), CompileOptions::default());
        let i = re.info();
        let first = match i.first_code_type {
            CodeUnitKind::Fixed => Some(i.first_code_unit),
            _ => None,
        };
        (first, i.match_empty, i.min_length)
    };
    assert_eq!(info(r"(*ACCEPT)?x"), (None, false, 0));
    assert_eq!(info(r"(*ACCEPT)+x"), (None, false, 0));
    assert_eq!(info(r"s?(*ACCEPT:)+L"), (None, false, 0));
    assert_eq!(info(r"s?(*ACCEPT:N)+L"), (None, false, 0));
    assert_eq!(info(r"$a(*ACCEPT)?"), (Some(u32::from(b'a')), false, 1));
    assert_eq!(info(r"a(*ACCEPT)??bc"), (Some(u32::from(b'a')), false, 1));
    assert_eq!(
        info(r"a(*ACCEPT:XX)??bc"),
        (Some(u32::from(b'a')), false, 1)
    );
    // The fuzzer's other shapes.
    check(r"s?(*ACCEPT)+L", 0, b"", PARTIAL_HARD, M(0, 0, None));
    check(
        r"(*ACCEPT)?\xc0",
        0,
        b"",
        NOTEMPTY_ATSTART | PARTIAL_SOFT,
        No(None),
    );
    assert_eq!(
        try_run(r"\s*(?0)(*ACCEPT)*x", 0, b"", PARTIAL_HARD),
        Err(codes::ERROR_RECURSELOOP)
    );
    // The group around the verb captures nothing: rc 2, group 1 empty.
    let re = compile_with(br"((*ACCEPT)?i)$", CompileOptions::default());
    let mut ov = [usize::MAX; 4];
    let out = re
        .match_at(
            b"",
            0,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        (out.status, out.captures, ov),
        (MatchStatus::Matched, 2, [0, 0, 0, 0])
    );
    // The DFA reaches the verb and refuses it, as upstream's.
    for (pattern, subject, options) in [
        (&br"((*ACCEPT)?()b)"[..], &b""[..], NOTEMPTY_ATSTART),
        (br"(*ACCEPT)*abc", b"ab", PARTIAL_SOFT),
    ] {
        let re = compile_with(pattern, CompileOptions::default());
        let mut ws = [0i32; 1000];
        let mut ov = [0usize; 2];
        let r = dfa_match(
            &re,
            subject,
            0,
            &MatchOptions::with_options(options),
            &mut ws,
            &mut ov,
            None,
        );
        assert_eq!(
            r.map(|_| ()).map_err(|e| e.code),
            Err(codes::ERROR_DFA_UITEM),
            "{pattern:?}"
        );
    }
}

/// #341: the recursion loop check compares upstream's `last_used_ptr`,
/// which a failing one-character item moves past the character it tested
/// (`\D` failing on `9`), so these recurse again where an unmoved pointer
/// would stop them; and a lookahead whose body fails counts what it
/// tested too.
#[test]
fn recursion_loop_check_counts_failed_characters() {
    check(
        r"(?:|(?0).)(?(R)|\D)",
        0,
        b"\xff9\x02",
        ENDANCHORED,
        M(0, 3, None),
    );
    check(r"|(?0).", 0, b"abc", ENDANCHORED, M(0, 3, None));
    check(r"(?:|(?0).)(?(R)|b)", 0, b"aab", 0, M(0, 3, None));
    // These loop on libpcre2 10.49: a greedy repeat that stops at a
    // character does not count it (`x?`), and the failure inside a
    // lookahead counts before the first call (`(?!b)`).
    for (pattern, subject) in [
        (r"(\w||(?R)(?(R1)|.))x?", &b".."[..]),
        (r"((?!b)|(?0)[^a]|((?i:a)(?R)\R+)?b)", b"99"),
    ] {
        assert_eq!(
            try_run(pattern, 0, subject, ENDANCHORED),
            Err(codes::ERROR_RECURSELOOP),
            "{pattern:?}"
        );
    }
}

/// #341: what a failing one-character item counts, told apart by a
/// pattern whose second call into group 1 is a loop only if the first
/// item's failure counted as many units as `.` takes: `X` fails at 0, the
/// call into group 1 records the position used, group 1 runs `.(*F)` and
/// calls the whole pattern, which sets group 2 and calls group 1 again,
/// which then matches empty.
#[test]
fn recursion_loop_check_failed_character_widths() {
    const G: &str = r"(?(DEFINE)((?(2)|(?:.(*F)|(?0)))))(?(R)()(?1)|(?:X|(?1)))";
    let loops = || Err(codes::ERROR_RECURSELOOP);
    let empty = || Ok(M(0, 0, None));
    for (x, options, subject, want) in [
        // A character counts one unit, even inside a longer character.
        ("a", 0, &b"b"[..], loops()),
        ("a", UTF, "\u{e9}".as_bytes(), empty()),
        // In UTF mode a caseless character above 127 counts the whole
        // character, one below 128 nothing.
        (r"(?i:\x{e9})", UTF, "\u{ff}".as_bytes(), loops()),
        ("(?i:a)", 0, b"b", empty()),
        // Outside UTF, UCP or not, a caseless character tests in place.
        (r"(?i:\xe9)", UCP, b"b", empty()),
        // A longer character (a `Literal`) counts up to the first unit
        // that differs, and nothing when it does not fit.
        (r"\x{20ac}", UTF, "\u{2713}".as_bytes(), empty()),
        (r"\x{20ac}", UTF, "\u{e9}".as_bytes(), empty()),
    ] {
        let pattern = G.replace('X', x);
        assert_eq!(
            try_run(&pattern, options, subject, 0),
            want,
            "{x:?} on {subject:?}"
        );
    }
    // 16-bit: a character is one unit of a surrogate pair, and a
    // caseless character above 127 is the whole pair.
    let wide = |x: &str, subject: &str| {
        let pattern: Vec<u16> = G.replace('X', x).encode_utf16().collect();
        let subject: Vec<u16> = subject.encode_utf16().collect();
        let re = Regex::<u16>::new(&pattern, &CompileOptions::with_options(UTF))
            .unwrap_or_else(|e| panic!("{e:?}"));
        let mut ov = [usize::MAX; 6];
        re.match_at(
            &subject,
            0,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
        )
        .map(|o| (o.status, ov[0], ov[1]))
        .map_err(|e| e.code)
    };
    assert_eq!(wide("a", "\u{1f600}"), Ok((MatchStatus::Matched, 0, 0)));
    assert_eq!(
        wide(r"(?i:\x{e9})", "\u{1f600}"),
        Err(codes::ERROR_RECURSELOOP)
    );
}

/// #549: what an unrepeated character written caselessly counts for the
/// recursion loop check, told apart as in
/// `recursion_loop_check_failed_repeats`. Upstream compiles every such
/// character to `OP_CHARI`, even one with no other case, and its failure
/// tests in place, but for a character above 127 in UTF mode, which it
/// decodes and moves past. A run of them is one `OP_CHARI` each.
#[test]
fn recursion_loop_check_caseless_characters() {
    const G1: &str = r"(?(DEFINE)((?(2)|(?:(?s:.)(*F)|(?0)))))(?(R)()(?1)|(?:X|(?1)))";
    const G2: &str = r"(?(DEFINE)((?(2)|(?:(?s:..)(*F)|(?0)))))(?(R)()(?1)|(?:X|(?1)))";
    // (template, X, options, subject, whether the failure counts)
    let cases: &[(&str, &str, u32, &[u8], bool)] = &[
        // The issue's table: no other case, unrepeated.
        (G1, "(?i)1", 0, b"2", false),
        (G1, "(?i)-", 0, b"2", false),
        (G1, "(?i)[1]", 0, b"2", false),
        (G1, "(?i)1{1}", 0, b"2", false),
        (G1, "(?i)1", UTF, b"2", false),
        (G1, "(?i)1", UCP, b"2", false),
        (G1, r"(?i)\x7f", UTF, b"2", false),
        // Written with case, the character moves past.
        (G1, "1", 0, b"2", true),
        (G1, "12", 0, b"2", true),
        (G2, "12", 0, b"13", true),
        // A run written caselessly fails at its first or its second.
        (G1, "(?i)12", 0, b"2", false),
        (G2, "(?i)12", 0, b"13", false),
        (G2, "(?i)1-", 0, b"1b", false),
        (G2, "(?i)a1", 0, b"a2", false),
        (G2, "(?i)1a", 0, b"1b", false),
        (G2, "(?i)1(?-i)2", 0, b"13", true),
        // Above 127: in place outside UTF mode, past it in UTF mode.
        (G1, r"(?i)\xa0", 0, b"2", false),
        (G1, r"(?i)\xa0", UCP, b"2", false),
        (G1, r"(?i)\x{a0}", UTF, b"2", true),
        (G1, r"(?i)\x{20ac}", UTF, b"2", true),
        (G1, r"(?i)\x{20ac}", UTF | UCP, b"2", true),
        (G1, r"\x{a0}", UTF, b"2", false),
    ];
    for &(g, x, options, subject, counts) in cases {
        let pattern = g.replace('X', x);
        let want = if counts {
            Err(codes::ERROR_RECURSELOOP)
        } else {
            Ok(M(0, 0, None))
        };
        assert_eq!(
            try_run(&pattern, options, subject, 0),
            want,
            "{x:?} on {subject:?}"
        );
    }
}

/// #430: what a repeat failing in its minimum, or in a lazy step, counts
/// for the recursion loop check, told apart as in
/// `recursion_loop_check_failed_character_widths`: `X` fails at 0, and the
/// second call into group 1 is a loop only if that failure counted the
/// character. Upstream's repeat loops differ by opcode and mode: a
/// character, a negated character, a class, a property, `\h` and `\R`
/// move past the character before testing it; a caseless character,
/// `OP_NOTI` outside UTF mode, a longer character and `.` test in place;
/// and `\d`, `\s` and `\w` (`OP_DIGIT` and friends) test in place in
/// the minimum, `\D` aside in UTF mode, but not in a lazy step.
#[test]
fn recursion_loop_check_failed_repeats() {
    const G1: &str = r"(?(DEFINE)((?(2)|(?:(?s:.)(*F)|(?0)))))(?(R)()(?1)|(?:X|(?1)))";
    const G2: &str = r"(?(DEFINE)((?(2)|(?:(?s:..)(*F)|(?0)))))(?(R)()(?1)|(?:X|(?1)))";
    // (template, X, options, subject, whether the failure counts)
    let cases: &[(&str, &str, u32, &[u8], bool)] = &[
        // The minimum (the issue's table first).
        (G2, "a{2}", 0, b"ab", true),
        (G2, "[^9]{2}", 0, b"a9", true),
        (G2, r"\D{2}", 0, b"a9", false),
        (G2, r"\D{2}", UTF, b"a9", true),
        (G2, r"\D{2}", 0, b"\xe99", false),
        (G2, r"\d{2}", UTF, b"9a", false),
        (G2, r"\d{2}", UCP, b"9a", true),
        (G2, r"\s{2}", 0, b" a", false),
        (G2, r"\S{2}", UTF, b"a ", false),
        (G2, r"\w{2}", 0, b"a.", false),
        (G2, r"\W{2}", UTF, b".a", false),
        (G2, r"\h{2}", 0, b" a", true),
        (G2, r"\H{2}", 0, b"a ", true),
        (G2, r"\v{2}", 0, b"\x0ba", true),
        (G2, r"\V{2}", 0, b"a\x0b", true),
        (G2, r"\P{L}{2}", 0, b"1a", true),
        (G2, r"\R{2}", 0, b"\na", true),
        (G2, r"\p{L}{2}", 0, b"a1", true),
        (G2, "[0-9]{2}", 0, b"9a", true),
        (G2, r"[\d]{2}", 0, b"9a", true),
        (G2, "[^a]{2}", 0, b"ba", true),
        (G2, "[ab]{2}", 0, b"ac", true),
        (G2, "(?i)a{2}", 0, b"ab", false),
        (G2, "(?i)[^a]{2}", 0, b"ba", false),
        (G2, "(?i)[^a]{2}", UCP, b"ba", false),
        (G2, "(?i)[^a]{2}", UTF, b"ba", true),
        (G2, "[aA]{2}", 0, b"ab", false),
        (G2, "(?i)k{2}", UTF, b"kb", true),
        (G2, r"\x{e9}{2}", UTF, "\u{e9}a".as_bytes(), false),
        (G2, r"\x{e9}{2}", UTF, "\u{e9}\u{e8}".as_bytes(), false),
        (G1, r"\x{e9}?(*F)", UTF, "\u{e8}".as_bytes(), false),
        (G2, ".{2}", 0, b"a\n", false),
        // A lazy step.
        (G1, "a??(*F)", 0, b"b", true),
        (G1, "(?i)a??(*F)", 0, b"b", false),
        (G1, r"\d??(*F)", 0, b"a", true),
        (G1, r"\D??(*F)", 0, b"9", true),
        (G1, "[0-9]??(*F)", 0, b"a", true),
        (G1, "(?i)[^a]??(*F)", 0, b"a", false),
        (G1, "(?i)[^a]??(*F)", UTF, b"a", true),
        (G1, "[aA]??(*F)", 0, b"b", false),
        (G1, r"\x{e9}??(*F)", UTF, "\u{e8}".as_bytes(), false),
        (G1, ".??(*F)", 0, b"\n", false),
        (G1, r"\v??(*F)", 0, b"a", true),
        // A character written caselessly: `OP_CHARI` tests in place even
        // with no other case, and in UTF or UCP mode one with a caseless set
        // is a `PT_CLIST` property test, which moves past it.
        (G2, "(?i)1{2}", 0, b"1b", false),
        (G1, "(?i)1??(*F)", 0, b"b", false),
        (G2, "(?i)k{2}", UCP, b"kb", true),
        (G1, "(?i)k??(*F)", UCP, b"b", true),
        // A lone character whose other cases are all above 255 still has
        // a caseless set under UCP.
        (G2, r"(?i)\xb5{2}", UCP, b"\xb5b", true),
        (G2, r"(?i)\x{e9}{2}", UCP, b"\xe9b", false),
        // A caseless negated character with a caseless set under UCP is
        // `OP_NOTPROP`, unless `(?r)` ignores a set with an ASCII member.
        (G2, "(?i)[^k]{2}", UCP, b"bk", true),
        (G2, "(?ir)[^k]{2}", UCP, b"bk", false),
        // Two case partners with a caseless set stay a class; above 127 in
        // UTF mode the partner is the Unicode other case.
        (G2, "[kK]{2}", 0, b"kb", true),
        (G2, "(?r)[kK]{2}", UCP, b"kb", false),
        (G2, r"[\x{e9}\x{c9}]{2}", UTF, "\u{e9}b".as_bytes(), false),
        // `(?aD)` keeps `\d` to `OP_DIGIT` under UCP.
        (G2, r"(?aD)\d{2}", UCP, b"9a", false),
    ];
    for &(g, x, options, subject, counts) in cases {
        let pattern = g.replace('X', x);
        let want = if counts {
            Err(codes::ERROR_RECURSELOOP)
        } else {
            Ok(M(0, 0, None))
        };
        assert_eq!(
            try_run(&pattern, options, subject, 0),
            want,
            "{x:?} on {subject:?}"
        );
    }
    // Turkish casing: `i` has the caseless set {i, U+0130} (`PT_CLIST`),
    // and `[iI]` is no pair of case partners, so a class.
    for (x, subject) in [("(?i)i{2}", b"ib"), ("[iI]{2}", b"ib")] {
        let pattern = G2.replace('X', x);
        let options = CompileOptions {
            extra_options: EXTRA_TURKISH_CASING,
            ..CompileOptions::with_options(UTF)
        };
        let re = compile_with(pattern.as_bytes(), options);
        let mut ov = [usize::MAX; 20];
        let r = re.match_at(
            subject,
            0,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
        );
        assert_eq!(
            r.map(|_| ()).map_err(|e| e.code),
            Err(codes::ERROR_RECURSELOOP),
            "{x:?}"
        );
    }
    // The class minimum counts the `9` (the issue's last row).
    check(
        r"(?:|(?0).)(?(R)|[^0-9]+)",
        0,
        b"\xff9\x02",
        ENDANCHORED,
        M(0, 3, None),
    );
}

/// ABI-023 (#337): after a recursion with a return list, the return code
/// is one more than the highest group set, where libpcre2 10.49 also
/// counts a listed group it left unset (rc 2 with pair 1 unset).
#[test]
fn recursion_return_list_rc_counts_set_groups() {
    for (pattern, subject, end) in [
        (&br"^(?1(1))(?(DEFINE)((..)#))xx#"[..], &b"aa#xx#"[..], 6),
        (
            br"^(?1(1,1)){2,4}(?(DEFINE)((..)#))xx#",
            b"aa#bb#cc#xx#",
            12,
        ),
    ] {
        let re = compile_with(pattern, CompileOptions::default());
        let mut ov = [0usize; 6];
        let out = re
            .match_at(
                subject,
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(out.status, MatchStatus::Matched);
        assert_eq!(out.captures, 1, "{pattern:?}");
        assert_eq!(ov, [0, end, usize::MAX, usize::MAX, usize::MAX, usize::MAX]);
    }
    // A listed group the recursion set is kept and counted.
    check(
        r"^(?1(1,2))(?(DEFINE)((..)#))xx#",
        0,
        b"aa#xx#",
        0,
        M(0, 6, None),
    );
}

/// #408: inside a fixed-length lookbehind, a conditional group without a
/// "no" branch measures as its "yes" branch, and when it takes its empty
/// branch the lookbehind still holds after stepping back by that length:
/// upstream's `OP_REVERSE` does not check where the body ends. The
/// groups' values are libpcre2 10.49's.
#[test]
fn lookbehind_conditional_without_no_branch() {
    type Groups = &'static [Option<(usize, usize)>];
    let rows: [(&str, u32, &[u8], Groups); 7] = [
        (r"(?<=(?(?=z)C))b", 0, b"ab", &[Some((1, 2))]),
        (r"(?<=(?(?=z)C))", 0, b"ab", &[Some((1, 1))]),
        (r"(?<=(?(VERSION>=20)C))b", 0, b"ab", &[Some((1, 2))]),
        (
            r"((?(1)C))(?<=\1)",
            0,
            b"abcd",
            &[Some((1, 1)), Some((1, 1))],
        ),
        (
            r"(((?(VERSION>=20.0)C)))(?<=\2)..",
            ENDANCHORED,
            b"abcd",
            &[Some((2, 4)), Some((2, 2)), Some((2, 2))],
        ),
        // The look-alikes both libraries already agreed on.
        (r"(C?)(?<=\1)..", 0, b"ab", &[Some((0, 2)), Some((0, 0))]),
        (
            r"((?(1)C|))(?<=\1)..",
            0,
            b"ab",
            &[Some((0, 2)), Some((0, 0))],
        ),
    ];
    for (pattern, match_options, subject, want) in rows {
        let re = compile_with(pattern.as_bytes(), CompileOptions::default());
        let mut ov = [usize::MAX; 8];
        let out = re
            .match_at(
                subject,
                0,
                &MatchOptions::with_options(match_options),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        assert_eq!(out.status, MatchStatus::Matched, "{pattern:?}");
        let got: Vec<Option<(usize, usize)>> = ov
            .chunks(2)
            .take(want.len())
            .map(|p| (p[0] != usize::MAX).then_some((p[0], p[1])))
            .collect();
        assert_eq!(got, want, "{pattern:?} on {subject:?}");
    }
    // A negative lookbehind sees the same body match.
    check(r"(?<!(?(?=z)C))b", 0, b"ab", 0, No(None));
}

/// A callout handler that ends the match with `code`.
struct Abort(i32);

impl cg_pcre2::vm::CalloutHandler for Abort {
    fn callout(&mut self, _: &cg_pcre2::vm::CalloutBlock<'_, u8>) -> i32 {
        self.0
    }
}

/// A callout's negative return ends the match with that code (other than
/// `PCRE2_ERROR_PARTIAL`, which ends the search instead: #1751, below):
/// `INT_MIN` too, which the driver once took for its own signal to run
/// the call again (without the callout) under `MATCH_INVALID_UTF` (LZ1).
#[test]
fn callout_error_is_returned_as_it_is() {
    for options in [0, UTF, UTF | MATCH_INVALID_UTF] {
        let re = compile_with(b"a(?C1)b", CompileOptions::with_options(options));
        for code in [i32::MIN, i32::MIN + 1, codes::ERROR_CALLOUT, -1] {
            let mut ov = [0usize; 2];
            let got = re.match_with_callout(
                b"xab",
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
                Some(&mut Abort(code)),
            );
            match got {
                Err(e) => assert_eq!(e.code, code, "{options:#x}"),
                Ok(o) => panic!("{options:#x} {code}: got = {o:?}, wanted = error {code}"),
            }
        }
    }
}

/// #1751: a callout's `PCRE2_ERROR_PARTIAL` stops the search, which then
/// answers as at its end, as upstream's interpreter does (`ENDLOOP`): the
/// partial match `PCRE2_PARTIAL_SOFT` recorded before it, or no match.
/// Under `MATCH_INVALID_UTF` a fragment before the end goes on to the next
/// fragment, whose search records its own partial match. Each row is
/// libpcre2 10.49's `pcre2_match` (the mark too).
#[test]
fn callout_partial_ends_the_search() {
    let rows: &[(&str, u32, &[u8], u32, R)] = &[
        ("a(?C1)b", 0, b"xabc", 0, No(None)),
        ("a(?C1)b", 0, b"xabc", PARTIAL_HARD, No(None)),
        // The search does not go on to match `c`.
        ("a(?C1)b|c", 0, b"abc", 0, No(None)),
        ("(?C1)a", 0, b"ba", 0, No(None)),
        // The partial match recorded at start 0.
        ("a.*X|b(?C1)", 0, b"abc", PARTIAL_SOFT, P(0, 3)),
        ("a.*X|b(?C1)c", 0, b"abcd", PARTIAL_SOFT, P(0, 4)),
        // Inside an assertion too.
        ("(?=a(?C1))a|b", 0, b"ab", 0, No(None)),
        // The last mark passed.
        ("(*MARK:A)a(?C1)b", 0, b"xab", 0, No(Some("A"))),
        (
            "(*MARK:A)a(*MARK:B)(?C1)b",
            0,
            b"xab",
            PARTIAL_SOFT,
            No(Some("B")),
        ),
        // MATCH_INVALID_UTF: the next fragment is searched.
        ("a(?C1)b|c", MATCH_INVALID_UTF, b"ab\xffc", 0, M(3, 4, None)),
        (
            "a.*X|b(?C1)",
            MATCH_INVALID_UTF,
            b"ab\xffb",
            PARTIAL_SOFT,
            No(None),
        ),
        (
            "a.*X|b(?C1)",
            MATCH_INVALID_UTF,
            b"xxab",
            PARTIAL_SOFT,
            P(2, 4),
        ),
    ];
    for &(pattern, copts, subject, mopts, ref want) in rows {
        let re = compile_with(pattern.as_bytes(), CompileOptions::with_options(copts));
        let mut ov = [usize::MAX; 2];
        let out = re
            .match_with_callout(
                subject,
                0,
                &MatchOptions::with_options(mopts),
                &mut MatchState::new(),
                &mut ov,
                Some(&mut Abort(codes::ERROR_PARTIAL)),
            )
            .unwrap_or_else(|e| panic!("{pattern:?} on {subject:?}: {e:?}"));
        let mark = out.mark.and_then(|i| re.mark(i)).map(|m| {
            let s = String::from_utf8(m.to_vec()).unwrap_or_default();
            &*Box::leak(s.into_boxed_str())
        });
        let got = match out.status {
            MatchStatus::Matched => M(ov[0], ov[1], mark),
            MatchStatus::Partial => P(ov[0], ov[1]),
            MatchStatus::NoMatch => No(mark),
        };
        assert_eq!(&got, want, "{pattern:?} on {subject:?} {mopts:#x}");
    }
}

/// With MATCH_INVALID_UTF and NEWLINE_ANY, the check for a newline before
/// a position reads the character it steps back to as upstream's
/// `WAS_NEWLINE` does, taking that character's units from the subject past
/// the end of the fragment the attempt runs in. So `\xe2@\xa8` holds
/// U+2028 before the `@` though `\xa8` is a fragment of its own, as does
/// `\xe2@\xa9` (U+2029) and `\xe0B\x85` (an overlong NEL). `\xe2@\xa7` is
/// U+2027, no newline. Upstream (pcre2test 10.49):
///
/// ```text
/// /(*ANY)(?m)^/match_invalid_utf
///     x\xe2@\xa8\=offset=2
///  0:
/// /(*ANY)(?m)^@/match_invalid_utf
///     x\xe2@\xa8
///  0: @
/// /(*ANY)(?m)^(?C1)/match_invalid_utf
///     x\xe2@\xa8\=offset=2
/// --->x\x{e2}@
///   1        ^     End of pattern
///  0:
/// ```
#[test]
fn invalid_utf_newline_before_reads_past_the_fragment() {
    let with = |pattern: &str, subject: &[u8], start: usize, want: R| {
        let re = compile_with(
            pattern.as_bytes(),
            CompileOptions::with_options(MATCH_INVALID_UTF),
        );
        let mut ov = [usize::MAX; 2];
        let mut called = Vec::new();
        let mut handler = Record(&mut called);
        let out = re
            .match_with_callout(
                subject,
                start,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
                Some(&mut handler),
            )
            .unwrap_or_else(|e| panic!("{pattern:?} on {subject:?}: {e:?}"));
        let got = match out.status {
            MatchStatus::Matched => M(ov[0], ov[1], None),
            MatchStatus::Partial => P(ov[0], ov[1]),
            MatchStatus::NoMatch => No(None),
        };
        assert_eq!(got, want, "{pattern:?} on {subject:?} at {start}");
        called
    };
    for subject in [&b"x\xe2@\xa8"[..], b"x\xe2@\xa9", b"x\xe0B\x85"] {
        // The VM's `^`.
        with("(*ANY)(?m)^", subject, 2, M(2, 2, None));
        // The start-of-line skip in the driver.
        let at = with("(*ANY)(?m)^[@B]", subject, 0, M(2, 3, None));
        assert!(at.is_empty());
        // With a callout, which turns the prefilter off.
        let at = with("(*ANY)(?m)^(?C1)", subject, 2, M(2, 2, None));
        assert_eq!(at, [2], "{subject:?}");
    }
    with("(*ANY)(?m)^", b"x\xe2@\xa7", 2, No(None));
    with("(*ANY)(?m)^@", b"x\xe2@\xa7", 0, No(None));
    with("(*ANYCRLF)(?m)^", b"x\xe2@\xa8", 2, No(None));
    // Without a callout handler: the first-unit scan, a later fragment,
    // FIRSTLINE and partial matching (pcre2test 10.49 agrees on each).
    check(
        "(*ANY)(?m)^@",
        MATCH_INVALID_UTF,
        b"x\xe2@\xa8",
        0,
        M(2, 3, None),
    );
    check(
        "(*ANY)(?m)^@",
        MATCH_INVALID_UTF,
        b"\xffx\xe2@\xa8",
        0,
        M(3, 4, None),
    );
    let at = |options: u32, match_options: u32| {
        let re = compile_with(
            b"(*ANY)(?m)^",
            CompileOptions::with_options(MATCH_INVALID_UTF | options),
        );
        let mut ov = [usize::MAX; 2];
        let out = re
            .match_at(
                b"x\xe2@\xa8",
                2,
                &MatchOptions::with_options(match_options),
                &mut MatchState::new(),
                &mut ov,
            )
            .map(|o| (o.status, ov));
        assert_eq!(
            out,
            Ok((MatchStatus::Matched, [2, 2])),
            "{options:#x} {match_options:#x}"
        );
    };
    at(FIRSTLINE, 0);
    at(0, PARTIAL_SOFT);
    at(0, PARTIAL_HARD);
    // Inside `(*scan_substring:)` the window ends at the scanned group's
    // end, and the read takes the unit after it from the whole subject, as
    // upstream's does: `\xe2@h` reads as U+2028 before the `@`
    // (pcre2test 10.49: 2..3).
    for subject in [&b"x\xe2@h"[..], b"x\xe2@\xa8"] {
        check(
            "(*ANY)(?m)(@)(*scs:(1)^)",
            MATCH_INVALID_UTF,
            subject,
            0,
            M(2, 3, None),
        );
        with("(*ANY)(?m)(@)(*scs:(1)^)", subject, 0, M(2, 3, None));
    }
}

/// Records the position of each callout.
struct Record<'v>(&'v mut Vec<usize>);

impl cg_pcre2::vm::CalloutHandler for Record<'_> {
    fn callout(&mut self, block: &cg_pcre2::vm::CalloutBlock<'_, u8>) -> i32 {
        self.0.push(block.current_position);
        0
    }
}

/// ABI-004, the lazy `MATCH_INVALID_UTF` search: when the prefilter finds no
/// match in the rest of the subject, the later valid fragments are not
/// searched, so the first attempt one of them would make at its first code
/// unit (before the prefilter runs there) is not made. Here that attempt
/// would reach the default match limit: on the second fragment by itself
/// the call returns `PCRE2_ERROR_MATCHLIMIT`, and on the whole subject it
/// returns no match. The fragments are longer than `REQ_CU_MAX` times 1000
/// units, so the required unit's scan does not rule the attempt out first.
#[test]
fn later_fragment_attempt_the_prefilter_rules_out() {
    let re = compile_with(
        br"(a)(?:b+)+\1xyz",
        CompileOptions::with_options(UTF | MATCH_INVALID_UTF),
    );
    let long = 5_000_100;
    let mut second = b"a".to_vec();
    second.extend_from_slice(&[b'b'; 30]);
    second.push(b'z');
    second.resize(second.len() + long, b'c');
    let mut ov = [0usize; 2];
    let alone = re.match_at(
        &second,
        0,
        &MatchOptions::default(),
        &mut MatchState::new(),
        &mut ov,
    );
    match alone {
        Err(e) => assert_eq!(
            e.code,
            codes::ERROR_MATCHLIMIT,
            "the second fragment by itself"
        ),
        Ok(o) => panic!("the second fragment by itself: got = {o:?}, wanted = MATCHLIMIT"),
    }
    let mut subject = b"a".to_vec();
    subject.resize(1 + long, b'c');
    subject.push(0xff);
    subject.extend_from_slice(&second);
    let whole = re.match_at(
        &subject,
        0,
        &MatchOptions::default(),
        &mut MatchState::new(),
        &mut ov,
    );
    match whole {
        Ok(o) => assert_eq!(o.status, MatchStatus::NoMatch, "the whole subject"),
        Err(e) => panic!("the whole subject: got = {e:?}, wanted = no match"),
    }
}

/// #1069: the start-of-match facts made from the program never let an
/// attempt through that the study's facts rule out. `min_dist` charges a
/// back reference nothing, so its minimum length for
/// `^(a|a)*.([bc])\2{40}` is 2 where the study's is 42; with the smaller
/// one the search made the attempt at 0, which `(a|a)*` backtracks
/// 2^30 ways (no memo with a back reference) until the default match
/// limit stops it with `PCRE2_ERROR_MATCHLIMIT`. PCRE2 10.49 returns no
/// match without an attempt: 30 units are fewer than 42. The same with
/// only the heap limit lowered.
#[test]
fn made_start_facts_skip_what_the_study_skips() {
    let pattern = br"^(a|a)*.([bc])\2{40}";
    let subject = [b'a'; 30];
    let mut lowered_heap = MatchOptions::default();
    lowered_heap.limits.heap_limit = 1000;
    for tiered_up in [false, true] {
        let compiled = if tiered_up {
            Regex::new_tiered_up(pattern, &CompileOptions::default())
        } else {
            Regex::new(pattern, &CompileOptions::default())
        };
        let re = compiled.unwrap_or_else(|e| panic!("compile: {e:?}"));
        for (name, options) in [
            ("default limits", MatchOptions::default()),
            ("heap limit lowered", lowered_heap),
        ] {
            let mut ov = [0usize; 6];
            match re.match_at(&subject, 0, &options, &mut MatchState::new(), &mut ov) {
                Ok(o) => assert_eq!(
                    o.status,
                    MatchStatus::NoMatch,
                    "{name}, tiered up {tiered_up}"
                ),
                Err(e) => panic!(
                    "{name}, tiered up {tiered_up}: got = {}, wanted = no match",
                    e.code
                ),
            }
        }
    }
}

/// #568: `/\D|(?0).\x{e9}*/utf` matches `abcd` at 0..4 under
/// `PCRE2_ENDANCHORED`, as a compile option and as a match option, as
/// pcre2test 10.49 does. The 8-bit engine once gave
/// `PCRE2_ERROR_RECURSELOOP`.
#[test]
fn end_anchored_recursion_matches() {
    let pattern = "\\D|(?0).\\x{e9}*";
    check(pattern, UTF | ENDANCHORED, b"abcd", 0, M(0, 4, None));
    check(pattern, UTF, b"abcd", ENDANCHORED, M(0, 4, None));
}

/// #1743: under UCP, `[[:<:]]` and `[[:>:]]` are `\b` plus a lookaround
/// whose word test is the Unicode word property whatever ASCII_BSW says
/// (inline `(?a)`, `(?aW)` or the extra option); the `\b` follows it.
/// Each row was checked with libpcre2 10.49's C API, interpreter and JIT.
#[test]
fn posix_word_lookaround_is_unicode_under_ucp() {
    let utf_ucp = UTF | UCP;
    let a_c0 = "A\u{c0}".as_bytes();
    let rows: &[(&str, u32, u32, &[u8], R)] = &[
        // The fuzz finding.
        (
            r"\w(?a)\w[[:<:]]",
            utf_ucp,
            EXTRA_TURKISH_CASING,
            "\u{660}A\u{c0}".as_bytes(),
            M(0, 3, None),
        ),
        ("(?a)A[[:<:]]", utf_ucp, 0, a_c0, M(0, 1, None)),
        ("(?aW)A[[:<:]]", utf_ucp, 0, a_c0, M(0, 1, None)),
        ("A[[:<:]]", utf_ucp, EXTRA_ASCII_BSW, a_c0, M(0, 1, None)),
        (
            "(?aW)[[:>:]]B",
            utf_ucp,
            0,
            "A\u{c0}B".as_bytes(),
            M(3, 4, None),
        ),
        (
            r"(?a)\x{c0}[[:>:]]",
            utf_ucp,
            0,
            "\u{c0}B".as_bytes(),
            M(0, 2, None),
        ),
        // UCP without UTF: U+00C0 is one code unit.
        ("(?a)A[[:<:]]", UCP, 0, b"A\xc0", M(0, 1, None)),
        // The spelled-out form keeps an ASCII `\w`.
        (r"(?a)A\b(?=\w)", utf_ucp, 0, a_c0, No(None)),
        // ASCII_POSIX leaves `\b` Unicode: no boundary between A and U+00C0.
        ("(?aP)A[[:<:]]", utf_ucp, 0, a_c0, No(None)),
        // Without UCP both halves are ASCII.
        ("A[[:<:]]", UTF, 0, a_c0, No(None)),
        ("(?a)A[[:<:]]", UTF, 0, a_c0, No(None)),
        ("(?a)A[[:<:]]", 0, 0, b"A\xc0", No(None)),
    ];
    for (pattern, options, extra, subject, want) in rows {
        let re = compile_with(
            pattern.as_bytes(),
            CompileOptions {
                extra_options: *extra,
                ..CompileOptions::with_options(*options)
            },
        );
        assert_eq!(run(&re, subject, 0), *want, "{pattern:?} on {subject:?}");
        // The DFA takes the same lowered class; every row is fixed-length,
        // so its longest match is the interpreter's.
        let mut ws = [0i32; 1000];
        let mut ov = [usize::MAX; 2];
        let out = dfa_match(
            &re,
            subject,
            0,
            &MatchOptions::default(),
            &mut ws,
            &mut ov,
            None,
        )
        .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        let got = match out.status {
            MatchStatus::Matched => M(ov[0], ov[1], None),
            _ => No(None),
        };
        assert_eq!(got, *want, "dfa {pattern:?} on {subject:?}");
    }
}

/// #1763: a call the matcher ends with an error (a callout's negative
/// return, the match limit) leaves the last mark it ran in
/// `MatchState::error_mark`, which `pcre2_get_mark` then reports, as
/// libpcre2 10.49's does; a call that errs before the matcher runs, or one
/// with no error, leaves none.
#[test]
fn an_error_leaves_the_last_mark() {
    let mut st = MatchState::new();
    let mut ov = [usize::MAX; 20];
    let mo = MatchOptions::default();
    let name =
        |re: &Regex, st: &MatchState| st.error_mark().and_then(|i| re.mark(i)).map(<[u8]>::to_vec);
    for (pattern, subject, rc, want) in [
        ("(*MARK:mk)a(?C1)b", "xab", codes::ERROR_NOMATCH, Some("mk")),
        ("(*PRUNE:p)a(?C1)b", "xab", codes::ERROR_NOMATCH, Some("p")),
        ("a(*THEN:t)(?C1)b", "xab", -20, Some("t")),
        (
            "(*MARK:A)x(?C1)y|(*MARK:B)a(?C2)",
            "xab",
            codes::ERROR_NOMATCH,
            Some("A"),
        ),
        ("(?C1)(*MARK:mk)ab", "xab", codes::ERROR_NOMATCH, None),
    ] {
        let re = compile_with(pattern.as_bytes(), CompileOptions::default());
        let r = re.match_with_callout(
            subject.as_bytes(),
            0,
            &mo,
            &mut st,
            &mut ov,
            Some(&mut Abort(rc)),
        );
        assert_eq!(r.map_err(|e| e.code), Err(rc), "{pattern}");
        assert_eq!(
            name(&re, &st),
            want.map(|w| w.as_bytes().to_vec()),
            "{pattern}"
        );
        // The next call, with no error, leaves none; nor does an argument error.
        let r = re.match_with_callout(
            subject.as_bytes(),
            0,
            &mo,
            &mut st,
            &mut ov,
            Some(&mut Abort(0)),
        );
        assert!(r.is_ok(), "{pattern}");
        assert_eq!(st.error_mark(), None, "{pattern}");
        let _ = re.match_with_callout(
            subject.as_bytes(),
            0,
            &mo,
            &mut st,
            &mut ov,
            Some(&mut Abort(rc)),
        );
        let r = re.match_with_callout(
            subject.as_bytes(),
            9,
            &mo,
            &mut st,
            &mut ov,
            Some(&mut Abort(rc)),
        );
        assert_eq!(
            r.map_err(|e| e.code),
            Err(codes::ERROR_BADOFFSET),
            "{pattern}"
        );
        assert_eq!(st.error_mark(), None, "{pattern}");
    }
    // An error the VM's driver gives before it starts (a UTF check) is
    // not the last call's mark.
    let re = compile_with(b"(*MARK:mk)a(?C1)b", CompileOptions::with_options(UTF));
    let r = re.match_with_callout(
        b"xab",
        0,
        &mo,
        &mut st,
        &mut ov,
        Some(&mut Abort(codes::ERROR_NOMATCH)),
    );
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_NOMATCH));
    assert_eq!(name(&re, &st), Some(b"mk".to_vec()));
    let r = re.match_with_callout(
        b"xa\xffb",
        0,
        &mo,
        &mut st,
        &mut ov,
        Some(&mut Abort(codes::ERROR_NOMATCH)),
    );
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_UTF8_ERR21));
    assert_eq!(st.error_mark(), None);
    // #1766: nor did the matcher run, so pcre2_get_mark keeps the mark an
    // earlier call left, as libpcre2 10.49's does.
    assert!(!st.error_ran());
    // A callout's return of a UTF error's code is the matcher's.
    let r = re.match_with_callout(
        b"xab",
        0,
        &mo,
        &mut st,
        &mut ov,
        Some(&mut Abort(codes::ERROR_UTF8_ERR1)),
    );
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_UTF8_ERR1));
    assert!(st.error_ran());
    assert_eq!(name(&re, &st), Some(b"mk".to_vec()));
    // The match limit (cg-pcre2-capi's `matching.rs` reports it as libpcre2).
    let re = compile_with(b"(*MARK:A)(a+)+$", CompileOptions::default());
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = 50;
    let r = re.match_with_callout(b"aaaaaaaaaaaaaaaaaaaab", 0, &mo, &mut st, &mut ov, None);
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_MATCHLIMIT));
    assert_eq!(name(&re, &st), Some(b"A".to_vec()));
    assert!(st.error_ran());
    // #1766, at each width: the errors libpcre2 10.49 gives before its
    // first attempt are not the matcher's (`error_ran`), and the match
    // limit, after it, is.
    early_errors_are_not_the_matchers::<u8>(&[0xff]);
    early_errors_are_not_the_matchers::<u16>(&[0xdc00]);
    early_errors_are_not_the_matchers::<u32>(&[0x11_0000]);
}

/// [`an_error_leaves_the_last_mark`]'s rows at one width: `bad` is an
/// invalid UTF subject at that width.
fn early_errors_are_not_the_matchers<U: cg_pcre2::vm::CodeUnit + From<u8>>(bad: &[U]) {
    let units = |s: &str| s.bytes().map(U::from).collect::<Vec<U>>();
    let mut st = MatchState::new();
    let mut ov = [usize::MAX; 20];
    let re = Regex::<U>::new(
        &units("(*MARK:A)(a+)+$"),
        &CompileOptions::with_options(UTF),
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let aaa = units("aaaaaaaaaaaaaaaaaaaab");
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = 50;
    let r = re.match_at(&aaa, 0, &mo, &mut st, &mut ov);
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_MATCHLIMIT));
    assert!(st.error_ran());
    let r = re.match_at(bad, 0, &MatchOptions::default(), &mut st, &mut ov);
    assert!(r.is_err_and(|e| e.code < 0 && e.code >= codes::ERROR_UTF32_ERR2));
    assert!(!st.error_ran());
    let mut heap = MatchOptions::default();
    heap.limits.heap_limit = 0;
    let r = re.match_at(&aaa, 0, &heap, &mut st, &mut ov);
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_HEAPLIMIT));
    assert!(!st.error_ran());
    let mut offset = MatchOptions::default();
    offset.limits.offset_limit = 0;
    let r = re.match_at(&aaa, 0, &offset, &mut st, &mut ov);
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_BADOFFSETLIMIT));
    assert!(!st.error_ran());
}

/// A row of [`accept_ends_a_per_branch_lookbehind`]: a pattern, a
/// subject, and the groups of the match (`None` for no match).
type AcceptRow = (
    &'static str,
    &'static [u8],
    Option<&'static [Option<(usize, usize)>]>,
);

/// #2075: a lookbehind whose branches step back different lengths is
/// compiled per branch (`compile/adv.rs`), and `(*ACCEPT)` in a branch
/// ends the whole assertion, with no choices left (non-atomic) and a
/// condition's mark put back, as libpcre2 10.49 ends it: the issue's
/// table, then the controls both libraries already agreed on, then more
/// shapes. The results are libpcre2 10.49's, through its C API; none
/// leaves a mark.
#[test]
fn accept_ends_a_per_branch_lookbehind() {
    const AB: &[Option<(usize, usize)>] = &[Some((0, 4)), Some((0, 2))];
    let rows: [AcceptRow; 21] = [
        (r"^..(*naplb:b(*ACCEPT)|(ab))\1", b"abab", None),
        (r"^..(*naplb:b(*ACCEPT)|(ab))(?(1)c|x)", b"abc", None),
        (
            r"^..(*naplb:b(*ACCEPT)|ab(*COMMIT))c|abd",
            b"abd",
            Some(&[Some((0, 3))]),
        ),
        (r"^..(?<*b(*ACCEPT)|(ab))\1", b"abab", None),
        (
            r"^user=\w+;(?<*;(*ACCEPT)|(admin;))role=\1$",
            b"user=admin;role=admin;",
            None,
        ),
        (
            r"^Zq7(*naplb:7(*ACCEPT)|q7(*COMMIT))!|Zq7k",
            b"Zq7k",
            Some(&[Some((0, 4))]),
        ),
        (r"^(\w\w\w)(?<*c(*ACCEPT)|(abc))-\2", b"abc-abc", None),
        (r"^...(?<*z(*ACCEPT)|(xyz))(?(1)!|\?)", b"xyz!", None),
        // The controls.
        (r"^.(*naplb:a(*ACCEPT)|(a))(?(1)b|x)", b"ab", None),
        (r"^(*napla:a(*ACCEPT)|(ab))\1", b"abab", None),
        (r"^..(*naplb:b|(ab))\1", b"abab", Some(AB)),
        (r"^..(?<=b(*ACCEPT)|(ab))\1", b"abab", None),
        // A condition's mark is put back, as for one lookbehind.
        (
            r"(?(?<=a(*MARK:x)(*ACCEPT)|bc)q|z)",
            b"aq",
            Some(&[Some((1, 2))]),
        ),
        (
            r"(?(?<=bc|a(*MARK:x)(*ACCEPT))q|z)",
            b"aq",
            Some(&[Some((1, 2))]),
        ),
        // The same lookbehinds written out keep their choices, and so
        // does one whose `(*ACCEPT)` ends an assertion inside a branch.
        (
            r"^..(*napla:(*naplb:b(*ACCEPT))|(*naplb:(ab)))\1",
            b"abab",
            Some(AB),
        ),
        (r"^..(*naplb:(?=b(*ACCEPT))b|(ab))\1", b"abab", Some(AB)),
        // `(*ACCEPT)` in the last branch, in two branches, after
        // backtracking inside a branch, and in a repeated assertion.
        (r"^..(*naplb:(ab)|b(*ACCEPT))\1", b"abab", Some(AB)),
        (
            r"^..(*naplb:(ab)|b(*ACCEPT))c",
            b"abc",
            Some(&[Some((0, 3)), Some((0, 2))]),
        ),
        (r"^..(*naplb:x(*ACCEPT)|b(*ACCEPT)|(ab))\1", b"abab", None),
        (r"^.+(*naplb:(a|ab)(*ACCEPT)|(bab))\2", b"ababab", None),
        (r"^(?:.(*naplb:b(*ACCEPT)|(ab)))+\1", b"ababab", None),
    ];
    for (pattern, subject, want) in rows {
        let re = compile_with(pattern.as_bytes(), CompileOptions::default());
        let mut ov = [usize::MAX; 8];
        let out = re
            .match_at(
                subject,
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        assert_eq!(out.mark, None, "{pattern:?}");
        let Some(want) = want else {
            assert_eq!(out.status, MatchStatus::NoMatch, "{pattern:?}");
            continue;
        };
        assert_eq!(out.status, MatchStatus::Matched, "{pattern:?}");
        let n = usize::try_from(out.captures).unwrap_or_else(|_| panic!());
        let got: Vec<Option<(usize, usize)>> = ov
            .chunks(2)
            .take(n)
            .map(|p| (p[0] != usize::MAX).then_some((p[0], p[1])))
            .collect();
        assert_eq!(got, want, "{pattern:?}");
    }
}

/// More shapes of [`accept_ends_a_per_branch_lookbehind`], with the mark
/// each search leaves: the conditions of both signs on each subject (a
/// negative condition's `(*ACCEPT)` puts its mark back when the
/// condition is false, and a failed search keeps it, as libpcre2 10.49
/// does), and the lookbehind inside another assertion, where the stub
/// ends the lookbehind's lookahead and not the enclosing one. The
/// results are libpcre2 10.49's, through its C API, at 8, 16 and 32 bits.
#[test]
fn accept_ends_a_per_branch_lookbehind_with_marks() {
    let rows: [(AcceptRow, Option<&str>); 20] = [
        (
            (r"(?(?<=a(*ACCEPT)|bc)q|z)", b"aq", Some(&[Some((1, 2))])),
            None,
        ),
        (
            (r"(?(?<=a(*ACCEPT)|bc)q|z)", b"bcq", Some(&[Some((2, 3))])),
            None,
        ),
        (
            (r"(?(?<=a(*ACCEPT)|bc)q|z)", b"z", Some(&[Some((0, 1))])),
            None,
        ),
        ((r"(?(?<=a(*ACCEPT)|bc)q|z)", b"q", None), None),
        (
            (
                r"(?(?<=a(*MARK:x)(*ACCEPT)|bc)q|z)",
                b"bcq",
                Some(&[Some((2, 3))]),
            ),
            None,
        ),
        (
            (
                r"(?(?<=a(*MARK:x)(*ACCEPT)|bc)q|z)",
                b"z",
                Some(&[Some((0, 1))]),
            ),
            None,
        ),
        ((r"(?(?<=a(*MARK:x)(*ACCEPT)|bc)q|z)", b"q", None), None),
        (
            (
                r"(?(?<!a(*MARK:x)(*ACCEPT)|bc)q|z)",
                b"az",
                Some(&[Some((1, 2))]),
            ),
            None,
        ),
        (
            (
                r"(?(?<!a(*MARK:x)(*ACCEPT)|bc)q|z)",
                b"q",
                Some(&[Some((0, 1))]),
            ),
            None,
        ),
        (
            (
                r"(?(?<!a(*MARK:x)(*ACCEPT)|bc)q|z)",
                b"bcz",
                Some(&[Some((2, 3))]),
            ),
            None,
        ),
        (
            (r"(?(?<!a(*MARK:x)(*ACCEPT)|bc)q|z)", b"aq", None),
            Some("x"),
        ),
        (
            (
                r"(?(?<!bc|a(*MARK:x)(*ACCEPT))q|z)",
                b"az",
                Some(&[Some((1, 2))]),
            ),
            None,
        ),
        (
            (r"(?(?<!bc|a(*MARK:x)(*ACCEPT))q|z)", b"aq", None),
            Some("x"),
        ),
        ((r"^(?=..(*naplb:b(*ACCEPT)|(ab))\1)", b"abab", None), None),
        ((r"^(?=..(*naplb:b(*ACCEPT)|(ab))\1)", b"abb", None), None),
        (
            (
                r"^(?=..(*naplb:b|(ab))\1)",
                b"abab",
                Some(&[Some((0, 0)), Some((0, 2))]),
            ),
            None,
        ),
        (
            (r"^(?=..(*naplb:b(*ACCEPT)|(ab)))..\1", b"abab", None),
            None,
        ),
        (
            (r"^..(?<=..(*naplb:b(*ACCEPT)|(ab))\1)", b"abab", None),
            None,
        ),
        (
            (r"^(*napla:..(*naplb:b(*ACCEPT)|(ab))\1)", b"abab", None),
            None,
        ),
        (
            (r"^(*napla:..(*naplb:b(*ACCEPT)|(ab))\1)..\1", b"abab", None),
            None,
        ),
    ];
    check_accept_rows(&rows);
}

/// #2138: [`accept_ends_a_per_branch_lookbehind`] in patterns with
/// recursion or subroutine calls: calls after the lookbehind into its
/// groups or the whole pattern, calls into a branch's group, the
/// lookbehind inside a called group or a DEFINE group, a call from inside
/// a branch, marks, conditions, and controls (an atomic lookbehind, one
/// with no `(*ACCEPT)`). A call returns with the caller's registers, so
/// an `(*ACCEPT)` reached through one ends only the call. The results are
/// libpcre2 10.49's, through its C API, at 8, 16 and 32 bits and with
/// `PCRE2_UTF`.
#[test]
fn accept_ends_a_per_branch_lookbehind_with_recursion() {
    const AB: &[Option<(usize, usize)>] = &[Some((0, 4)), Some((0, 2))];
    let rows: [(AcceptRow, Option<&str>); 22] = [
        (
            (r"^..(*naplb:b(*ACCEPT)|(ab))\1(?2)?(x)?", b"abab", None),
            None,
        ),
        ((r"^..(*naplb:b(*ACCEPT)|(ab))\1(?1)?", b"abab", None), None),
        (
            (r"^..(*naplb:b(*ACCEPT)|(ab))\1(?1)?", b"ababab", None),
            None,
        ),
        ((r"(?<*b(*ACCEPT)|(ab))\1(?R)?", b"abab", None), None),
        ((r"(?<*b(*ACCEPT)|(ab))\1(?R)?", b"xabab", None), None),
        (
            (
                r"^..(*naplb:(?<g>b(*ACCEPT))|(?<z>ab))(?&g)?\k<z>",
                b"abab",
                None,
            ),
            None,
        ),
        (
            (r"^..(*naplb:(b(*ACCEPT))|(ab))\2(?1)?", b"abab", None),
            None,
        ),
        (
            (
                r"^..(?&d)?(?(DEFINE)(?<d>(?<*b(*ACCEPT)|(ab))\2))",
                b"abab",
                Some(&[Some((0, 2))]),
            ),
            None,
        ),
        (
            (r"^..((*naplb:b(*ACCEPT)|(ab))\2)(?1)?", b"abab", None),
            None,
        ),
        (
            (r"^(..(*naplb:b(*ACCEPT)|(ab))\2|x(?1))", b"abab", None),
            None,
        ),
        (
            (r"^x?(..(*naplb:b(*ACCEPT)|(ab))\2)(?R)?", b"abab", None),
            None,
        ),
        (
            (
                r"^..(*naplb:b(*MARK:m)(*ACCEPT)|(ab))\1(?1)?",
                b"abab",
                None,
            ),
            Some("m"),
        ),
        (
            (r"^..(*naplb:b(*ACCEPT:n)|(ab))\1(?R)?", b"abab", None),
            Some("n"),
        ),
        (
            (
                r"(?(?<=a(*ACCEPT)|(bc))q|z)(?1)?",
                b"bcq",
                Some(&[Some((2, 3)), Some((0, 2))]),
            ),
            None,
        ),
        (
            (
                r"(?(?<=a(*ACCEPT)|(bc))q|z)(?1)?",
                b"aq",
                Some(&[Some((1, 2))]),
            ),
            None,
        ),
        (
            (
                r"(?(?<!a(*MARK:x)(*ACCEPT)|(bc))q|z)(?1)?",
                b"az",
                Some(&[Some((1, 2))]),
            ),
            None,
        ),
        (
            (r"(?(?<!a(*MARK:x)(*ACCEPT)|(bc))q|z)(?1)?", b"aq", None),
            Some("x"),
        ),
        (
            (
                r"^..(*naplb:(?<=b(*ACCEPT)|(ab))|(ab))\1(?R)?",
                b"abab",
                None,
            ),
            None,
        ),
        // The controls: an atomic lookbehind, one with no `(*ACCEPT)`,
        // and one whose `(*ACCEPT)` only a recursion reaches.
        ((r"^..(?<=b(*ACCEPT)|(ab))\1(?1)?", b"abab", None), None),
        ((r"^..(*naplb:b|(ab))\1(?1)?", b"abab", Some(AB)), None),
        (
            (
                r"^..(*naplb:a(?(R)(*ACCEPT)|b)|(ab))\1(?1)?",
                b"abab",
                Some(AB),
            ),
            None,
        ),
        (
            (
                r"^..(*naplb:a(?(R)(*ACCEPT)|b)|(ab))\1(?1)?",
                b"ababab",
                Some(&[Some((0, 6)), Some((0, 2))]),
            ),
            None,
        ),
    ];
    check_accept_rows(&rows);
}

/// #2063: a variable-length lookbehind whose branches share one length
/// range (each branch of a variable lookbehind steps back from the
/// lookbehind's shortest length to its own longest, so branches with the
/// same longest length share it) is compiled per branch: all of one
/// branch's lengths are tried before the next branch. The issue's table,
/// its controls, `(*ACCEPT)` in a non-atomic one, a mark and a caseless
/// one. The results are libpcre2 10.49's, through its C API, at 8, 16
/// and 32 bits and in UTF-8 and UTF-32.
#[test]
fn shared_range_lookbehind_steps_back_per_branch() {
    const S: &[Option<(usize, usize)>] = &[Some((2, 3)), Some((1, 2))];
    let rows: [(AcceptRow, Option<&str>); 15] = [
        ((r"(?<=(s)x?|(a)s)\2", b"asa", None), None),
        ((r"(?<=(s)x?|(a)s)(?(2)q|z)", b"asz", Some(S)), None),
        ((r"(?<!sx?|(*SKIP)bb)$", b"as", None), None),
        ((r"(?<=(s)x?|(a)s).", b"asz", Some(S)), None),
        ((r"(?<=ba?|(ab))", b"ab", Some(&[Some((2, 2))])), None),
        // The controls: fixed-length branches, the longer branch first,
        // and branches with different ranges.
        ((r"(?<=(s)|(a)s)\2", b"asa", None), None),
        (
            (
                r"(?<=(a)s|(s)x?)\1",
                b"asa",
                Some(&[Some((2, 3)), Some((0, 1))]),
            ),
            None,
        ),
        ((r"(?<=(s)x?|(a)sy)\2", b"asa", None), None),
        // `(*ACCEPT)` in a non-atomic lookbehind compiled per branch.
        ((r"^..(*naplb:bx?(*ACCEPT)|(ab))\1", b"abab", None), None),
        ((r"^..(*naplb:b(*ACCEPT)x?|(a)x?b)\1", b"abab", None), None),
        ((r"^..(*naplb:bx?(*ACCEPT)|(a)bx?)\1", b"abab", None), None),
        ((r"^..(?<*b(*ACCEPT)|(a)b|cx?)\1", b"abab", None), None),
        // Caseless, a mark, three branches.
        ((r"(?i)(?<=(S)x?|(a)s)\2", b"ASA", None), None),
        (
            (
                r"(?<=(*MARK:p)sx?|(*MARK:q)as)z",
                b"asz",
                Some(&[Some((2, 3))]),
            ),
            Some("p"),
        ),
        ((r"(?<=ax?|bx?|cx?)y", b"zzcy", Some(&[Some((3, 4))])), None),
    ];
    check_accept_rows(&rows);
}

/// #2437: a partial match sees the order a lookbehind's branches are
/// tried in through the hitend, so a quiet pattern's lookbehind whose
/// branches share a range, which a complete match tries length by length,
/// is tried branch by branch under partial matching, as libpcre2 10.49
/// does: in `(?<!x|a?)` at the end of `aa`, `x` steps back 1 and then 0
/// (reading at the end) before `a?` matches. Each row: pattern, compile
/// options, subject, match options, the answers from offsets 0, 1 and 2
/// (libpcre2 10.49's).
#[test]
fn shared_range_lookbehind_partial_sees_the_branch_order() {
    let at = |re: &Regex, subject: &[u8], start: usize, options: u32| -> R {
        let mut ov = [usize::MAX; 20];
        let mut st = MatchState::new();
        let out = re
            .match_at(
                subject,
                start,
                &MatchOptions::with_options(options),
                &mut st,
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{subject:?}: {e:?}"));
        match out.status {
            MatchStatus::Matched => M(ov[0], ov[1], None),
            MatchStatus::Partial => P(ov[0], ov[1]),
            MatchStatus::NoMatch => No(None),
        }
    };
    let p22 = [P(2, 2), P(2, 2), P(2, 2)];
    let none = [No(None), No(None), No(None)];
    type Row = (&'static str, u32, &'static [u8], u32, [R; 3]);
    let rows: [Row; 22] = [
        // The issue's table.
        (r"(?<!x|a?)", 0, b"aa", PARTIAL_SOFT, p22.clone()),
        (r"(?<!x|a?)", 0, b"aa", PARTIAL_HARD, p22.clone()),
        (r"(?<!x|a?)(?C)", 0, b"aa", PARTIAL_SOFT, p22.clone()),
        (
            r"(?<!x|a?)",
            cg_pcre2::options::AUTO_CALLOUT,
            b"aa",
            PARTIAL_SOFT,
            p22.clone(),
        ),
        (r"(?<!x|b?)", 0, b"aa", PARTIAL_SOFT, p22.clone()),
        (r"(?<!b?|x)", 0, b"aa", PARTIAL_SOFT, p22.clone()),
        (r"(?<!xx|b?)", 0, b"aa", PARTIAL_SOFT, p22.clone()),
        (r"(?<!a?|x)", 0, b"aa", PARTIAL_SOFT, none.clone()),
        (
            r"(?<!x|aa?)",
            0,
            b"aa",
            PARTIAL_SOFT,
            [M(0, 0, None), No(None), No(None)],
        ),
        // The fuzz-diff reproducer's pattern.
        (
            r"(?<!x|(?>\N?))",
            MULTILINE | CASELESS,
            b"\xc4\xb0",
            PARTIAL_SOFT,
            [M(0, 0, None), P(2, 2), P(2, 2)],
        ),
        (
            r"(?<!x|(?>\N?))",
            MULTILINE | CASELESS,
            b"\xc4\xb0",
            PARTIAL_HARD,
            [M(0, 0, None), P(2, 2), P(2, 2)],
        ),
        // More shapes: a longer subject, a positive lookbehind, items
        // around the lookbehind, a lookahead in front.
        (
            r"(?<!x|a?)",
            0,
            b"aaa",
            PARTIAL_SOFT,
            [P(3, 3), P(3, 3), P(3, 3)],
        ),
        (r"(?<!x|a?)z", 0, b"aa", PARTIAL_HARD, p22.clone()),
        (
            r"a(?<!x|a?)",
            0,
            b"aa",
            PARTIAL_HARD,
            [P(1, 2), P(1, 2), P(2, 2)],
        ),
        (r"(?=x|a?)(?<!x|a?)", 0, b"aa", PARTIAL_SOFT, p22.clone()),
        (
            r"(?<=x|a?)",
            0,
            b"aa",
            PARTIAL_HARD,
            [M(0, 0, None), M(1, 1, None), P(2, 2)],
        ),
        (
            r"(?<=b|a?)c?",
            0,
            b"ab",
            PARTIAL_HARD,
            [M(0, 0, None), M(1, 1, None), P(2, 2)],
        ),
        (
            r"(?<!ax?|bx?)",
            0,
            b"bb",
            PARTIAL_HARD,
            [M(0, 0, None), P(2, 2), P(2, 2)],
        ),
        (
            r"(?<=ax?|bx?|cx?)",
            0,
            b"ax",
            PARTIAL_HARD,
            [M(1, 1, None), M(1, 1, None), M(2, 2, None)],
        ),
        // Without partial matching the answers are as before.
        (r"(?<!x|a?)", 0, b"aa", 0, none.clone()),
        (
            r"(?<!x|(?>\N?))",
            MULTILINE | CASELESS,
            b"\xc4\xb0",
            0,
            [M(0, 0, None), No(None), No(None)],
        ),
        (
            r"(?<=x|a?)",
            0,
            b"aa",
            0,
            [M(0, 0, None), M(1, 1, None), M(2, 2, None)],
        ),
    ];
    for (pattern, copts, subject, mopts, want) in rows {
        let re = compile_with(pattern.as_bytes(), CompileOptions::with_options(copts));
        for (start, w) in want.iter().enumerate() {
            assert_eq!(
                &at(&re, subject, start, mopts),
                w,
                "{pattern:?} on {subject:?} from {start}, options {mopts:#x}"
            );
        }
        // Twice, so the second partial call runs on the kept compile.
        assert_eq!(&at(&re, subject, 0, mopts), &want[0], "{pattern:?} again");
    }
    // The compile per branch is larger than the pattern's program, and
    // the caller's compiled size limit does not apply to it: the pattern
    // compiled with the limit at its own size still matches partially
    // (libpcre2 10.49, each under the limit at its own PCRE2_INFO_SIZE,
    // 182, 182 and 184: partial 2-2 from offsets 0, 1 and 2, soft and
    // hard).
    for pattern in [r"(?<!x|a?)", r"(?<!x|b?)", r"(?<!xx|b?)"] {
        let size = compile_with(pattern.as_bytes(), CompileOptions::default())
            .info()
            .size;
        let limited = CompileOptions {
            max_pattern_compiled_length: size,
            ..CompileOptions::default()
        };
        let re = compile_with(pattern.as_bytes(), limited);
        assert_eq!(re.info().size, size, "{pattern:?}");
        for mopts in [PARTIAL_SOFT, PARTIAL_HARD] {
            for start in 0..3 {
                assert_eq!(
                    at(&re, b"aa", start, mopts),
                    P(2, 2),
                    "{pattern:?} limited to {size} from {start}, options {mopts:#x}"
                );
            }
        }
    }
}

/// Records the number and position of each callout.
struct Trail<'v>(&'v mut Vec<(u32, usize)>);

impl cg_pcre2::vm::CalloutHandler for Trail<'_> {
    fn callout(&mut self, block: &cg_pcre2::vm::CalloutBlock<'_, u8>) -> i32 {
        self.0.push((block.number, block.current_position));
        0
    }
}

/// A row of [`shared_range_lookbehind_callouts_follow_the_branches`]: a
/// pattern, a subject, the match (`None` for no match) and the callouts.
type TrailRow = (
    &'static str,
    &'static [u8],
    Option<(usize, usize)>,
    &'static [(u32, usize)],
);

/// [`shared_range_lookbehind_steps_back_per_branch`] with callouts, which
/// see the order the branches are tried in: libpcre2 10.49's callouts and
/// results, through its C API.
#[test]
fn shared_range_lookbehind_callouts_follow_the_branches() {
    let rows: [TrailRow; 3] = [
        (
            r"(?<=(?C1)ax?|(?C2)bx?)$",
            b"xx",
            None,
            &[(1, 0), (2, 0), (1, 0), (1, 1), (2, 0), (2, 1)],
        ),
        (
            r"(?<=(?C1)ax?|(?C2)xx?)$",
            b"xx",
            Some((2, 2)),
            &[(1, 0), (2, 0), (1, 0), (1, 1), (2, 0)],
        ),
        (r"(?<!(?C1)ax?|(?C2)bx?)$", b"ax", None, &[(1, 0), (1, 0)]),
    ];
    for (pattern, subject, want, trail) in rows {
        let re = compile_with(pattern.as_bytes(), CompileOptions::default());
        let mut ov = [usize::MAX; 2];
        let mut called = Vec::new();
        let out = re
            .match_with_callout(
                subject,
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
                Some(&mut Trail(&mut called)),
            )
            .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        let got = (out.status == MatchStatus::Matched).then_some((ov[0], ov[1]));
        assert_eq!(got, want, "{pattern:?}");
        assert_eq!(called, trail, "{pattern:?}: callouts");
    }
}

/// [`shared_range_lookbehind_steps_back_per_branch`] with `\K` in a
/// branch (`PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK`), which reports the branch
/// that matched: libpcre2 10.49 tries `xx?` at both lengths first.
#[test]
fn shared_range_lookbehind_reset_match_start_follows_the_branches() {
    let options = CompileOptions {
        extra_options: cg_pcre2::options::EXTRA_ALLOW_LOOKAROUND_BSK,
        ..CompileOptions::default()
    };
    for (pattern, want) in [(r"(?<=xx?|a\Kx?)$", (2, 2)), (r"(?<=a\Kx?|xx?)$", (1, 2))] {
        let re = compile_with(pattern.as_bytes(), options.clone());
        let mut ov = [usize::MAX; 2];
        let out = re
            .match_at(
                b"ax",
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        assert_eq!(out.status, MatchStatus::Matched, "{pattern:?}");
        assert_eq!((ov[0], ov[1]), want, "{pattern:?}");
    }
}

/// Runs rows of [`accept_ends_a_per_branch_lookbehind_with_marks`]: each
/// search's result and the mark it leaves.
fn check_accept_rows(rows: &[(AcceptRow, Option<&str>)]) {
    for &((pattern, subject, want), mark) in rows {
        let re = compile_with(pattern.as_bytes(), CompileOptions::default());
        let mut ov = [usize::MAX; 8];
        let out = re
            .match_at(
                subject,
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        let got_mark = out.mark.and_then(|i| re.mark(i)).map(<[u8]>::to_vec);
        let what = format!("{pattern:?} on {:?}", String::from_utf8_lossy(subject));
        assert_eq!(
            got_mark,
            mark.map(|m| m.as_bytes().to_vec()),
            "{what}: mark"
        );
        let Some(want) = want else {
            assert_eq!(out.status, MatchStatus::NoMatch, "{what}");
            continue;
        };
        assert_eq!(out.status, MatchStatus::Matched, "{what}");
        let n = usize::try_from(out.captures).unwrap_or_else(|_| panic!());
        let got: Vec<Option<(usize, usize)>> = ov
            .chunks(2)
            .take(n)
            .map(|p| (p[0] != usize::MAX).then_some((p[0], p[1])))
            .collect();
        assert_eq!(got, want, "{what}");
    }
}

/// #2078: the recursion loop check's "last used" position moves where
/// libpcre2 10.49's `last_used_ptr` does: a lookbehind too near the
/// start fails inside its own frame (recorded), a possessive group
/// repeat's iteration ends with a frame return (recorded), a
/// scan_substring's end is no return (not recorded), and a repeated
/// reference's try past its minimum fails in place (not recorded). Each
/// row is 10.49's `pcre2_match` answer.
#[test]
fn recursion_loop_check_last_used_follows_upstream() {
    const LOOPS: Result<R, i32> = Err(codes::ERROR_RECURSELOOP);
    let rows: &[(&str, &[u8], Result<R, i32>)] = &[
        // The issue's rows 1 to 6, sites D, B, C, A, B, C.
        (r"(a)(?2)(?(DEFINE)((?(3)|(\1?)(?2))))", b"ab", LOOPS),
        (r"\1|((.?)++)(?R)", b"a", LOOPS),
        (r"(*scs:(1)$)|((*scs:(2))?a?)()(?R)", b"a", LOOPS),
        (
            r"a(?1)(?(DEFINE)((?(2)|((?<!xx))(?1))))",
            b"a",
            Ok(M(0, 1, None)),
        ),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?:b?)*+)(?1))))",
            b"ac",
            Ok(M(0, 2, None)),
        ),
        (
            r"a(b)(*scs:(1)b)(?2)(?(DEFINE)((?(3)c|(^|)(?2))))",
            b"abc",
            Ok(M(0, 3, None)),
        ),
        // The issue's other inputs.
        (r"(q)(?2)(?(DEFINE)((?(3)|(\1?)(?2))))", b"zzqw", LOOPS),
        (
            r"q(?1)(?(DEFINE)((?(2)|((?<!zzz))(?1))))",
            b"yq",
            Ok(M(1, 2, None)),
        ),
        (
            r"q(?1)(?(DEFINE)((?(2)w|((?:k?)*+)(?1))))",
            b"xqw",
            Ok(M(1, 3, None)),
        ),
        // More forms of each site.
        (r"(a)(?2)(?(DEFINE)((?(3)|(\1*)(?2))))", b"ab", LOOPS),
        (r"(a)(?2)(?(DEFINE)((?(3)|(\1*+)(?2))))", b"ab", LOOPS),
        (r"(a)(?2)(?(DEFINE)((?(3)|(\1{0,3})(?2))))", b"ab", LOOPS),
        (
            r"(a)(?2)(?(DEFINE)((?(3)|(\1+)(?2))))",
            b"aab",
            Ok(M(0, 2, None)),
        ),
        // A try in the minimum still records its failure.
        (
            r"(a)(?2)(?(DEFINE)((?(3)|(\1+|)(?2))))",
            b"ab",
            Ok(M(0, 1, None)),
        ),
        (
            r"(a)(?2)(?(DEFINE)((?(3)|(\1++|)(?2))))",
            b"ab",
            Ok(M(0, 1, None)),
        ),
        (
            r"(a)(?2)(?(DEFINE)((?(3)|(\1{2,3}|)(?2))))",
            b"ab",
            Ok(M(0, 1, None)),
        ),
        (r"(a)(?2)(?(DEFINE)((?(3)|(\1?|)(?2))))", b"ab", LOOPS),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?:b?)++)(?1))))",
            b"ac",
            Ok(M(0, 2, None)),
        ),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?:b?){2,}+)(?1))))",
            b"ac",
            Ok(M(0, 2, None)),
        ),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?>b?)*+)(?1))))",
            b"ac",
            Ok(M(0, 2, None)),
        ),
        // A call repeated possessively from two on, of a group that can
        // be empty: `pos_calls`' possessive group.
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?3){2,}+)(?1)))(b?))",
            b"ac",
            Ok(M(0, 2, None)),
        ),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?(1)b?|)*+)(?1))))",
            b"ac",
            Ok(M(0, 2, None)),
        ),
        // Controls, the same in both libraries before and after: the lazy
        // reference, a group around the reference, a one-character
        // lookbehind, the greedy, atomic, bounded and script-run group
        // repeats, and a bare `(?R)`.
        (r"(a)(?2)(?(DEFINE)((?(3)|(\1??)(?2))))", b"ab", LOOPS),
        (
            r"(a)(?2)(?(DEFINE)((?(3)|((?:\1)?)(?2))))",
            b"ab",
            Ok(M(0, 1, None)),
        ),
        (
            r"a(?1)(?(DEFINE)((?(2)|((?<!x))(?1))))",
            b"a",
            Ok(M(0, 1, None)),
        ),
        (r"a(?1)(?(DEFINE)((?(2)c|((?:b?)*)(?1))))", b"ac", LOOPS),
        (r"a(?1)(?(DEFINE)((?(2)c|((?>(?:b?)*))(?1))))", b"ac", LOOPS),
        (
            r"a(?1)(?(DEFINE)((?(2)c|((?:b?){0,3}+)(?1))))",
            b"ac",
            LOOPS,
        ),
        (r"a(?1)(?(DEFINE)((?(2)c|((*sr:b?)*+)(?1))))", b"ac", LOOPS),
        (r"(?R)", b"a", LOOPS),
    ];
    for (pattern, subject, want) in rows {
        assert_eq!(
            try_run(pattern, 0, subject, 0),
            *want,
            "{pattern:?} on {subject:?}"
        );
    }
    // With the check off every row above that loops matches.
    assert_eq!(
        try_run(
            r"(a)(?2)(?(DEFINE)((?(3)|(\1?)(?2))))",
            0,
            b"ab",
            DISABLE_RECURSELOOP_CHECK
        ),
        Ok(M(0, 1, None))
    );
    // In UTF mode 10.49's lookbehind too near the start fails where its
    // walk back stopped, below what is recorded already, so the row
    // above that matches loops.
    assert_eq!(
        try_run(r"a(?1)(?(DEFINE)((?(2)|((?<!xx))(?1))))", UTF, b"a", 0),
        LOOPS
    );
}

/// #2069: every `(*ACCEPT)` walked the whole backtrack stack looking for
/// an open lookaround or call frame, uncounted by `match_limit`. Under
/// `NOTEMPTY` the empty match after `\K` is refused, the loop goes one
/// iteration deeper and the next `(*ACCEPT)` walks a longer stack, so the
/// match was quadratic: 300,000 units took about 46 s in a release build
/// (libpcre2 10.49 answers in 0.03 s). A program with no recursion and no
/// lookaround around the verb now cuts the walk short. Each answer was checked
/// with libpcre2 10.49's C API.
#[test]
fn refused_accept_in_a_loop_is_linear() {
    use cg_pcre2::options::NOTEMPTY;
    let subject = b"a".repeat(300_000);
    let pattern = r"^(?:a(?:\K(*ACCEPT)|))*z";
    let start = std::time::Instant::now();
    check(pattern, 0, &subject, NOTEMPTY, No(None));
    // A lookaround elsewhere in the pattern does not enclose the verb.
    check(&format!("(?=a){pattern}"), 0, &subject, NOTEMPTY, No(None));
    check(
        &format!("{pattern}|(?<=b)c"),
        0,
        &subject,
        NOTEMPTY,
        No(None),
    );
    let took = start.elapsed();
    assert!(took.as_secs() < 30, "took {took:?}");
    // The controls: `(*FAIL)` or a literal in its place, no `NOTEMPTY`,
    // and `NOTEMPTY_ATSTART`, where `\K` moves the start off 0.
    let short = b"a".repeat(80_000);
    check(r"^(?:a(?:\K(*FAIL)|))*z", 0, &short, NOTEMPTY, No(None));
    check(r"^(?:a(?:\Kb|))*z", 0, &short, NOTEMPTY, No(None));
    check(pattern, 0, &short, 0, M(1, 1, None));
    check(pattern, 0, &short, NOTEMPTY_ATSTART, M(1, 1, None));
    // `(*ACCEPT)` still ends the lookaround or the call around it, also
    // over a stack longer than the program, where the walk is cut
    // short when neither is in the program.
    check("(?=(?:a|b)*(*ACCEPT)x)", 0, &short, 0, M(0, 0, None));
    let mut called = short.clone();
    called.push(b'c');
    check(
        "(?1)c((?:a|b)*(*ACCEPT)x)",
        0,
        &called,
        0,
        M(0, 80_001, None),
    );
    // The call after the verb (a DEFINE body stays in place), open when
    // the verb runs (#2209: the recursion register says so).
    check(
        "(?(DEFINE)((?:a|b)*(*ACCEPT)x))(?1)c",
        0,
        &called,
        0,
        M(0, 80_001, None),
    );
    check("a(*ACCEPT)b", 0, b"ac", 0, M(0, 1, None));
    check("(?=a(*ACCEPT)b)a", 0, b"ac", 0, M(0, 1, None));
    check("(?1)(a(*ACCEPT)b)", 0, b"aac", 0, M(0, 2, None));
    check("(*ACCEPT)", 0, b"a", NOTEMPTY, No(None));
    check("(*ACCEPT)a", 0, b"a", NOTEMPTY_ATSTART, M(1, 1, None));
}

/// #2209: #2069's cut stayed out of any program with a recursion, so the
/// refused `(*ACCEPT)` loop was still quadratic there: 80,000 units took
/// about 1.8 s in a release build against 0.013 s for libpcre2 10.49.
/// The walk now reads the VM's recursion register, as upstream's
/// `OP_ACCEPT` reads `Fcurrent_recurse`: with no recursion open and no
/// lookaround around the verb it ends early. Each answer was checked with
/// libpcre2 10.49's C API.
#[test]
fn refused_accept_with_a_recursion_is_linear() {
    use cg_pcre2::options::NOTEMPTY;
    let subject = b"a".repeat(300_000);
    let lp = r"(?:a(?:\K(*ACCEPT)|))*z";
    // Under upstream's default match limit, 10,000,000, as the `hardened`
    // build lowers the default (design 7): the last row runs the loop
    // twice.
    let no_match = |pattern: String| {
        let re = compile_with(pattern.as_bytes(), CompileOptions::with_options(0));
        let mut mo = MatchOptions::with_options(NOTEMPTY);
        mo.limits.match_limit = 10_000_000;
        let mut ov = [usize::MAX; 20];
        let out = re
            .match_at(&subject, 0, &mo, &mut MatchState::new(), &mut ov)
            .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
        assert_eq!(out.status, MatchStatus::NoMatch, "{pattern:?}");
        assert_eq!(out.mark, None, "{pattern:?}");
    };
    let start = std::time::Instant::now();
    // The call after the loop, never run.
    no_match(format!("(?(DEFINE)(x))^{lp}(?1)?"));
    no_match(format!("^{lp}(?1)?(x)"));
    // A call that returned before the loop: its frames stay, paired.
    no_match(format!("^(?1){lp}(a)"));
    // The loop inside the called group: inside the call each `(*ACCEPT)`
    // returns; after the call is skipped, the loop's are refused.
    no_match(format!("^(?1)?({lp})"));
    let took = start.elapsed();
    assert!(took.as_secs() < 30, "took {took:?}");
    // With a recursion open, `(*ACCEPT)` still returns from it.
    let mut called = b"a".repeat(80_000);
    called.push(b'c');
    check(
        "(?(DEFINE)((?:a|b)*(*ACCEPT)x))(?1)c",
        0,
        &called,
        0,
        M(0, 80_001, None),
    );
    check("^(a(?1)?)(*ACCEPT)", 0, b"aaa", NOTEMPTY, M(0, 3, None));
    check("((?:a(*ACCEPT)|b)*z)(?1)", 0, b"bbbbbza", 0, M(0, 7, None));
}
