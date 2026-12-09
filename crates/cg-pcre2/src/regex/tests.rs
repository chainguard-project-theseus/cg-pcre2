use super::*;
use crate::options::{LITERAL, UTF};

// `driver::Gate`'s lead ends an anchored call whose subject starts
// with none of the pattern's literal prefixes, unless the attempt it
// skips would show: a verb's mark is reported with no match.
#[test]
fn gate_lead_keeps_a_mark() {
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let mo = MatchOptions::default();
    let re = Regex::new_tiered_up(b"^/legacy/(.*)$", &CompileOptions::default()).unwrap();
    let r = re
        .match_at(b"/nothing/here", 0, &mo, &mut st, &mut ov)
        .unwrap();
    assert_eq!((r.status, r.mark), (MatchStatus::NoMatch, None));
    let marked =
        Regex::new_tiered_up(b"^(*MARK:m)/legacy/(.*)$", &CompileOptions::default()).unwrap();
    let r = marked
        .match_at(b"/nothing/here", 0, &mo, &mut st, &mut ov)
        .unwrap();
    assert_eq!(r.status, MatchStatus::NoMatch);
    assert_eq!(r.mark.and_then(|i| marked.mark(i)), Some(&b"m"[..]));
}

// A lookaround leaves no trace in the literal prefixes, but the attempt
// runs it before the units the lead would compare, and it can reach the
// match limit there. It is not a literal item, so it ends the run.
#[test]
fn gate_lead_skips_no_lookaround() {
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let mo = MatchOptions::default();
    let subject = [b'a'; 40];
    let status = |re: &Regex, st: &mut MatchState, ov: &mut [usize]| {
        re.match_at(&subject, 0, &mo, st, ov)
            .map(|m| m.status)
            .map_err(|e| e.code)
    };
    // The backreference keeps the memo off, so the lookaround's
    // `(a+)+` runs to the match limit, as it does upstream.
    for p in [
        &b"^(?=(a+)+[bc])(?:ac|ad)\\1"[..],
        b"^(?!(a+)+b)(?:ac|ad)\\1",
        b"^(?(?=(a+)+b)ac|ad)\\1",
    ] {
        let re = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
        assert_eq!(re.program().gate().lead_len(), 0, "{p:?}");
        assert_eq!(
            status(&re, &mut st, &mut ov),
            Err(codes::ERROR_MATCHLIMIT),
            "{p:?}"
        );
    }
    // With `b` the last code unit, upstream rules the call out before
    // the attempt, and so does the search.
    let re = Regex::new_tiered_up(b"^(?=(a+)+b)(?:ac|ad)\\1", &CompileOptions::default()).unwrap();
    assert_eq!(status(&re, &mut st, &mut ov), Ok(MatchStatus::NoMatch));
}

// The lead is the leading literal run: literal and caseless-literal
// items at the head of the pattern, past its anchors, up to 32 units.
// Anything that can backtrack ends it, so the attempt it skips fails
// inside the run with no backtracking.
#[test]
fn gate_lead_is_the_leading_literal_run() {
    let lead = |p: &[u8]| {
        Regex::new_tiered_up(p, &CompileOptions::default())
            .unwrap()
            .program()
            .gate()
            .lead_len()
    };
    assert_eq!(lead(b"^/api/v1/users"), 13);
    assert_eq!(lead(b"^/api/v1/users/(?<id>\\d+)$"), 14);
    assert_eq!(lead(&[b"^".as_slice(), &[b'a'; 40]].concat()), 32);
    assert_eq!(lead(b"(?i)^/static/"), 8);
    assert_eq!(lead(b"^/api$"), 4);
    // A group, an alternation, a repeat or a capture ends the run,
    // even where every alternative starts the same.
    assert_eq!(lead(b"^(?:ac|ad)"), 0);
    assert_eq!(lead(b"^/a(?:pi|bc)"), 2);
    assert_eq!(lead(b"^/a+"), 1);
    assert_eq!(lead(b"^(/api)"), 0);
    // Unanchored: the same run, which every start must fit.
    assert_eq!(lead(b"/api"), 4);
    assert_eq!(lead(br"EXPORT_SYMBOL(_GPL)?\(\w+\)"), 13);
    // A lookbehind whose body is a literal run is skipped; any other ends
    // the run.
    assert_eq!(lead(br"(?<=#include <)linux/[a-z_]+\.h>"), 6);
    assert_eq!(lead(br"^(?<!x)ab"), 2);
    assert_eq!(lead(br"(?<=a|bc)x"), 0);
    assert_eq!(lead(br"(?=a)ab"), 0);
}

// PCRE2_EXTRA_MATCH_LINE (libselinux 3.12's file contexts) gives the
// same lead as the pattern written between `^` and `$`: its group goes
// only around a top-level alternation (#2265).
#[test]
fn gate_lead_under_match_line() {
    let lead = |p: &[u8]| {
        let opts = CompileOptions {
            options: crate::options::DOLLAR_ENDONLY,
            extra_options: crate::options::EXTRA_MATCH_LINE,
            ..CompileOptions::default()
        };
        Regex::new_tiered_up(p, &opts)
            .unwrap()
            .program()
            .gate()
            .lead_len()
    };
    assert_eq!(lead(b"/usr/bin/bash"), 13);
    assert_eq!(lead(b"/usr/lib/modules(/.*)?"), 16);
    assert_eq!(lead(b"/a"), 2);
    assert_eq!(lead(b"/a|/b"), 0);
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let mo = MatchOptions::default();
    let opts = CompileOptions {
        extra_options: crate::options::EXTRA_MATCH_LINE,
        ..CompileOptions::default()
    };
    for (p, s, want) in [
        (&b"/a|/b"[..], &b"/b"[..], MatchStatus::Matched),
        (b"/a|/b", b"/ab", MatchStatus::NoMatch),
        (b"/usr/lib(/.*)?", b"/usr/lib/x", MatchStatus::Matched),
        (b"/usr/lib(/.*)?", b"/usr/libx", MatchStatus::NoMatch),
        (b"x(?m)", b"x\ny", MatchStatus::NoMatch),
    ] {
        let re = Regex::new_tiered_up(p, &opts).unwrap();
        let r = re.match_at(s, 0, &mo, &mut st, &mut ov).unwrap();
        assert_eq!(r.status, want, "{p:?} on {s:?}");
    }
}

// An anchored attempt that backtracks before the units a lead would
// compare can reach the match limit, as upstream's does: the
// alternatives of `(a|a|..)` all start with `a`, and its prefixes agree
// on eight `a`s, but it is no literal run. The backreference keeps the
// memo off.
#[test]
fn gate_lead_skips_no_backtracking_attempt() {
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let status =
        |re: &Regex, s: &[u8], mo: &MatchOptions, st: &mut MatchState, ov: &mut [usize]| {
            re.match_at(s, 0, mo, st, ov)
                .map(|m| m.status)
                .map_err(|e| e.code)
        };
    let mo = MatchOptions::default();
    let re = Regex::new_tiered_up(
        b"^(a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a){8}c\\1",
        &CompileOptions::default(),
    )
    .unwrap();
    assert_eq!(re.program().gate().lead_len(), 0);
    assert_eq!(
        status(&re, b"aaaaaaabcaa", &mo, &mut st, &mut ov),
        Err(codes::ERROR_MATCHLIMIT)
    );
    // Lowered limits: the pattern's own, and the caller's.
    let own = Regex::new_tiered_up(
        b"(*LIMIT_MATCH=100)^(a|a|a|a){8}c\\1",
        &CompileOptions::default(),
    )
    .unwrap();
    assert_eq!(own.program().gate().lead_len(), 0);
    assert_eq!(
        status(&own, b"aaaaaaabcaa", &mo, &mut st, &mut ov),
        Err(codes::ERROR_MATCHLIMIT)
    );
    let mut low = MatchOptions::default();
    low.limits.match_limit = 100;
    let re = Regex::new_tiered_up(b"^(a|a|a|a){8}c\\1", &CompileOptions::default()).unwrap();
    assert_eq!(
        status(&re, b"aaaaaaabcaa", &low, &mut st, &mut ov),
        Err(codes::ERROR_MATCHLIMIT)
    );
}

// With a lead, a limit low enough to trip inside the literal run shows
// the attempt: libpcre2 10.49 reports the match limit for these at a
// limit of 0 (and of 1, where cg-pcre2 counts differently, ABI-004). So a
// pattern with a limit of its own has no lead, and the caller's limits
// below the defaults skip it.
#[test]
fn gate_lead_keeps_lowered_limits() {
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let subject = b"/zzz/xxxxxxxx";
    let own =
        Regex::new_tiered_up(b"(*LIMIT_MATCH=0)^/api/v1/", &CompileOptions::default()).unwrap();
    assert_eq!(own.program().gate().lead_len(), 0);
    let r = own.match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov);
    assert_eq!(
        r.map(|m| m.status).map_err(|e| e.code),
        Err(codes::ERROR_MATCHLIMIT)
    );
    let mut low = MatchOptions::default();
    low.limits.match_limit = 0;
    for p in [&b"^/api/v1/"[..], b"(?i)^/static/"] {
        let re = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
        assert_eq!(re.program().gate().lead_len(), 8, "{p:?}");
        let r = re.match_at(subject, 0, &low, &mut st, &mut ov);
        assert_eq!(
            r.map(|m| m.status).map_err(|e| e.code),
            Err(codes::ERROR_MATCHLIMIT),
            "{p:?}"
        );
    }
    // At LEAD_LIMIT (2) and above, libpcre2's attempt fails inside the run
    // without tripping either limit, so the gate answers no match: at PHP's
    // limits (pcre.backtrack_limit 1000000, pcre.recursion_limit 100000)
    // and at 2. At 1 it makes the attempt, as libpcre2 does.
    let re =
        Regex::new_tiered_up(b"^/api/v1/users/(?<id>\\d+)$", &CompileOptions::default()).unwrap();
    for (m, d, rejects) in [
        (1_000_000, 100_000, true),
        (2, 2, true),
        (1, 2, false),
        (2, 1, false),
    ] {
        let mut mo = MatchOptions::default();
        mo.limits.match_limit = m;
        mo.limits.depth_limit = d;
        assert_eq!(
            re.program().gate().rejects(b"/api/v1/orders/12", 0, &mo),
            rejects,
            "{m} {d}"
        );
        assert!(
            !re.program().gate().rejects(b"/api/v1/users/12", 0, &mo),
            "{m} {d}"
        );
    }
    // A lowered heap limit turns the whole gate off: a first-unit or
    // minimum-length miss that the gate would rule out goes to the
    // engine, which checks the heap as before.
    let mut heap = MatchOptions::default();
    heap.limits.heap_limit = 0;
    for (p, s) in [(&b"^[ab]x+y"[..], &b"c"[..]), (b"^abc", b"a")] {
        let re = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
        assert!(
            re.program().gate().rejects(s, 0, &MatchOptions::default()),
            "{p:?}"
        );
        assert!(!re.program().gate().rejects(s, 0, &heap), "{p:?}");
    }
    // The pattern's own lowered heap limit does the same, and the call
    // reaches the linear engine's heap check, as upstream's.
    for (p, s) in [
        (&b"(*LIMIT_HEAP=0)^(a|b)*c"[..], &b"d"[..]),
        (b"(*LIMIT_HEAP=0)(a|b)*c", b""),
    ] {
        let re = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
        assert!(
            !re.program().gate().rejects(s, 0, &MatchOptions::default()),
            "{p:?}"
        );
        let r = re.match_at(s, 0, &MatchOptions::default(), &mut st, &mut ov);
        assert_eq!(
            r.map(|m| m.status).map_err(|e| e.code),
            Err(codes::ERROR_HEAPLIMIT),
            "{p:?}"
        );
    }
    // A lowered heap limit trips before the attempt reads a unit when
    // the pattern has a capture (the backreference keeps it on the VM).
    let re = Regex::new_tiered_up(b"^/api/v1/(\\d+)\\1", &CompileOptions::default()).unwrap();
    assert_eq!(re.program().gate().lead_len(), 8);
    let mut ov = [0usize; 4];
    let r = re.match_at(subject, 0, &heap, &mut st, &mut ov);
    assert_eq!(
        r.map(|m| m.status).map_err(|e| e.code),
        Err(codes::ERROR_HEAPLIMIT)
    );
    // A lead that skips a lookbehind holds at the default limits only:
    // upstream charges each lookbehind a match call and a frame of depth,
    // so at lowered limits the gate makes the attempt. libpcre2 10.49
    // trips `^(?<!x)ab` on `acb` at a match or depth limit of 2, and
    // `^(?<!x)(?<!y)ab` at a match limit of 3; cg-pcre2's VM counts the
    // lookbehinds its own way (ABI-004), and the gate leaves that answer
    // to it.
    for (p, m, d) in [
        (&br"^(?<!x)ab"[..], 2, 2),
        (br"^(?<!x)ab", 2, 10_000_000),
        (br"^(?<!x)ab", 10_000_000, 2),
        (br"^(?<!x)(?<!y)ab", 2, 10_000_000),
        (br"^(?<!x)(?<!y)ab", 1_000_000, 100_000),
    ] {
        let re = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
        assert_eq!(re.program().gate().lead_len(), 2);
        let mut mo = MatchOptions::default();
        mo.limits.match_limit = m;
        mo.limits.depth_limit = d;
        assert!(
            !re.program().gate().rejects(b"acb", 0, &mo),
            "{} {m} {d}",
            String::from_utf8_lossy(p)
        );
        assert!(
            re.program()
                .gate()
                .rejects(b"acb", 0, &MatchOptions::default())
        );
    }
    let re = Regex::new_tiered_up(br"^(?<!x)(?<!y)ab", &CompileOptions::default()).unwrap();
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = 2;
    let mut ov = [0usize; 2];
    let r = re.match_at(b"acb", 0, &mo, &mut st, &mut ov);
    assert_eq!(
        r.map(|m| m.status).map_err(|e| e.code),
        Err(codes::ERROR_MATCHLIMIT)
    );
}

// `driver::Gate`'s first-unit bitmap lets through every unit a match
// can start with: both cases of a caseless first code unit, and every
// unit of a start bitmap.
#[test]
fn gate_lets_every_first_unit_through() {
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let mo = MatchOptions::default();
    let status = |re: &Regex, s: &[u8], st: &mut MatchState, ov: &mut [usize]| {
        re.match_at(s, 0, &mo, st, ov)
            .map(|m| m.status)
            .map_err(|e| e.code)
    };
    let caseless = Regex::new_tiered_up(b"(?i)^api", &CompileOptions::default()).unwrap();
    for s in [&b"api/v1"[..], b"API/v1", b"Api/v1"] {
        assert_eq!(
            status(&caseless, s, &mut st, &mut ov),
            Ok(MatchStatus::Matched),
            "{s:?}"
        );
    }
    assert_eq!(
        status(&caseless, b"/api", &mut st, &mut ov),
        Ok(MatchStatus::NoMatch)
    );
    let class = Regex::new_tiered_up(b"^[ab]x", &CompileOptions::default()).unwrap();
    for s in [&b"ax"[..], b"bx"] {
        assert_eq!(
            status(&class, s, &mut st, &mut ov),
            Ok(MatchStatus::Matched),
            "{s:?}"
        );
    }
    assert_eq!(
        status(&class, b"cx", &mut st, &mut ov),
        Ok(MatchStatus::NoMatch)
    );
}

// `driver::Gate`'s caseless lead, compared 8 units a word at a time,
// lets a subject of either case through, at the default limits and at
// PHP's, and rules out one that does not fit.
#[test]
fn gate_lead_lets_either_case_through_a_word_at_a_time() {
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let mut php = MatchOptions::default();
    php.limits.match_limit = 1_000_000;
    php.limits.depth_limit = 100_000;
    for (p, len, fit, miss) in [
        (
            &b"(?i)^/static/"[..],
            8,
            &[
                &b"/STATIC/x"[..],
                b"/Static/app.css",
                b"/static/",
                b"/sTaTiC/",
            ][..],
            &[&b"/STATIC_x"[..], b"/statics/", b"/stat1c/app.css"][..],
        ),
        (
            b"(?i)^/static/assets/",
            15,
            &[
                &b"/STATIC/ASSETS/app.css"[..],
                b"/Static/Assets/",
                b"/static/assets/x",
            ][..],
            &[
                &b"/STATIC/ASSETZ/app.css"[..],
                b"/static/assets",
                b"/static_assets/x",
            ][..],
        ),
    ] {
        let re = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
        let gate = re.program().gate();
        assert_eq!(gate.lead_len(), len, "{p:?}");
        for mo in [&MatchOptions::default(), &php] {
            for &s in fit {
                assert!(!gate.rejects(s, 0, mo), "{p:?} {s:?}");
                let r = re.match_at(s, 0, mo, &mut st, &mut ov);
                assert_eq!(
                    r.map(|m| m.status).map_err(|e| e.code),
                    Ok(MatchStatus::Matched),
                    "{p:?} {s:?}"
                );
            }
            for &s in miss {
                assert!(gate.rejects(s, 0, mo), "{p:?} {s:?}");
                let r = re.match_at(s, 0, mo, &mut st, &mut ov);
                assert_eq!(
                    r.map(|m| m.status).map_err(|e| e.code),
                    Ok(MatchStatus::NoMatch),
                    "{p:?} {s:?}"
                );
            }
        }
        // The subjects above ran the first chunk a word at a time.
        assert!(gate.lead.wide[0], "{p:?}");
    }
}

// Under tables whose case pair differs in more than bit 5 (ISO 8859-2's
// A with ogonek, 0xa1 and 0xb1, as `pcre2_maketables` builds them in that
// locale), the gate's lead compares that chunk a unit at a time and lets
// both cases through.
#[test]
fn gate_lead_lets_a_locale_pair_through() {
    use crate::tables::{
        CTYPE_LCLETTER, CTYPE_LETTER, CTYPE_WORD, CTYPES_OFFSET, DEFAULT_TABLES, FCC_OFFSET,
        LCC_OFFSET,
    };
    let mut tables = DEFAULT_TABLES;
    tables[LCC_OFFSET + 0xa1] = 0xb1;
    tables[FCC_OFFSET + 0xa1] = 0xb1;
    tables[FCC_OFFSET + 0xb1] = 0xa1;
    tables[CTYPES_OFFSET + 0xa1] |= CTYPE_LETTER | CTYPE_WORD;
    tables[CTYPES_OFFSET + 0xb1] |= CTYPE_LETTER | CTYPE_LCLETTER | CTYPE_WORD;
    let co = CompileOptions {
        tables: Some(std::sync::Arc::new(tables)),
        ..CompileOptions::default()
    };
    let re = Regex::new_tiered_up(b"(?i)^\\xb1bcdefgh/", &co).unwrap();
    let gate = re.program().gate();
    assert_eq!(gate.lead_len(), 9);
    assert!(matches!(gate.lead.units[0], (0xb1, 0xa1) | (0xa1, 0xb1)));
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let mo = MatchOptions::default();
    for s in [&b"\xb1bcdefgh/x"[..], b"\xa1BCDEFGH/", b"\xa1bCdEfGh/x"] {
        assert!(!gate.rejects(s, 0, &mo), "{s:?}");
        let r = re.match_at(s, 0, &mo, &mut st, &mut ov);
        assert_eq!(
            r.map(|m| m.status).map_err(|e| e.code),
            Ok(MatchStatus::Matched),
            "{s:?}"
        );
    }
    for s in [&b"\xa0bcdefgh/x"[..], b"\xe1bcdefgh/x", b"\xb1bcdefgh_x"] {
        assert!(gate.rejects(s, 0, &mo), "{s:?}");
        let r = re.match_at(s, 0, &mo, &mut st, &mut ov);
        assert_eq!(
            r.map(|m| m.status).map_err(|e| e.code),
            Ok(MatchStatus::NoMatch),
            "{s:?}"
        );
    }
    // The subjects above ran the chunk with the pair a unit at a time and
    // the next a word at a time.
    assert!(!gate.lead.wide[0] && gate.lead.wide[1]);
}

// `driver::Gate` ends a call the start-of-match checks rule out before
// either engine runs, but only where nothing earlier in the call could
// end it otherwise.
#[test]
fn gate_keeps_what_comes_first() {
    let re = Regex::new_tiered_up(b"^/api/v1/users$", &CompileOptions::default()).unwrap();
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let status = |r: Result<MatchOutcome, MatchError>| r.map(|m| m.status).map_err(|e| e.code);
    // Ruled out: too short for the minimum length.
    assert_eq!(
        status(re.match_at(b"/nothing", 0, &MatchOptions::default(), &mut st, &mut ov)),
        Ok(MatchStatus::NoMatch)
    );
    // An invalid UTF subject is an error first.
    let utf = Regex::new_tiered_up(b"^/api", &CompileOptions::with_options(UTF)).unwrap();
    assert_eq!(
        status(utf.match_at(b"\xff", 0, &MatchOptions::default(), &mut st, &mut ov)),
        Err(codes::ERROR_UTF8_ERR21)
    );
    // Partial matching has no minimum length check.
    let partial = MatchOptions::with_options(PARTIAL_SOFT);
    assert_eq!(
        status(re.match_at(b"/api/v1/us", 0, &partial, &mut st, &mut ov)),
        Ok(MatchStatus::Partial)
    );
}

// A memo table left on the state by a memoizing match counts towards
// the next attempt's heap. An attempt of a program with no memo points
// keeps the table, so where it does not fit the limit it gives way as
// the attempt starts (verus/theorems/HL1.md, `start_slack`), not only
// at the next exact measurement, which a short attempt never reaches.
#[test]
fn leftover_memo_table_gives_way_at_attempt_start() {
    use crate::options::CG_PCRE2_EXTRA_NO_LINEAR;
    let cata = Regex::new_tiered_up(b"^(?:a|a)*(?=b)", &CompileOptions::default()).unwrap();
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let subject = vec![b'a'; 20_000];
    // Limits of their own, so the hardened profile's lower defaults do
    // not stop the match before it builds the table.
    let generous = MatchOptions {
        limits: crate::options::MatchLimits {
            match_limit: 10_000_000,
            depth_limit: 10_000_000,
            ..Default::default()
        },
        ..Default::default()
    };
    let r = cata.match_at(&subject, 0, &generous, &mut st, &mut ov);
    assert_eq!(r.map(|m| m.status), Ok(MatchStatus::NoMatch));
    let left = st.scratch.memo_bytes();
    assert!(
        left > 1024,
        "memo table: got = {left} bytes, wanted = more than 1 KiB"
    );

    let o = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..Default::default()
    };
    let lit = Regex::new_tiered_up(b"a", &o).unwrap();
    let mo = MatchOptions {
        limits: crate::options::MatchLimits {
            heap_limit: 1,
            ..Default::default()
        },
        ..Default::default()
    };
    let r = lit.match_at(b"a", 0, &mo, &mut st, &mut ov);
    assert_eq!(r.map(|m| m.status), Ok(MatchStatus::Matched));
    assert_eq!(
        st.scratch.memo_bytes(),
        0,
        "memo table bytes after a 1 KiB attempt"
    );
}

// A match state's VM memory is made by the first call that runs the VM:
// calls the linear engine answers leave it unmade.
#[test]
fn vm_state_waits_for_the_vm() {
    // What the linear engine builds on the first calls, before TIER's window.
    crate::linear::tier_off_for_tests();
    let mut st = MatchState::new();
    let mut ov = [0usize; 4];
    let mo = MatchOptions::default();
    let linear =
        Regex::new_tiered_up(b"^/api/v1/[a-z]+/[0-9]+$", &CompileOptions::default()).unwrap();
    for s in [&b"/api/v1/orders/12"[..], b"/static/x.png", b"/api/v1/x/y"] {
        linear.match_at(s, 0, &mo, &mut st, &mut ov).unwrap();
    }
    assert!(
        !st.scratch.has_vm_state(),
        "VM state after linear calls: got = made, wanted = unmade"
    );
    assert_eq!(st.heap_size(), 0, "heap frames size before a VM call");
    let backref = Regex::new_tiered_up(br"(a+)\1", &CompileOptions::default()).unwrap();
    let r = backref
        .match_at(b"xaaaa", 0, &mo, &mut st, &mut ov)
        .unwrap();
    assert_eq!(r.status, MatchStatus::Matched);
    assert!(
        st.scratch.has_vm_state(),
        "VM state after a VM call: got = unmade, wanted = made"
    );
    assert!(
        st.heap_size() > 0,
        "heap frames size after a VM call: got = 0, wanted > 0"
    );
}

// HL4 (verus/theorems/HL4.md): deep backtracking that only pushes frames
// grows the frame stack to no more than the heap limit leaves, so the VM
// holds no more than the limit. Doubling alone takes the stack past it
// (1088, 4160 and 16448 bytes at these limits).
#[test]
fn vm_vectors_grow_within_heap_limit() {
    use crate::options::CG_PCRE2_EXTRA_NO_LINEAR;
    let o = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..Default::default()
    };
    let re = Regex::new_tiered_up(b"^(?:a|b)*(*FAIL)", &o).unwrap();
    let subject = b"ab".repeat(10_000);
    for kib in [1u32, 3, 10] {
        let mut st = MatchState::new();
        let mut ov = [0usize; 2];
        let mut mo = MatchOptions::default();
        mo.limits.heap_limit = kib;
        let r = re.match_at(&subject, 0, &mo, &mut st, &mut ov);
        assert_eq!(
            r.map(|m| m.status).map_err(|e| e.code),
            Err(codes::ERROR_HEAPLIMIT),
            "{kib} KiB"
        );
        let size = st.heap_size();
        let limit = kib as usize * 1024;
        assert!(
            size <= limit,
            "heap frames size at {kib} KiB: got = {size}, wanted <= {limit}"
        );
    }
}

// CVE-2026-86145's reproducer: nested lookaheads and a recursion under a
// 4 KiB heap limit, matched against `a`.
#[test]
fn nested_lookahead_recursion_under_small_heap_limit() {
    let re = Regex::new_tiered_up(
        b"(*LIMIT_HEAP=4)(?=(?=(?=(?=(?=(?=(?=(?=a))(?R))))))).",
        &CompileOptions::default(),
    )
    .unwrap();
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let r = re.match_at(b"a", 0, &MatchOptions::default(), &mut st, &mut ov);
    assert_eq!(
        r.map(|m| m.status).map_err(|e| e.code),
        Err(codes::ERROR_RECURSELOOP)
    );
    let size = st.heap_size();
    assert!(
        size <= 4 * 1024,
        "heap frames size: got = {size}, wanted <= 4096"
    );
}

// CVE-2016-3191's reproducers (testinput8, which the conformance check
// skips): `(*ACCEPT)` inside 100 nested groups overflowed upstream's fixed
// compile workspace. Open, it is upstream's error 114 at the pattern's end;
// closed, it compiles.
#[test]
fn accept_in_deep_nesting() {
    let mut p = b"([00]".repeat(100);
    p.extend_from_slice(b"(*ACCEPT)");
    let e = Regex::new_tiered_up(&p, &CompileOptions::default()).unwrap_err();
    assert_eq!(
        e,
        CompileError {
            code: 114,
            offset: 509
        }
    );
    p.extend_from_slice(&b")".repeat(100));
    let re = Regex::new_tiered_up(&p, &CompileOptions::default()).unwrap();
    assert_eq!(re.capture_count(), 100);
}

#[test]
fn regex_is_send_and_sync() {
    fn shared<T: Send + Sync>() {}
    shared::<Regex>();
}

#[test]
fn compile() {
    let re = Regex::new_tiered_up(b"(a)+", &CompileOptions::default()).unwrap();
    assert_eq!(re.capture_count(), 1);
    assert_eq!(re.pattern(), b"(a)+");
    assert!(Regex::new_tiered_up(b"(*sr:a)", &CompileOptions::default()).is_ok());
}

// Negative: the option and length checks run before the engine.
#[test]
fn compile_checks_arguments_first() {
    let e = Regex::new_tiered_up(b"a", &CompileOptions::with_options(1 << 28)).unwrap_err();
    assert_eq!(
        e,
        CompileError {
            code: 117,
            offset: 0
        }
    );
    let e = Regex::new_tiered_up(b"a", &CompileOptions::with_options(LITERAL | 0x80)).unwrap_err();
    assert_eq!(e.code, 192);
    let short = CompileOptions {
        max_pattern_length: 1,
        ..CompileOptions::with_options(UTF)
    };
    assert_eq!(Regex::new_tiered_up(b"ab", &short).unwrap_err().code, 188);
}

fn fake(names: &[u8], entry: u32, count: u32, marks: &[u8]) -> Regex {
    Regex {
        pattern: Box::default(),
        options: CompileOptions::default(),
        info: Info {
            name_entry_size: entry,
            name_count: count,
            ..Info::default()
        },
        name_table: names.into(),
        marks: marks.into(),
        program: engine::Program::default(),
        tiered: engine::Tiered::of(None),
        dfa: OnceLock::new(),
        ordered: OnceLock::new(),
    }
}

#[test]
fn names_and_marks() {
    let re = fake(b"\x00\x02ab\0\0\x01\x00xyz\0", 6, 2, b"\x02hi\0\x01Z\0");
    let names: Vec<_> = re.names().collect();
    assert_eq!(names, vec![(2, &b"ab"[..]), (256, &b"xyz"[..])]);
    assert_eq!(re.mark(1), Some(&b"hi"[..]));
    assert_eq!(re.mark(5), Some(&b"Z"[..]));
    // Negative: indexes outside the table give None, never a panic.
    assert_eq!(re.mark(0), None);
    assert_eq!(re.mark(99), None);
    assert_eq!(fake(b"\x00", 1, 1, b"\x09ab").mark(1), None);
    assert_eq!(fake(b"\x00\x01", 2, 1, b"").names().count(), 0);
}

// Negative: match argument checks, in upstream's order, before the
// engine; nothing is written to the ovector.
#[test]
fn match_checks_arguments_first() {
    let re = fake(b"", 0, 0, b"");
    let mut st = MatchState::new();
    let mut ov = [7usize; 4];
    let mut run = |start, options: MatchOptions| {
        re.match_at(b"abc", start, &options, &mut st, &mut ov)
            .unwrap_err()
            .code
    };
    assert_eq!(
        run(0, MatchOptions::with_options(0x8000)),
        codes::ERROR_BADOPTION
    );
    assert_eq!(
        run(4, MatchOptions::with_options(0x8000)),
        codes::ERROR_BADOPTION
    );
    assert_eq!(run(4, MatchOptions::default()), codes::ERROR_BADOFFSET);
    assert_eq!(
        run(0, MatchOptions::with_options(PARTIAL_SOFT | ENDANCHORED)),
        codes::ERROR_BADOPTION
    );
    let mut limited = MatchOptions::default();
    limited.limits.offset_limit = 1;
    assert_eq!(run(0, limited), codes::ERROR_BADOFFSETLIMIT);
    // A test-only object has no program: the engine's internal error.
    assert_eq!(run(3, MatchOptions::default()), codes::ERROR_INTERNAL);
    assert_eq!(ov, [7; 4]);
    assert_eq!(st.heap_size(), 0);
}

// An unanchored pattern's lead rules a call out when no start in the rest
// of the subject fits it, under the default limits only: upstream makes
// an attempt at each start its first-unit scan leaves, and with a lowered
// limit one of them can trip it (libpcre2 10.49: `\/api` at `/xpi/zzz/ap`
// is PCRE2_ERROR_MATCHLIMIT with a match limit of 1 and
// PCRE2_ERROR_DEPTHLIMIT with a depth limit of 1, no match otherwise), so
// under one the call goes to the engine, whose counts are ABI-004's.
// Each attempt's match calls count from 0 (pcre2_match.c's bumpalong loop
// resets `match_call_count`), so the default limits cannot trip.
#[test]
fn gate_lead_rules_out_unanchored_calls_under_the_default_limits() {
    let mut st = MatchState::new();
    let mut ov = [0usize; 2];
    let re = Regex::new_tiered_up(b"/api", &CompileOptions::default()).unwrap();
    let gate = re.program().gate();
    let status = |mo: &MatchOptions, s: &[u8], st: &mut MatchState, ov: &mut [usize]| {
        re.match_at(s, 0, mo, st, ov)
            .map(|m| m.status)
            .map_err(|e| e.code)
    };
    let mo = MatchOptions::default();
    let s = b"/xpi/zzz/ap";
    assert!(gate.rejects(s, 0, &mo), "default limits: rejects");
    assert_eq!(status(&mo, s, &mut st, &mut ov), Ok(MatchStatus::NoMatch));
    // A start that fits is left to the search, at any position.
    for (s, at) in [(&b"/api"[..], 0), (b"xx/api", 2), (b"/ap/ap/aPi/api", 10)] {
        assert!(!gate.rejects(s, 0, &mo), "{s:?}: rejects");
        let mut ov = [0usize; 2];
        assert_eq!(status(&mo, s, &mut st, &mut ov), Ok(MatchStatus::Matched));
        assert_eq!(ov, [at, at + 4], "{s:?}: ovector");
    }
    // Before the start offset does not count.
    assert!(gate.rejects(b"/api/x", 1, &mo), "from 1: rejects");
    // A rest longer than the scan's bound goes to the engine's prefilter.
    let long = b"/xpi".repeat(crate::driver::LEAD_SCAN_MAX / 4 + 1);
    assert!(!gate.rejects(&long, 0, &mo), "long rest: rejects");
    assert!(gate.rejects(&long, 8, &mo), "short rest: rejects");
    assert_eq!(
        status(&mo, &long, &mut st, &mut ov),
        Ok(MatchStatus::NoMatch)
    );
    let mut low = MatchOptions::default();
    low.limits.match_limit = 1;
    assert!(!gate.rejects(s, 0, &low), "match limit 1: rejects");
    let mut low = MatchOptions::default();
    low.limits.depth_limit = 1;
    assert!(!gate.rejects(s, 0, &low), "depth limit 1: rejects");
    let mut low = MatchOptions::default();
    low.limits.heap_limit = 0;
    assert!(!gate.rejects(s, 0, &low), "heap limit 0: rejects");
    // A callout, a verb or a limit of the pattern's own keeps every attempt: no
    // lead.
    for p in [&b"/api(?C1)"[..], b"/api(*MARK:m)", b"(*LIMIT_MATCH=5)/api"] {
        let re = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
        assert_eq!(re.program().gate().lead_len(), 0, "{p:?}");
    }
    // grep -P's patterns 1 and 3: (pattern, line, matches, ruled out).
    let p1 = br"EXPORT_SYMBOL(_GPL)?\(\w+\)";
    let p3 = br"(?<=#include <)linux/[a-z_]+\.h>";
    for (p, line, m, out) in [
        (
            &p1[..],
            &b"\tEXPORT_SYM(x); EXPORT_SYMBOL_GPL x"[..],
            false,
            false,
        ),
        (p1, b"\tEXPORT_X(x); EXPORT(y) EXPO", false, true),
        (p1, b"EXPORT_SYMBOL_GPL(foo);", true, false),
        (p3, b"#include <asm/linux.h> /* linu */", false, true),
        (p3, b"#include <linux/module.h>", true, false),
        (p3, b"linux/a.h>", false, false),
    ] {
        let re = Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
        let mut ov = [0usize; 2];
        let r = re.match_at(line, 0, &mo, &mut st, &mut ov).unwrap().status;
        assert_eq!(r == MatchStatus::Matched, m, "{p:?} at {line:?}: matched");
        assert_eq!(
            re.program().gate().rejects(line, 0, &mo),
            out,
            "{p:?} at {line:?}: rejects"
        );
    }
}

// A UTF pattern's gate runs as a non-UTF one's, after its subject check:
// a call the lead rules out whose subject fails the check goes to the
// search, which reports the error upstream's check does before any
// start-of-match check. Under `PCRE2_NO_UTF_CHECK` there is no check, and
// under `PCRE2_MATCH_INVALID_UTF` the check reports no error, so the gate
// rules the call out directly.
#[test]
fn gate_lead_rules_out_utf_calls_after_the_subject_check() {
    use crate::options::{MATCH_INVALID_UTF, NO_UTF_CHECK};
    let mut st = MatchState::new();
    let p3 = br"(?<=#include <)linux/[a-z_]+\.h>";
    let mo = MatchOptions::default();
    let unchecked = MatchOptions::with_options(NO_UTF_CHECK);
    let utf = Regex::new_tiered_up(p3, &CompileOptions::with_options(UTF)).unwrap();
    let gate = utf.program().gate();
    assert!(
        !gate.on && gate.utf_check.is_some() && gate.lead.len > 0,
        "{gate:?}"
    );
    for (line, out) in [
        (&b"#include <asm/linux.h> /* linu */"[..], true),
        ("#include <stdio.h> // caf\u{e9}".as_bytes(), true),
        (b"#include <linux/module.h>", false),
    ] {
        assert_eq!(gate.rejects(line, 0, &mo), out, "{line:?}: rejects");
        let mut ov = [0usize; 2];
        let r = utf.match_at(line, 0, &mo, &mut st, &mut ov).unwrap().status;
        assert_eq!(r == MatchStatus::Matched, !out, "{line:?}: matched");
    }
    // A subject that fails the check: the error, not the gate's no match.
    let bad = b"#include <stdio.h> \xff";
    assert!(!gate.rejects(bad, 0, &mo), "invalid subject: rejects");
    let mut ov = [0usize; 2];
    assert!(
        utf.match_at(bad, 0, &mo, &mut st, &mut ov).is_err(),
        "invalid subject: error"
    );
    assert!(gate.rejects(bad, 0, &unchecked), "NO_UTF_CHECK: rejects");
    // Under MATCH_INVALID_UTF the check reports no error.
    let invalid =
        Regex::new_tiered_up(p3, &CompileOptions::with_options(UTF | MATCH_INVALID_UTF)).unwrap();
    let gate = invalid.program().gate();
    assert!(gate.rejects(bad, 0, &mo), "MATCH_INVALID_UTF: rejects");
    let mut ov = [0usize; 2];
    assert_eq!(
        invalid
            .match_at(bad, 0, &mo, &mut st, &mut ov)
            .unwrap()
            .status,
        MatchStatus::NoMatch
    );
    let mut ov = [0usize; 2];
    let line = b"\xff#include <linux/a.h>";
    assert!(
        !gate.rejects(line, 0, &mo),
        "MATCH_INVALID_UTF, a fit: rejects"
    );
    assert_eq!(
        invalid
            .match_at(line, 0, &mo, &mut st, &mut ov)
            .unwrap()
            .status,
        MatchStatus::Matched
    );
}

// A ruled-out call reports the error `check_args` would: the subject is
// checked from the pattern's longest lookbehind before the start offset
// (P3's is 10), so a bad byte there is an error, and a start offset inside
// a character is `PCRE2_ERROR_BADUTFOFFSET`. Each call is one the checks
// alone rule out (`NO_UTF_CHECK`: rejects).
#[test]
fn gate_lead_checks_a_utf_subject_as_check_args_does() {
    use crate::options::NO_UTF_CHECK;
    let mut st = MatchState::new();
    let utf = Regex::new_tiered_up(
        br"(?<=#include <)linux/[a-z_]+\.h>",
        &CompileOptions::with_options(UTF),
    )
    .unwrap();
    let gate = utf.program().gate();
    let mo = MatchOptions::default();
    let unchecked = MatchOptions::with_options(NO_UTF_CHECK);
    let cafe = "#include <caf\u{e9}>".as_bytes();
    let inside = cafe.iter().position(|&b| b == 0xa9).unwrap();
    for (line, start, code) in [
        (&b"\xff#include <stdio.h>"[..], 1, codes::ERROR_UTF8_ERR21),
        (cafe, inside, codes::ERROR_BADUTFOFFSET),
    ] {
        assert!(
            gate.rejects(line, start, &unchecked),
            "{line:?} at {start}: NO_UTF_CHECK rejects: got = false, wanted = true"
        );
        assert!(
            !gate.rejects(line, start, &mo),
            "{line:?} at {start}: rejects: got = true, wanted = false"
        );
        let mut ov = [0usize; 2];
        let got = utf
            .match_at(line, start, &mo, &mut st, &mut ov)
            .map(|m| m.status);
        assert!(
            matches!(got, Err(ref e) if e.code == code),
            "{line:?} at {start}: got = {got:?}, wanted = error {code}"
        );
    }
}

// GNU grep 3.12's compile in a UTF-8 locale (src/pcresearch.c: UTF,
// MATCH_INVALID_UTF and UCP on top of DOLLAR_ENDONLY and
// EXTRA_ASCII_BSD), called with options 0 per line: UCP leaves the gate and
// its lead on for P3, whose lead is the literal `linux/`.
#[test]
fn gate_lead_rules_out_grep_utf8_lines() {
    use crate::options::{DOLLAR_ENDONLY, EXTRA_ASCII_BSD, MATCH_INVALID_UTF, UCP};
    let mut co = CompileOptions::with_options(UTF | MATCH_INVALID_UTF | UCP | DOLLAR_ENDONLY);
    co.extra_options = EXTRA_ASCII_BSD;
    let re = Regex::new_tiered_up(br"(?<=#include <)linux/[a-z_]+\.h>", &co).unwrap();
    let gate = re.program().gate();
    assert!(
        gate.on && gate.lead.len == 6 && gate.utf_check.is_none(),
        "{gate:?}"
    );
    let mo = MatchOptions::default();
    let mut st = MatchState::new();
    for (line, m) in [
        ("#include <stdio.h> /* caf\u{e9} */".as_bytes(), false),
        (b"#include <linux/module.h>", true),
    ] {
        assert_eq!(
            re.program().gate().rejects(line, 0, &mo),
            !m,
            "{line:?}: rejects"
        );
        let mut ov = [0usize; 2];
        let r = re.match_at(line, 0, &mo, &mut st, &mut ov).unwrap().status;
        assert_eq!(r == MatchStatus::Matched, m, "{line:?}: matched");
    }
}

// Under MATCH_INVALID_UTF an anchored search starts at the first valid
// fragment, which can be past the start offset: `abc` anchored matches
// `\x80abc` at 1..4. The gate checks such a pattern as an unanchored one,
// so its lead is looked for at every start, not only at the start offset
// (#698's review). The unanchored scan looks at every position, a
// fragment's included.
#[test]
fn gate_lead_follows_invalid_utf_fragments() {
    use crate::options::{ANCHORED, MATCH_INVALID_UTF};
    let mut st = MatchState::new();
    let mo = MatchOptions::default();
    for opts in [UTF | MATCH_INVALID_UTF | ANCHORED, UTF | MATCH_INVALID_UTF] {
        let re = Regex::new_tiered_up(b"abc", &CompileOptions::with_options(opts)).unwrap();
        let gate = re.program().gate();
        assert!(!gate.anchored, "{opts:#x}: {gate:?}");
        for s in [&b"\x80abc"[..], b"\xffabc"] {
            assert!(!gate.rejects(s, 0, &mo), "{opts:#x} {s:?}: rejects");
            let mut ov = [0usize; 2];
            let r = re.match_at(s, 0, &mo, &mut st, &mut ov).unwrap();
            assert_eq!(
                (r.status, ov),
                (MatchStatus::Matched, [1, 4]),
                "{opts:#x} {s:?}"
            );
        }
        // No start fits: ruled out, as the search finds.
        let s = b"\xffab\xffc";
        assert!(gate.rejects(s, 0, &mo), "{opts:#x} {s:?}: rejects");
        let mut ov = [0usize; 2];
        let r = re.match_at(s, 0, &mo, &mut st, &mut ov).unwrap();
        assert_eq!(r.status, MatchStatus::NoMatch, "{opts:#x} {s:?}");
    }
}

// The 16- and 32-bit gate has no lead (it is 8-bit only), so a UTF
// pattern's calls are ruled out by the minimum length alone, and a call
// under it checks its subject first, as at 8 bits: `abc` (minimum length
// 3) on two units is the UTF error when the subject is invalid, and no
// match under NO_UTF_CHECK or when it is valid. Under MATCH_INVALID_UTF an
// anchored `abc` matches after an invalid unit. Each answer is pcre2test
// 10.49's (`-16` and `-32`).
fn gate_checks_a_wide_utf_subject<U: CodeUnit>(
    units: fn(&[u32]) -> Vec<U>,
    rows: &[(&[u32], usize, i32)],
    bad_lead: u32,
) {
    use crate::options::{ANCHORED, MATCH_INVALID_UTF, NO_UTF_CHECK};
    let width = core::mem::size_of::<U>() * 8;
    let mut st = MatchState::new();
    let re = Regex::<U>::new_tiered_up(
        &units(&[0x61, 0x62, 0x63]),
        &CompileOptions::with_options(UTF),
    )
    .unwrap();
    let gate = re.program().gate();
    assert!(
        !gate.on && gate.utf_check.is_some() && gate.min_length == 3 && gate.lead.len == 0,
        "{width}-bit: {gate:?}"
    );
    let mo = MatchOptions::default();
    let unchecked = MatchOptions::with_options(NO_UTF_CHECK);
    for &(s, start, code) in rows {
        let s = units(s);
        assert!(
            gate.rejects(&s, start, &unchecked),
            "{width}-bit {s:x?} at {start}: NO_UTF_CHECK rejects: got = false, wanted = true"
        );
        let mut ov = [0usize; 2];
        let got = re
            .match_at(&s, start, &mo, &mut st, &mut ov)
            .map(|m| m.status);
        if code == 0 {
            assert!(
                gate.rejects(&s, start, &mo),
                "{width}-bit {s:x?} at {start}: rejects: got = false, wanted = true"
            );
            assert!(
                matches!(got, Ok(MatchStatus::NoMatch)),
                "{width}-bit {s:x?} at {start}: got = {got:?}, wanted = no match"
            );
        } else {
            assert!(
                !gate.rejects(&s, start, &mo),
                "{width}-bit {s:x?} at {start}: rejects: got = true, wanted = false"
            );
            assert!(
                matches!(got, Err(ref e) if e.code == code),
                "{width}-bit {s:x?} at {start}: got = {got:?}, wanted = error {code}"
            );
        }
    }
    let re = Regex::<U>::new_tiered_up(
        &units(&[0x61, 0x62, 0x63]),
        &CompileOptions::with_options(UTF | MATCH_INVALID_UTF | ANCHORED),
    )
    .unwrap();
    let s = units(&[bad_lead, 0x61, 0x62, 0x63]);
    assert!(
        !re.program().gate().rejects(&s, 0, &mo),
        "{width}-bit MATCH_INVALID_UTF: rejects"
    );
    let mut ov = [0usize; 2];
    let r = re.match_at(&s, 0, &mo, &mut st, &mut ov).unwrap();
    assert_eq!(
        (r.status, ov),
        (MatchStatus::Matched, [1, 4]),
        "{width}-bit MATCH_INVALID_UTF"
    );
}

#[test]
fn gate_checks_a_16_bit_utf_subject() {
    gate_checks_a_wide_utf_subject::<u16>(
        |s| s.iter().map(|&c| u16::try_from(c).unwrap()).collect(),
        &[
            (&[0xd800, 0x61], 0, codes::ERROR_UTF16_ERR2),
            (&[0x78, 0x78, 0xdc00, 0x61], 2, codes::ERROR_BADUTFOFFSET),
            (&[0x61, 0x62], 0, 0),
            (&[0xe9, 0x61, 0x62], 1, 0),
        ],
        0xd800,
    );
}

#[test]
fn gate_checks_a_32_bit_utf_subject() {
    gate_checks_a_wide_utf_subject::<u32>(
        <[u32]>::to_vec,
        &[
            (&[0x11_0000, 0x61], 0, codes::ERROR_UTF32_ERR2),
            (&[0x61, 0x62], 0, 0),
        ],
        0x11_0000,
    );
}

// An anchored UTF pattern's lead rules a call out through the whole gate,
// after its subject check: `^abc` under PCRE2_UTF is no match on `xbcd`
// and the UTF error on `xbc\xff`, as pcre2test 10.49 answers. The one-pass
// entry's lead check alone (`rejects_lead`) is for a gate that needs no
// subject check, so the entry never answers `xbc\xff` with no match.
#[test]
fn gate_lead_rules_out_anchored_utf_calls_after_the_subject_check() {
    use crate::options::NO_UTF_CHECK;
    let mut st = MatchState::new();
    let re = Regex::new_tiered_up(b"^abc", &CompileOptions::with_options(UTF)).unwrap();
    let gate = re.program().gate();
    assert!(
        !gate.on && gate.utf_check.is_some() && gate.anchored && gate.lead.len == 3,
        "{gate:?}"
    );
    let mo = MatchOptions::default();
    assert!(
        gate.rejects(b"xbcd", 0, &mo),
        "xbcd: rejects: got = false, wanted = true"
    );
    assert!(
        !gate.rejects_lead(b"xbcd", 0, &mo),
        "xbcd: rejects_lead: got = true, wanted = false"
    );
    let mut ov = [0usize; 2];
    let r = re.match_at(b"xbcd", 0, &mo, &mut st, &mut ov).unwrap();
    assert_eq!(r.status, MatchStatus::NoMatch, "xbcd");
    let bad = b"xbc\xff";
    assert!(
        !gate.rejects(bad, 0, &mo),
        "xbc\\xff: rejects: got = true, wanted = false"
    );
    assert!(
        gate.rejects(bad, 0, &MatchOptions::with_options(NO_UTF_CHECK)),
        "xbc\\xff, NO_UTF_CHECK: rejects: got = false, wanted = true"
    );
    let got = re.match_at(bad, 0, &mo, &mut st, &mut ov).map(|m| m.status);
    assert!(
        matches!(got, Err(ref e) if e.code == codes::ERROR_UTF8_ERR21),
        "xbc\\xff: got = {got:?}, wanted = error {}",
        codes::ERROR_UTF8_ERR21
    );
    let native = re
        .match_native(bad, 0, &mo, &mut ov)
        .map(|r| r.map(|m| m.status));
    assert!(
        matches!(native, None | Some(Err(_))),
        "xbc\\xff, the one-pass entry: got = {native:?}, wanted = none or the error"
    );
}

/// A pattern, its compile options, the units of its random subjects, and
/// its fixed subjects.
type WidePattern = (String, u32, Vec<u8>, Vec<Vec<u8>>);

/// Patterns whose one-pass tables search with `onepass::WIDE` slots, with
/// their options, the units their random subjects are made of, and fixed
/// subjects: of 9 to 16 groups, rebar's UnicodeData fields (multiline),
/// single-unit groups (caseless), a dot per group (dotall), and digit
/// groups with literal separators; and of 8 to 15 groups with a tail `$`
/// not under multiline, which adds the synthetic group that captures a
/// final newline (so 8 groups and it make 9), with subjects that match
/// with and without that newline.
fn wide_patterns() -> Vec<WidePattern> {
    use crate::options::{CASELESS, DOTALL, MULTILINE};
    let mut v = Vec::new();
    for k in 9..=16u8 {
        let n = usize::from(k);
        v.push((
            format!("^([0-9A-F]+){}$", ";([^;]*)".repeat(n - 1)),
            MULTILINE,
            b"0C;;;fx\n".to_vec(),
            Vec::new(),
        ));
        let units: String = (0..k)
            .map(|i| format!("([{}x])", char::from(b'a' + i)))
            .collect();
        let mut letters: Vec<u8> = (0..k).map(|i| b'a' + i).collect();
        letters.extend_from_slice(b"ABx ");
        v.push((format!("^{units}"), CASELESS, letters, Vec::new()));
        v.push(("(.)".repeat(n), DOTALL, b"ab\nc ".to_vec(), Vec::new()));
        v.push((
            format!("^{}", vec![r"(\d+)"; n].join("-")),
            CASELESS,
            b"12-3-x".to_vec(),
            Vec::new(),
        ));
    }
    for k in 8..=15u8 {
        let groups: String = (0..k)
            .map(|i| format!("({})", char::from(b'a' + i)))
            .collect();
        let s: Vec<u8> = (0..k).map(|i| b'a' + i).collect();
        let mut units = s.clone();
        units.extend_from_slice(b"\nx");
        let with = |pre: &[u8], post: &[u8]| [pre, &s, post].concat();
        let fixed = vec![
            with(b"", b"\n"),
            with(b"", b""),
            with(b"", b"\n\n"),
            with(b"x", b"\n"),
            with(b"", b"\nx"),
            [&s[1..], b"\n"].concat(),
        ];
        v.push((format!("^{groups}$"), 0, units, fixed));
    }
    v
}

// With no JIT, on every architecture, a pattern of 9 to 16 groups (a tail
// `$`'s synthetic group among them) runs on the linear engine: the 16-slot
// search (`linear::exec`) declines the calls it cannot answer at 16 slots,
// and the wide search (`engine::run_linear_wide`, `linear::exec_wide`)
// answers them with the one-pass table searched by the Rust executor at
// `onepass::WIDE` slots, the tries and the meta engine. Every call,
// anchored and not, from every start of random and fixed subjects, gives
// the VM's status and ovector; no call reaches the VM, and the searches
// build a wide table and no native code. A synthetic group's pattern
// reports it as group captures + 1, and with 8 explicit groups is wide
// only for it.
#[test]
fn wide_table_search_answers_as_the_vm() {
    use crate::options::{ANCHORED, CG_PCRE2_EXTRA_NO_LINEAR, UNSET};
    // A pattern's first calls run on the VM while its automaton waits
    // (TIER); off on this thread, so every call runs on the linear engine.
    crate::linear::tier_off_for_tests();
    // The searches are to build and run the wide one-pass table, which
    // CAP's group-0 searches skip on patterns whose groups sit a fixed
    // distance from the match's ends.
    crate::linear::cap_off_for_tests();
    let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
    // A deterministic generator (xorshift): a number below `n`.
    let mut next = move |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        usize::try_from(seed % u64::try_from(n).unwrap()).unwrap()
    };
    let (mut calls, mut answered, mut matched, mut tables) = (0usize, 0usize, 0usize, 0usize);
    let mut synthetic_tables = 0usize;
    for (p, o, units, fixed) in wide_patterns() {
        let re = Regex::new_tiered_up(p.as_bytes(), &CompileOptions::with_options(o)).unwrap();
        let vm = Regex::new_tiered_up(
            p.as_bytes(),
            &CompileOptions {
                extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
                ..CompileOptions::with_options(o)
            },
        )
        .unwrap();
        let random: Vec<Vec<u8>> = (0..24)
            .map(|_| {
                let n = next(40);
                (0..n).map(|_| units[next(units.len())]).collect()
            })
            .collect();
        // The fixed subjects before the one-pass entry opens (the tries
        // and the meta engine answer) and after it (the table does).
        for s in fixed
            .iter()
            .cloned()
            .chain(random)
            .chain(fixed.iter().cloned())
        {
            for at in 0..=s.len() {
                for options in [0, ANCHORED] {
                    let mo = MatchOptions {
                        options,
                        ..MatchOptions::default()
                    };
                    let (mut got_ov, mut want_ov) = ([UNSET; 34], [UNSET; 34]);
                    let mut st = MatchState::new();
                    let got = re
                        .match_at(&s, at, &mo, &mut st, &mut got_ov)
                        .map(|m| m.status)
                        .map_err(|e| e.code);
                    let want = vm
                        .match_at(&s, at, &mo, &mut MatchState::new(), &mut want_ov)
                        .map(|m| m.status)
                        .map_err(|e| e.code);
                    assert_eq!(
                        (got, got_ov),
                        (want, want_ov),
                        "{p} ({o:#x}) on {:?} at {at}, options {options:#x}: (status, ovector): linear, VM",
                        String::from_utf8_lossy(&s)
                    );
                    calls += 1;
                    answered += usize::from(!st.scratch.has_vm_state());
                    matched += usize::from(got == Ok(MatchStatus::Matched));
                }
            }
        }
        let lin = re.program().linear().expect("a linear program");
        assert!(lin.wide(), "{p}: wide: got = false, wanted = true");
        let (captures, synthetic) = lin.groups();
        if p.ends_with('$') && o == 0 {
            assert_eq!(
                synthetic,
                Some(captures + 1),
                "{p}: the synthetic group: got = {synthetic:?}, wanted = group {}",
                captures + 1
            );
            synthetic_tables += 1;
            if captures == 8 {
                // Wide only for the synthetic group: without the `$`, 8
                // groups search at 16 slots.
                let bare =
                    Regex::new_tiered_up(&p.as_bytes()[..p.len() - 1], &CompileOptions::default())
                        .unwrap();
                let bare = bare.program().linear().expect("a linear program");
                assert_eq!(
                    (bare.groups(), bare.wide()),
                    ((8, None), false),
                    "{p} without its $: (groups, wide)"
                );
            }
        }
        assert!(
            lin.onepass_built_slots()
                .is_some_and(|n| n > crate::linear::native::SLOTS),
            "{p}: the searches' one-pass table: got = none or narrow, wanted = wide"
        );
        // The table is built from the VM program's read (`vm_nodes::nodes_of`,
        // OP1 item 8), a synthetic group's pattern too, not from the meta
        // engine's NFA (`nfa_of`, S-op1-1).
        assert_eq!(
            lin.table_nfa(),
            Some(crate::linear::TableNfa::Program),
            "{p}: the table's NFA"
        );
        tables += 1;
        assert_eq!(
            crate::linear::native::onepass_native(&re),
            None,
            "{p}: native code: got = made, wanted = none (no JIT)"
        );
    }
    assert!(
        tables == 40
            && synthetic_tables == 8
            && answered == calls
            && matched > 1000
            && calls > 20_000,
        "tables (synthetic), calls answered by the linear engine, calls, matches: {tables} ({synthetic_tables}), {answered}, {calls}, {matched}"
    );
}

// #1775: libpcre2 10.49's attempt holds two frames before the pattern's
// first item, so a depth limit of 0 or 1 trips there and no mark is seen.
// Each frame first checks the match limit, so a match limit at or below
// the depth limit trips first. A call that makes no attempt trips
// nothing. On every route: the VM's (with and without verbs, and under
// ENDANCHORED, which keeps a call there) and the linear engine's. At 2
// the counts differ (ABI-004): cg-pcre2 runs `a` and `(*MARK:mk)a`,
// where libpcre2 runs `a` only.
#[test]
fn depth_limit_zero_trips_before_the_first_item() {
    let mut st = MatchState::new();
    let mut ov = [0usize; 4];
    let depth = Err(codes::ERROR_DEPTHLIMIT);
    let mlimit = Err(codes::ERROR_MATCHLIMIT);
    let matched = Ok(MatchStatus::Matched);
    let nomatch = Ok(MatchStatus::NoMatch);
    let mk = Some(&b"mk"[..]);
    let ea = ENDANCHORED;
    let no = u32::MAX;
    // (pattern, subject, depth limit, match limit, options, result, mark);
    // a limit of `no` is the default.
    type Row<'a> = (
        &'a [u8],
        &'a [u8],
        u32,
        u32,
        u32,
        Result<MatchStatus, i32>,
        Option<&'a [u8]>,
    );
    let rows: [Row; 27] = [
        (b"(*MARK:mk)a", b"a", 0, no, 0, depth, None),
        (b"(*MARK:mk)(a)", b"a", 0, no, 0, depth, None),
        (b"(*MARK:mk)b|a", b"a", 0, no, 0, depth, None),
        (b"(*PRUNE:p)a", b"a", 0, no, 0, depth, None),
        (b"(*LIMIT_DEPTH=0)(*MARK:mk)a", b"a", no, no, 0, depth, None),
        (b"(*LIMIT_DEPTH=1)(*MARK:mk)a", b"a", no, no, 0, depth, None),
        // The linear engine's calls go to the VM.
        (b"a", b"xa", 0, no, 0, depth, None),
        (b"a|b", b"a", 0, no, 0, depth, None),
        (b"(a)+b", b"aab", 0, no, 0, depth, None),
        (b"(*LIMIT_DEPTH=0)a", b"a", no, no, 0, depth, None),
        (b"(*LIMIT_DEPTH=1)a", b"a", no, no, 0, depth, None),
        // The VM.
        (b"a", b"xa", 0, no, ea, depth, None),
        (b"(a)", b"a", 0, no, ea, depth, None),
        (b"a|b", b"a", 1, no, ea, depth, None),
        (b"a", b"a", 1, no, 0, depth, None),
        (b"a", b"a", 1, no, ea, depth, None),
        (b"(*MARK:mk)a", b"a", 1, no, 0, depth, None),
        // The match limit is checked first, at each of the two frames.
        (b"(*MARK:mk)a", b"a", 0, 0, 0, mlimit, None),
        (b"a", b"a", 0, 0, 0, mlimit, None),
        (b"a", b"a", 0, 1, 0, depth, None),
        (b"a", b"a", 1, 1, 0, mlimit, None),
        (b"(*LIMIT_MATCH=1)a", b"a", 1, no, ea, mlimit, None),
        (b"a", b"a", 1, 2, 0, depth, None),
        // No attempt: the start-of-match optimizations rule it out.
        (b"(*MARK:mk)x", b"a", 0, no, 0, nomatch, None),
        (b"(*MARK:mk)a", b"a", 2, no, 0, matched, mk),
        (b"a", b"a", 2, no, 0, matched, None),
        (b"a", b"a", 2, no, ea, matched, None),
    ];
    for (p, s, d, m, o, want, want_mark) in rows {
        let mut mo = MatchOptions::with_options(o);
        if d != no {
            mo.limits.depth_limit = d;
        }
        if m != no {
            mo.limits.match_limit = m;
        }
        for tiered in [false, true] {
            let co = CompileOptions::default();
            let re = if tiered {
                Regex::new_tiered_up(p, &co)
            } else {
                Regex::new(p, &co)
            }
            .unwrap();
            let r = re.match_at(s, 0, &mo, &mut st, &mut ov);
            let what = format!(
                "{} on {s:?}, depth {d}, match {m}, options {o:#x}, tiered {tiered}",
                String::from_utf8_lossy(p)
            );
            assert_eq!(
                r.as_ref().map(|x| x.status).map_err(|e| e.code),
                want,
                "{what}"
            );
            // After an error the matcher's: the call's own mark.
            let mark = match &r {
                Ok(x) => x.mark,
                Err(_) => {
                    assert!(st.error_ran(), "{what}: ran");
                    st.error_mark()
                }
            };
            assert_eq!(mark.and_then(|i| re.mark(i)), want_mark, "{what}: mark");
        }
    }
}
