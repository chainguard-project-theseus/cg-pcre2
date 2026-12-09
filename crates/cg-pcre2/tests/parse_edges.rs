//! Parser edge cases through `Regex`: verb names from invalid UTF-8 under
//! `PCRE2_NO_UTF_CHECK` (issue #138), and names and verb-name white space
//! from the compile context's character tables (issue #117).
//!
//! The tables expectations were checked against PCRE2 10.49's `pcre2test`
//! with a block loaded by `#loadtables` (and `tables=3`).
#![allow(clippy::unwrap_used, clippy::panic)]

use std::sync::Arc;

use cg_pcre2::maketables::{self, CLocale};
use cg_pcre2::options::{ALT_VERBNAMES, EXTENDED, NO_UTF_CHECK, UNSET, UTF};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex, codes};

// Negative: 128 bytes of 0xff are within the limit as written but encode
// as 256 code units. Upstream leaves this undefined; cg-pcre2 gives error 176
// rather than the internal error the mark table would raise.
#[test]
fn invalid_utf8_verb_name_too_long() {
    let co = CompileOptions::with_options(UTF | NO_UTF_CHECK);
    let mut p = b"(*:".to_vec();
    p.extend([0xffu8; 128]);
    p.push(b')');
    let e = Regex::new(&p, &co).unwrap_err();
    assert_eq!(e.code, codes::ERROR_VERB_NAME_TOO_LONG);
    assert_eq!(e.offset, 131);

    // `(*UTF)` in the pattern gives the same.
    let mut q = b"(*UTF)".to_vec();
    q.extend_from_slice(&p);
    let e = Regex::new(&q, &CompileOptions::with_options(NO_UTF_CHECK)).unwrap_err();
    assert_eq!(e.code, codes::ERROR_VERB_NAME_TOO_LONG);

    // 127 of them fit (254 code units) and compile.
    let mut ok = b"(*:".to_vec();
    ok.extend([0xffu8; 127]);
    ok.push(b')');
    assert!(Regex::new(&ok, &co).is_ok());
}

/// The C-locale tables with 0xE9 a lower-case letter and NBSP (0xA0) a
/// space in `ctypes`.
fn options(options: u32) -> CompileOptions {
    const CTYPES: usize = 832;
    let mut t = maketables::build(&CLocale);
    t[CTYPES + 0xe9] = 0x02 | 0x04 | 0x10;
    t[CTYPES + 0xa0] = 0x01;
    let mut o = CompileOptions::with_options(options);
    o.tables = Some(Arc::new(t));
    o
}

/// The match of `pattern` on `subject`, and the mark.
fn search(pattern: &[u8], o: &CompileOptions, subject: &[u8]) -> (Option<usize>, Option<Vec<u8>>) {
    let re = Regex::new(pattern, o)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)));
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    let mut st = MatchState::new();
    let out = re
        .match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov)
        .unwrap();
    let end = (out.status == MatchStatus::Matched).then_some(ov[1]);
    (end, out.mark.and_then(|i| re.mark(i)).map(<[u8]>::to_vec))
}

#[test]
fn names_and_verb_white_space_from_tables() {
    // /(?<caf\xe9>x)\k<caf\xe9>/tables=3 matches "xx"; the default tables
    // give 142 at 6.
    let p = b"(?<caf\xe9>x)\\k<caf\xe9>";
    assert_eq!(search(p, &options(0), b"xx").0, Some(2));
    let e = Regex::new(p, &CompileOptions::default()).unwrap_err();
    assert_eq!(
        (e.code, e.offset),
        (codes::ERROR_MISSING_NAME_TERMINATOR, 6)
    );

    // /(*MARK:a\xa0b)x/x,alt_verbnames,tables=3,mark gives MK: ab; the
    // default tables keep the NBSP.
    let p = b"(*MARK:a\xa0b)x";
    let both = EXTENDED | ALT_VERBNAMES;
    assert_eq!(
        search(p, &options(both), b"x").1.as_deref(),
        Some(&b"ab"[..])
    );
    assert_eq!(
        search(p, &CompileOptions::with_options(both), b"x")
            .1
            .as_deref(),
        Some(&b"a\xa0b"[..])
    );
}
