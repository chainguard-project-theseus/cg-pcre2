//! A one-step lookbehind in a scanned body under UTF (#2108), at 8, 16
//! and 32 bits, with a multi-unit character before the position: the
//! VM's `step_back` lands on the character's lead unit. No scanned
//! program gets native code in UTF mode, so these rows pin the VM alone.
//! The answers are libpcre2 10.49's (`pcre2test -8/-16/-32`, with and
//! without `-jit`): group 0 and group 1 are both `b`, at the units the
//! width gives.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::options::{UNSET, UTF};
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};

/// The code units of `values` at `U`'s width, each value a character.
fn units<U: CodeUnit>(values: &[u32]) -> Vec<U> {
    let mut out = Vec::new();
    for &v in values {
        let c = char::from_u32(v).unwrap_or_else(|| panic!("{v:#x} is no character"));
        U::encode_utf(c, &mut out);
    }
    out
}

/// The match's group 0 and group 1 as unit offsets, or `None` for no match.
fn run<U: CodeUnit>(pattern: &str, subject: &[u32]) -> Option<Vec<usize>> {
    let p: Vec<u32> = pattern.chars().map(u32::from).collect();
    let re = Regex::new(&units::<U>(&p), &CompileOptions::with_options(UTF))
        .unwrap_or_else(|e| panic!("{pattern:?} at {:?}: {e:?}", U::WIDTH));
    let mut st = MatchState::new();
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    let o = re
        .match_at(
            &units::<U>(subject),
            0,
            &MatchOptions::with_options(0),
            &mut st,
            &mut ov,
        )
        .unwrap_or_else(|e| panic!("{pattern:?} at {:?}: {e:?}", U::WIDTH));
    if o.status == MatchStatus::Matched {
        ov.truncate(2 * o.captures as usize);
        Some(ov)
    } else {
        assert_eq!(o.status, MatchStatus::NoMatch, "{pattern:?}");
        None
    }
}

const B: u32 = 0x62;
const A: u32 = 0x61;
const E_ACUTE: u32 = 0xe9;
const LINEAR_B: u32 = 0x10000;

/// The pattern, the subject, and the start of the `b` both groups match
/// (its units before it at 8, 16 and 32 bits), or `None` for no match.
type Row = (&'static str, &'static [u32], Option<[usize; 3]>);

const ROWS: &[Row] = &[
    (r"(b)(*scs:(1)(?<=\x{e9})b)", &[E_ACUTE, B], Some([2, 1, 1])),
    (r"(b)(*scs:(1)(?<=\x{e9})b)", &[A, B], None),
    (r"(b)(*scs:(1)(?<!\x{e9})b)", &[A, B], Some([1, 1, 1])),
    (r"(b)(*scs:(1)(?<!\x{e9})b)", &[E_ACUTE, B], None),
    (
        r"(b)(*scs:(1)(?<=\x{10000})b)",
        &[LINEAR_B, B],
        Some([4, 2, 1]),
    ),
    (r"(b)(*scs:(1)(?<=\x{10000})b)", &[E_ACUTE, B], None),
];

fn check<U: CodeUnit>(column: usize) {
    for &(pattern, subject, want) in ROWS {
        let want = want.map(|s| {
            let s = s[column];
            vec![s, s + 1, s, s + 1]
        });
        assert_eq!(
            run::<U>(pattern, subject),
            want,
            "{pattern:?} on {subject:x?} at {:?}",
            U::WIDTH
        );
    }
}

#[test]
fn a_lookbehind_in_a_scanned_body_steps_back_one_character() {
    check::<u8>(0);
    check::<u16>(1);
    check::<u32>(2);
}
