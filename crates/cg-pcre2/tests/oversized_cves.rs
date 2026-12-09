//! The CVE reproducers too long for a fuzz seed (`fuzz/README.md`, "CVE
//! inputs", #1572): inputs past the targets' 4096-byte `-max_len`, run here
//! instead, each on a small thread stack as `native_stack.rs` runs the
//! stack-exhaustion ones. A stack overflow aborts the whole test binary,
//! so each case finishing is part of the check.
//!
//! - CVE-2005-4872 and CVE-2006-7227: name tables from 36 KB to over 1 MB
//!   (generated patterns of many named groups, the upstream bugs being a
//!   miscounted sizing pass and an overflowing `name_count *
//!   max_name_size`). The table must have every entry, in upstream's
//!   layout, and one name past either limit must be refused with
//!   upstream's error.
//! - CVE-2017-16231: its 23,812-byte subject in full (the seed
//!   `fuzz/seeds/cve-2017-16231-gif-backtrack` cuts it to 4,008 bytes),
//!   through the VM and the DFA.
//!
//! CVE-2026-103111 needs the JIT and a growable JIT stack, so it is a C
//! API test (`crates/cg-pcre2-capi/tests/oversized_cves.rs`).

// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::linear::runs_linear;
use cg_pcre2::options::{CG_PCRE2_EXTRA_NO_LINEAR, NO_START_OPTIMIZE};
use cg_pcre2::{CompileOptions, MatchLimits, MatchOptions, MatchState, MatchStatus, Regex, codes};

/// The thread stack each case runs on, as in `native_stack.rs`.
const STACK: usize = 256 * 1024;

/// Runs `f` on a [`STACK`]-byte thread.
fn on_small_stack(name: &str, f: impl FnOnce() + Send + 'static) {
    let worker = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(f)
        .expect("spawns");
    assert!(worker.join().is_ok(), "{name}: panicked");
}

/// `count` groups `(?<name>a)`, each name `len` units: `n`, the group's
/// index in decimal, then `x` padding.
fn named_groups(count: usize, len: usize) -> Vec<u8> {
    let mut p = Vec::new();
    for i in 0..count {
        let mut name = format!("n{i}").into_bytes();
        assert!(name.len() <= len, "name {i} longer than {len}");
        name.resize(len, b'x');
        p.extend_from_slice(b"(?<");
        p.extend_from_slice(&name);
        p.extend_from_slice(b">a)");
    }
    p
}

/// Compiles `count` named groups of `len`-unit names, checks the name
/// table (upstream's 8-bit layout: the group number in two big-endian
/// bytes, the NUL-padded name, entries sorted by name) and, when
/// `matched`, that a match sets every group.
fn name_table_holds(count: usize, len: usize, matched: bool) {
    let name = format!("{count} names of {len} units");
    on_small_stack(&name.clone(), move || {
        let re = Regex::<u8>::new(&named_groups(count, len), &CompileOptions::default())
            .unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let info = re.info();
        let size = len + 3;
        assert_eq!(info.name_count as usize, count, "{name}");
        assert_eq!(info.name_entry_size as usize, size, "{name}");
        let table = re.name_table();
        assert_eq!(table.len(), count * size, "{name}");
        let mut seen = vec![false; count + 1];
        let mut last: &[u8] = &[];
        for entry in table.chunks_exact(size) {
            let group = usize::from(u16::from_be_bytes([entry[0], entry[1]]));
            let text = &entry[2..2 + len];
            assert_eq!(entry[2 + len], 0, "{name}: entry not NUL-terminated");
            let mut want = format!("n{}", group - 1).into_bytes();
            want.resize(len, b'x');
            assert_eq!(text, &want[..], "{name}: group {group}");
            assert!(last < text, "{name}: table not sorted at group {group}");
            assert!(!seen[group], "{name}: group {group} twice");
            seen[group] = true;
            last = text;
        }
        if !matched {
            return;
        }
        let subject = vec![b'a'; count];
        let mut ov = vec![usize::MAX; 2 * (count + 1)];
        let m = re
            .match_at(
                &subject,
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert!(m.status == MatchStatus::Matched, "{name}: no match");
        assert_eq!(m.captures as usize, count + 1, "{name}");
        assert_eq!((ov[2 * count], ov[2 * count + 1]), (count - 1, count));
    });
}

/// Compiles `pattern` and expects `code`.
fn refused(what: &str, pattern: Vec<u8>, code: i32) {
    let what = what.to_owned();
    on_small_stack(&what.clone(), move || {
        let e = Regex::<u8>::new(&pattern, &CompileOptions::default())
            .err()
            .unwrap_or_else(|| panic!("{what}: compiled"));
        assert_eq!(e.code, code, "{what}");
    });
}

// CVE-2005-4872 and CVE-2006-7227: a 36,000-byte table (1,000 names of
// 33 units), and the largest the name limits allow, 10,000 names of 128
// units (1,310,000 bytes). libpcre2 with Wolfi's LINK_SIZE 2 refuses the
// second pattern with error 120; cg-pcre2 has no link size
// (docs/abi-changes.md), so it compiles.
#[test]
fn large_name_tables_hold_every_name() {
    name_table_holds(1_000, 33, true);
    // 10,000 sequential groups match on the VM (#1785: the linear engine's
    // fallback copied every slot, 4,000 took 48 s there).
    name_table_holds(10_000, 128, true);
}

// One more name than upstream's 10,000, or a name of 129 units: upstream's
// errors 149 and 148.
#[test]
fn name_table_limits_are_upstreams() {
    refused(
        "10,001 names",
        named_groups(10_001, 8),
        codes::ERROR_TOO_MANY_NAMED_SUBPATTERNS,
    );
    refused(
        "a 129-unit name",
        named_groups(1, 129),
        codes::ERROR_SUBPATTERN_NAME_TOO_LONG,
    );
}

// CVE-2017-16231 (oss-security 2017/11/01/3): the pattern and the whole
// 23,812-byte subject, through the VM and the DFA. With the start
// optimizations on, the required-unit scan finds no `%` and neither
// matcher runs, so the pattern is compiled with `PCRE2_NO_START_OPTIMIZE`,
// and with `CG_PCRE2_EXTRA_NO_LINEAR` so that `match_at` runs the VM.
// libpcre2 10.49 under `PCRE2_NO_START_OPTIMIZE` answers (`pcre2_match`,
// then `pcre2_dfa_match` with a 20,000-int workspace): no match (-1) from
// both at match limit 200,000, and the match limit error (-47) from both
// at 10,000, so both matchers walk the subject.
#[test]
fn cve_2017_16231_full_subject_fits_a_small_stack() {
    on_small_stack("CVE-2017-16231", || {
        let co = CompileOptions {
            options: NO_START_OPTIMIZE,
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::default()
        };
        let re = Regex::<u8>::new(b"gif89a(\\s|\\V)*<%@?", &co).unwrap_or_else(|e| panic!("{e:?}"));
        let mut subject = b"gif89a<*".to_vec();
        subject.resize(23_812, b'@');
        for (limit, want) in [
            (200_000, codes::ERROR_NOMATCH),
            (10_000, codes::ERROR_MATCHLIMIT),
        ] {
            let mo = MatchOptions {
                options: 0,
                limits: MatchLimits {
                    match_limit: limit,
                    ..MatchLimits::default()
                },
            };
            assert!(!runs_linear(&re, &mo), "{limit}: not on the VM");
            let mut ov = vec![0usize; 2 * 16];
            let vm = match re.match_at(&subject, 0, &mo, &mut MatchState::new(), &mut ov) {
                Ok(m) if m.status == MatchStatus::NoMatch => codes::ERROR_NOMATCH,
                Ok(_) => panic!("{limit}: VM matched"),
                Err(e) => e.code,
            };
            assert_eq!(vm, want, "{limit}: VM");
            let mut ws = vec![0i32; 20_000];
            let dfa = match cg_pcre2::dfa::dfa_match(&re, &subject, 0, &mo, &mut ws, &mut ov, None)
            {
                Ok(d) if d.status == MatchStatus::NoMatch => codes::ERROR_NOMATCH,
                Ok(_) => panic!("{limit}: DFA matched"),
                Err(e) => e.code,
            };
            assert_eq!(dfa, want, "{limit}: DFA");
        }
    });
}
