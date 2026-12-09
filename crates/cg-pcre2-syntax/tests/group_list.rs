//! Group lists, a scan-substring group's `(*scs:(1,2)...)` and a recursion
//! return list's `(?1(1,2))` (#1397): lowering reads a list's text once to
//! put each bad item's error where upstream does, so a long list costs
//! linear time, and the offsets are upstream's.
//!
//! Every expected result was checked against libpcre2 10.49
//! (`pcre2_compile`, then the error code and offset).
#![allow(clippy::unwrap_used, clippy::panic)]

use std::time::{Duration, Instant};

use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::ir::{LowerOptions, lower};
use cg_pcre2_syntax::parse::{ParseOptions, parse};

/// Compiles `pattern` as far as the IR: `None` if it compiles, else the
/// error code and offset.
fn compile(pattern: &[u8]) -> Option<(i32, usize)> {
    let result = parse(pattern, &ParseOptions::default())
        .and_then(|ast| lower(&ast, &LowerOptions::new(pattern)));
    result.err().map(|e| (e.code, e.offset))
}

/// `(a)(*scs:(1,...,1)a)` (`scan`) or `(a)(?1(1,...,1))` with `n` items,
/// the last one `last`.
fn long_list(scan: bool, n: usize, last: u8) -> Vec<u8> {
    let mut p = if scan {
        b"(a)(*scs:(".to_vec()
    } else {
        b"(a)(?1(".to_vec()
    };
    for i in 0..n {
        if i > 0 {
            p.push(b',');
        }
        p.push(if i + 1 == n { last } else { b'1' });
    }
    p.extend_from_slice(if scan { b")a)" } else { b"))" });
    p
}

/// The bad item's offset, wherever it is in the list, after numbers and
/// names alike.
#[test]
fn bad_item_offsets() {
    let bad = Some((ERROR_BAD_SUBPATTERN_REFERENCE, 0));
    let cases: &[(&[u8], usize)] = &[
        (b"(a)(*scs:(1,2)a)", 12),
        (b"(a)(*scs:(1,1,1,5)a)", 16),
        (b"(?<n>a)(*scs:(<n>,1,'n',7)a)", 24),
        (b"(a)(*scs:(1,-2)a)", 14),
        (b"(a)(*scs:(+1)a)", 10),
        (b"(a)(*scs:(1,0)a)", 13),
        (b"(a)(*scs:(1,1)a)(*scs:(1,4)b)", 25),
        (b"(a)(*scan_substring:(1,3)a)", 23),
        (b"(*scs:(2)a)(?1(1,3))(a)", 7),
        (b"(a)(?1(1,1,9))", 11),
        (b"(?<n>a)(?1(<n>,1,3))", 17),
        (b"(?<n>a)(?1('n',<n>,2))", 19),
        (b"(a)(?1(1,-5))", 11),
        (b"(a)(?1(1,+2))", 9),
        (b"(a)(?1(0))", 8),
    ];
    for &(pattern, offset) in cases {
        assert_eq!(
            compile(pattern),
            bad.map(|(c, _)| (c, offset)),
            "{:?}",
            String::from_utf8_lossy(pattern)
        );
    }
}

/// A list of 64000 items lowers in linear time (it took seconds when each
/// item's offset was found by reading the list from its start), and a bad
/// last item is reported at upstream's offset. The bound is generous, for
/// a debug build on a loaded machine; the quadratic walk took about 2 s for
/// one such list in a release build.
#[test]
fn long_lists_are_linear() {
    let limit = Duration::from_secs(2);
    for (scan, bad_at) in [(true, 128008), (false, 128005)] {
        let good = long_list(scan, 64000, b'1');
        let bad = long_list(scan, 64000, b'2');
        let start = Instant::now();
        assert_eq!(compile(&good), None);
        assert_eq!(
            compile(&bad),
            Some((ERROR_BAD_SUBPATTERN_REFERENCE, bad_at))
        );
        let took = start.elapsed();
        assert!(took < limit, "scan {scan}: {took:?}");
    }
}
