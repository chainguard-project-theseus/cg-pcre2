//! Case data tests (design 4.6), including a cross-check against upstream
//! PCRE2 10.49's caseless sets.

use cg_pcre2_unicode::case::{
    cased_chars, caseless_set, caseless_sets, is_ascii_restricted_pair, is_turkish_i, other_case,
    substitute_case, to_lower, to_title, to_upper, turkish_other_case,
};

/// `ucd_caseless_sets` from PCRE2 10.49's `src/pcre2_ucd.c` (BSD licence,
/// NOTICE), one set per line, NOTACHAR terminators dropped. The last two
/// are the Turkish sets at `ucd_turkish_dotted_i_caseset`.
const UPSTREAM_CASELESS_SETS: &[&[u32]] = &[
    &[0x0053, 0x0073, 0x017f],
    &[0x01c4, 0x01c5, 0x01c6],
    &[0x01c7, 0x01c8, 0x01c9],
    &[0x01ca, 0x01cb, 0x01cc],
    &[0x01f1, 0x01f2, 0x01f3],
    &[0x0345, 0x0399, 0x03b9, 0x1fbe],
    &[0x00b5, 0x039c, 0x03bc],
    &[0x03a3, 0x03c2, 0x03c3],
    &[0x0392, 0x03b2, 0x03d0],
    &[0x0398, 0x03b8, 0x03d1, 0x03f4],
    &[0x03a6, 0x03c6, 0x03d5],
    &[0x03a0, 0x03c0, 0x03d6],
    &[0x039a, 0x03ba, 0x03f0],
    &[0x03a1, 0x03c1, 0x03f1],
    &[0x0395, 0x03b5, 0x03f5],
    &[0x0412, 0x0432, 0x1c80],
    &[0x0414, 0x0434, 0x1c81],
    &[0x041e, 0x043e, 0x1c82],
    &[0x0421, 0x0441, 0x1c83],
    &[0x0422, 0x0442, 0x1c84, 0x1c85],
    &[0x042a, 0x044a, 0x1c86],
    &[0x0462, 0x0463, 0x1c87],
    &[0x1e60, 0x1e61, 0x1e9b],
    &[0x03a9, 0x03c9, 0x2126],
    &[0x004b, 0x006b, 0x212a],
    &[0x00c5, 0x00e5, 0x212b],
    &[0x1c88, 0xa64a, 0xa64b],
    &[0x0069, 0x0130],
    &[0x0049, 0x0131],
];
const UPSTREAM_TURKISH_SETS: usize = 2;

fn non_turkish_upstream_sets() -> &'static [&'static [u32]] {
    &UPSTREAM_CASELESS_SETS[..UPSTREAM_CASELESS_SETS.len() - UPSTREAM_TURKISH_SETS]
}

/// Code points worth probing beyond Unicode: the first invalid one,
/// surrogates' neighbours in u32 space, and the top of the range.
const OUT_OF_RANGE: &[u32] = &[
    0x11_0000,
    0x11_0001,
    0x11_007f,
    0x11_0080,
    0x1f_ffff,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_fffe,
    u32::MAX,
];

#[test]
fn other_case_basics() {
    assert_eq!(other_case('A' as u32), Some('a' as u32));
    assert_eq!(other_case('a' as u32), Some('A' as u32));
    assert_eq!(other_case('K' as u32), Some('k' as u32));
    assert_eq!(other_case('1' as u32), None);
    assert_eq!(other_case(0x00c0), Some(0x00e0));
    // ß has no simple fold of its own; U+1E9E folds to it, so they pair.
    assert_eq!(other_case(0x00df), Some(0x1e9e));
    assert_eq!(other_case(0x1e9e), Some(0x00df));
}

#[test]
fn non_ascii_members_of_ascii_sets_have_no_other_case() {
    // Upstream drops the ASCII other case of U+017F and U+212A.
    assert_eq!(other_case(0x017f), None);
    assert_eq!(other_case(0x212a), None);
    // A non-ASCII set keeps its other cases.
    assert_eq!(other_case(0x03c2), Some(0x03c3));
}

#[test]
fn caseless_sets_from_the_issue() {
    let k: &[u32] = &['K' as u32, 'k' as u32, 0x212a];
    let s: &[u32] = &['S' as u32, 's' as u32, 0x017f];
    let sigma: &[u32] = &[0x03a3, 0x03c2, 0x03c3];
    for &c in k {
        assert_eq!(caseless_set(c), Some(k), "{c:#x}");
    }
    for &c in s {
        assert_eq!(caseless_set(c), Some(s), "{c:#x}");
    }
    for &c in sigma {
        assert_eq!(caseless_set(c), Some(sigma), "{c:#x}");
    }
    assert_eq!(caseless_set('A' as u32), None);
    assert_eq!(caseless_set('i' as u32), None);
}

#[test]
fn caseless_sets_match_upstream_10_49() {
    assert_eq!(caseless_sets(), non_turkish_upstream_sets());
    for &set in non_turkish_upstream_sets() {
        for &c in set {
            assert_eq!(caseless_set(c), Some(set), "{c:#x}");
        }
    }
    // Nothing outside upstream's sets has one.
    for c in 0..=0x10_ffff {
        if let Some(set) = caseless_set(c) {
            assert!(set.contains(&c), "{c:#x} not in its own set");
            assert!(
                non_turkish_upstream_sets().contains(&set),
                "{c:#x} has a set upstream lacks"
            );
        }
    }
}

#[test]
fn turkish_casing() {
    let turkish = &UPSTREAM_CASELESS_SETS[UPSTREAM_CASELESS_SETS.len() - UPSTREAM_TURKISH_SETS..];
    for &set in turkish {
        assert_eq!(turkish_other_case(set[0]), Some(set[1]));
        assert_eq!(turkish_other_case(set[1]), Some(set[0]));
    }
    assert_eq!(turkish_other_case('I' as u32), Some(0x0131));
    assert_eq!(turkish_other_case(0x0131), Some('I' as u32));
    assert_eq!(turkish_other_case(0x0130), Some('i' as u32));
    assert_eq!(turkish_other_case('i' as u32), Some(0x0130));
    assert_eq!(turkish_other_case('A' as u32), Some('a' as u32));
    assert_eq!(turkish_other_case('1' as u32), None);
    // Without Turkish casing the dotted and dotless I have no other case.
    assert_eq!(other_case(0x0130), None);
    assert_eq!(other_case(0x0131), None);

    for c in 0..=0x10_ffff {
        assert_eq!(
            is_turkish_i(c),
            [0x49, 0x69, 0x0130, 0x0131].contains(&c),
            "{c:#x}"
        );
    }
}

#[test]
fn caseless_restrict() {
    assert!(is_ascii_restricted_pair('k' as u32, 0x212a));
    assert!(is_ascii_restricted_pair(0x212a, 'K' as u32));
    assert!(is_ascii_restricted_pair('s' as u32, 0x017f));
    assert!(is_ascii_restricted_pair(0x017f, 'S' as u32));
    // Allowed: both ASCII, both non-ASCII, or not partners at all.
    assert!(!is_ascii_restricted_pair('k' as u32, 'K' as u32));
    assert!(!is_ascii_restricted_pair(0x0345, 0x1fbe));
    assert!(!is_ascii_restricted_pair(0x03a3, 0x03c2));
    assert!(!is_ascii_restricted_pair('a' as u32, 0x00e0));
    assert!(!is_ascii_restricted_pair('i' as u32, 0x0130));
    assert!(!is_ascii_restricted_pair('k' as u32, u32::MAX));
}

#[test]
fn restricted_pairs_are_exactly_the_ascii_sets() {
    // Every ASCII/non-ASCII caseless pairing is inside a set that starts
    // with an ASCII character, which is what upstream's restriction checks.
    for c in 0x80..=0x10_ffff {
        for a in 0..0x80 {
            let restricted = is_ascii_restricted_pair(a, c);
            let in_ascii_set = caseless_set(c).is_some_and(|s| s[0] < 128 && s.contains(&a));
            assert_eq!(restricted, in_ascii_set, "{a:#x} {c:#x}");
            if !in_ascii_set {
                break;
            }
        }
    }
}

#[test]
fn simple_mappings() {
    assert_eq!(to_upper(0x00df), 0x00df);
    assert_eq!(to_upper('a' as u32), 'A' as u32);
    assert_eq!(to_lower('A' as u32), 'a' as u32);
    assert_eq!(to_upper('1' as u32), '1' as u32);
    assert_eq!(to_lower(0x0130), 'i' as u32);
    assert_eq!(to_upper(0x0131), 'I' as u32);
    assert_eq!(to_lower(0x1e9e), 0x00df);
    assert_eq!(to_upper(0x017f), 'S' as u32);
    assert_eq!(to_lower(0x212a), 'k' as u32);
    // Dz digraphs: upper, title and lower are three different characters.
    assert_eq!(to_upper(0x01c5), 0x01c4);
    assert_eq!(to_lower(0x01c5), 0x01c6);
    assert_eq!(to_title(0x01c6), 0x01c5);
    assert_eq!(to_title(0x01c4), 0x01c5);
    // No title field: the title mapping is the upper mapping.
    assert_eq!(to_title('a' as u32), 'A' as u32);
    assert_eq!(to_title(0x00df), 0x00df);
    assert_eq!(to_upper(0x10428), 0x10400);
}

#[test]
fn substitute_case_matches_upstream() {
    // Results checked against pcre2test 10.49 (`replace=\U$1` and
    // `replace=\u$1` with `utf,substitute_extended`).
    assert_eq!(substitute_case(0x00df, true), 0x1e9e);
    assert_eq!(substitute_case(0x01c5, true), 0x01c6);
    assert_eq!(substitute_case(0x01c6, true), 0x01c4);
    assert_eq!(substitute_case(0x01c5, false), 0x01c6);
    assert_eq!(substitute_case('a' as u32, true), 'A' as u32);
    assert_eq!(substitute_case('A' as u32, false), 'a' as u32);
    assert_eq!(substitute_case('A' as u32, true), 'A' as u32);
    assert_eq!(substitute_case('1' as u32, true), '1' as u32);
    assert_eq!(substitute_case(0x03c3, true), 0x03a3);
    assert_eq!(substitute_case(0x03a3, false), 0x03c3);
    // U+212A has no other case upstream, so it stays.
    assert_eq!(substitute_case(0x212a, false), 0x212a);
    // U+0345 is Mn, not a letter: unchanged.
    assert_eq!(substitute_case(0x0345, true), 0x0345);
}

#[test]
fn every_code_point_is_total_and_in_range() {
    for c in 0..=0x10_ffff {
        for m in [
            other_case(c),
            turkish_other_case(c),
            Some(to_upper(c)),
            Some(to_lower(c)),
            Some(to_title(c)),
            Some(substitute_case(c, true)),
            Some(substitute_case(c, false)),
        ]
        .into_iter()
        .flatten()
        {
            assert!(m <= 0x10_ffff, "{c:#x} maps to {m:#x}");
        }
        if let Some(o) = other_case(c) {
            assert_ne!(o, c);
        }
    }
}

#[test]
fn out_of_range_values_have_no_case() {
    for &c in OUT_OF_RANGE {
        assert_eq!(other_case(c), None, "{c:#x}");
        assert_eq!(caseless_set(c), None, "{c:#x}");
        assert_eq!(turkish_other_case(c), None, "{c:#x}");
        assert!(!is_turkish_i(c), "{c:#x}");
        assert!(!is_ascii_restricted_pair(c, 'k' as u32), "{c:#x}");
        assert!(!is_ascii_restricted_pair('k' as u32, c), "{c:#x}");
        assert_eq!(to_upper(c), c, "{c:#x}");
        assert_eq!(to_lower(c), c, "{c:#x}");
        assert_eq!(to_title(c), c, "{c:#x}");
        assert_eq!(substitute_case(c, true), c, "{c:#x}");
        assert_eq!(substitute_case(c, false), c, "{c:#x}");
    }
    // Surrogates are code points with no case.
    for c in 0xd800..=0xdfff {
        assert_eq!(other_case(c), None);
        assert_eq!(to_upper(c), c);
    }
}

/// The block walk lists exactly the characters a test of every code point
/// (and of a few above Unicode) finds, in order (issue #253).
#[test]
fn cased_chars_match_a_full_scan() {
    let got: Vec<u32> = cased_chars().collect();
    let want: Vec<u32> = (0..=0x11_0100)
        .filter(|&c| other_case(c).is_some() || caseless_set(c).is_some() || is_turkish_i(c))
        .collect();
    assert_eq!(got, want);
    for c in [0x49, 0x69, 0x130, 0x131, 0x212a, 0x1e943] {
        assert!(got.binary_search(&c).is_ok(), "{c:#x}");
    }
}
