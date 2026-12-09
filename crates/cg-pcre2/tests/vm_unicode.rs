//! VM Unicode instructions (#27): properties, caseless sets, `\X`, `\R`,
//! `\h`, `\v` and UCP `\b`, through hand-built programs, plus invalid UTF
//! input, which must never match and never panic.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::budget::Budget;
use cg_pcre2::vm::{
    self, Bsr, Class, ClassProp, Input, Inst, MatchState, Outcome, Program, PropKind, Property,
    VerifiedProgram,
};
use cg_pcre2_unicode::case;
use cg_pcre2_unicode::props::{
    self as uprops, BidiClass, BoolProp, CategoryGroup, GeneralCategory, GraphemeBreak, Script,
};

use Inst::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    /// Neither UTF nor UCP.
    Bytes,
    /// UCP without UTF: units are Latin-1 code points.
    Ucp,
    /// UTF (and UCP).
    Utf,
}

fn build(insts: Vec<Inst>, mode: Mode) -> Program<u8> {
    let mut p = Program::new(insts, 0);
    p.utf = mode == Mode::Utf;
    p.ucp = mode != Mode::Bytes;
    p
}

fn ok(p: Program<u8>) -> VerifiedProgram<u8> {
    match vm::verify(p) {
        Ok(v) => v,
        Err(e) => panic!("program rejected: {e:?}"),
    }
}

/// One attempt at `at`: the end of the match, or `None`.
fn attempt(p: &VerifiedProgram<u8>, subject: &[u8], at: usize) -> Option<usize> {
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    match vm::exec(p, &Input::new(subject, at), &mut state, &mut budget, None) {
        Outcome::Match { end, .. } => Some(end),
        Outcome::NoMatch => None,
        other => panic!("unexpected outcome {other:?} at {at} in {subject:x?}"),
    }
}

/// The first match, trying every start position (the driver's loop, #19).
fn search(p: &VerifiedProgram<u8>, subject: &[u8]) -> Option<(usize, usize)> {
    (0..=subject.len()).find_map(|at| attempt(p, subject, at).map(|end| (at, end)))
}

/// A program that matches one item.
fn one(inst: Inst, mode: Mode) -> VerifiedProgram<u8> {
    ok(build(vec![inst, Match], mode))
}

fn prop(kind: PropKind, value: u16, negated: bool) -> Inst {
    Prop {
        prop: Property { kind, value },
        negated,
    }
}

/// Checks `\p{..}` and `\P{..}` on one UTF character.
fn check_prop(kind: PropKind, value: u16, c: char, want: bool) {
    let mut buf = [0; 4];
    let s = c.encode_utf8(&mut buf).as_bytes();
    let p = one(prop(kind, value, false), Mode::Utf);
    let n = one(prop(kind, value, true), Mode::Utf);
    let len = Some(s.len());
    assert_eq!(attempt(&p, s, 0) == len, want, "\\p {kind:?}={value} {c:?}");
    assert_eq!(
        attempt(&n, s, 0) == len,
        !want,
        "\\P {kind:?}={value} {c:?}"
    );
    // The same item inside a class: `[\p..]`, `[\P..]` and `[^\p..]`.
    let item = ClassProp {
        prop: Property { kind, value },
        negated: false,
    };
    let mut plain = Class::new();
    plain.props.push(item);
    let mut negated_item = Class::new();
    negated_item.props.push(ClassProp {
        negated: true,
        ..item
    });
    let mut negated_class = plain.clone();
    negated_class.negated = true;
    for (class, hit) in [(plain, want), (negated_item, !want), (negated_class, !want)] {
        let mut p = build(vec![Inst::Class(0), Match], Mode::Utf);
        p.classes.push(class);
        let p = ok(p);
        assert_eq!(attempt(&p, s, 0) == len, hit, "class {:?} {c:?}", p.classes);
    }
}

// ---- properties ----

#[test]
fn prop_any_and_letter_cased() {
    for c in ['a', '\u{0}', '\u{10ffff}', '\u{1f600}'] {
        check_prop(PropKind::Any, 0, c, true);
    }
    for (c, want) in [
        ('A', true),
        ('a', true),
        ('\u{1c5}', true),  // Lt
        ('\u{2b0}', false), // Lm
        ('1', false),
    ] {
        check_prop(PropKind::LetterCased, 0, c, want);
    }
}

#[test]
fn prop_general_category_and_category() {
    let l = CategoryGroup::L as u16;
    let n = CategoryGroup::N as u16;
    check_prop(PropKind::GeneralCategory, l, '\u{5d0}', true);
    check_prop(PropKind::GeneralCategory, l, '1', false);
    check_prop(PropKind::GeneralCategory, n, '\u{663}', true);
    check_prop(PropKind::GeneralCategory, n, '\u{2160}', true);
    let nd = GeneralCategory::Nd as u16;
    check_prop(PropKind::Category, nd, '\u{663}', true);
    check_prop(PropKind::Category, nd, '\u{2160}', false); // Nl
    let cn = GeneralCategory::Cn as u16;
    check_prop(PropKind::Category, cn, '\u{378}', true);
    check_prop(PropKind::Category, cn, 'a', false);
}

#[test]
fn prop_script_and_script_extensions() {
    // U+0342 COMBINING GREEK PERISPOMENI: script Inherited, Script_Extensions
    // Greek. `\p{sc=Greek}` does not match it; `\p{Greek}` does (10.49's
    // PT_SC versus PT_SCX).
    let r = uprops::props(0x342);
    assert_eq!(r.script, Script::Inherited);
    assert!(r.in_script_extensions(Script::Greek));
    let greek = Script::Greek as u16;
    check_prop(PropKind::Script, greek, '\u{3b1}', true);
    check_prop(PropKind::Script, greek, '\u{342}', false);
    check_prop(PropKind::ScriptExtensions, greek, '\u{3b1}', true);
    check_prop(PropKind::ScriptExtensions, greek, '\u{342}', true);
    check_prop(PropKind::ScriptExtensions, greek, 'a', false);
    // U+0951 DEVANAGARI STRESS SIGN UDATTA is in many scripts' extensions.
    let r = uprops::props(0x951);
    assert!(r.in_script_extensions(Script::Bengali));
    check_prop(
        PropKind::ScriptExtensions,
        Script::Bengali as u16,
        '\u{951}',
        true,
    );
    check_prop(PropKind::Script, Script::Bengali as u16, '\u{951}', false);
    // A script that is in no extension list.
    check_prop(PropKind::Script, Script::Ahom as u16, '\u{11700}', true);
    check_prop(PropKind::Script, Script::Unknown as u16, '\u{378}', true);
}

#[test]
fn prop_bidi_and_binary() {
    let r = BidiClass::RightToLeft as u16;
    check_prop(PropKind::BidiClass, r, '\u{5d0}', true);
    check_prop(PropKind::BidiClass, r, 'a', false);
    let alpha = BoolProp::Alphabetic as u16;
    check_prop(PropKind::Binary, alpha, 'a', true);
    check_prop(PropKind::Binary, alpha, '1', false);
    let ep = BoolProp::ExtendedPictographic as u16;
    check_prop(PropKind::Binary, ep, '\u{1f600}', true);
    check_prop(PropKind::Binary, ep, 'a', false);
    let ascii = BoolProp::Ascii as u16;
    check_prop(PropKind::Binary, ascii, '\u{7f}', true);
    check_prop(PropKind::Binary, ascii, '\u{80}', false);
}

#[test]
fn prop_specials() {
    for (c, want) in [('\u{663}', true), ('a', true), ('_', false), (' ', false)] {
        check_prop(PropKind::Xan, 0, c, want);
    }
    for kind in [PropKind::Xps, PropKind::Xsp] {
        for (c, want) in [
            ('\u{b}', true),
            ('\u{85}', true),
            ('\u{180e}', true),
            ('\u{2028}', true),
            ('\u{3000}', true),
            ('a', false),
            ('\u{200b}', false),
        ] {
            check_prop(kind, 0, c, want);
        }
    }
    for (c, want) in [
        ('_', true),
        ('\u{301}', true), // Mn
        ('\u{663}', true),
        ('\u{203f}', true), // Pc
        ('-', false),
        ('\u{903}', false), // Mc
    ] {
        check_prop(PropKind::Xwd, 0, c, want);
    }
    for (c, want) in [
        ('$', true),
        ('@', true),
        ('`', true),
        ('\u{a0}', true),
        ('\u{d7ff}', true),
        ('\u{e000}', true),
        ('\u{10ffff}', true),
        ('A', false),
        ('\u{9f}', false),
    ] {
        check_prop(PropKind::Xuc, 0, c, want);
    }
}

#[test]
fn props_without_utf_use_code_units() {
    // UCP without UTF and plain 8-bit mode: a unit is a Latin-1 code
    // point.
    let l = prop(PropKind::GeneralCategory, CategoryGroup::L as u16, false);
    for mode in [Mode::Ucp, Mode::Bytes] {
        let p = one(l, mode);
        assert_eq!(attempt(&p, b"\xe9", 0), Some(1), "{mode:?}");
        assert_eq!(attempt(&p, b"\xd7", 0), None, "{mode:?}"); // multiplication sign
    }
    // A property item in a class applies below 256 too.
    let mut class = Class::new();
    class.props.push(ClassProp {
        prop: Property {
            kind: PropKind::Category,
            value: GeneralCategory::Ll as u16,
        },
        negated: false,
    });
    let mut p = build(vec![Inst::Class(0), Match], Mode::Ucp);
    p.classes.push(class);
    let p = ok(p);
    assert_eq!(attempt(&p, b"\xe9", 0), Some(1));
    assert_eq!(attempt(&p, b"\xc9", 0), None);
}

#[test]
fn bad_property_value_is_an_internal_error() {
    let p = one(prop(PropKind::Script, 999, false), Mode::Utf);
    let mut state = MatchState::new();
    let mut budget = Budget::default();
    assert_eq!(
        vm::exec(&p, &Input::new(&b"a"[..], 0), &mut state, &mut budget, None),
        Outcome::Error(cg_pcre2::codes::ERROR_INTERNAL)
    );
}

#[test]
fn unicode_enum_values_round_trip() {
    // The VM carries property values as numbers; the tables' enums convert
    // back from exactly their own discriminants.
    fn check<T: Copy>(from: fn(u8) -> Option<T>, to: fn(T) -> u8, count: usize) {
        for v in 0..=u8::MAX {
            match from(v) {
                Some(t) => assert_eq!(to(t), v),
                None => assert!(usize::from(v) >= count, "{v} missing"),
            }
        }
        assert!(from(u8::try_from(count - 1).expect("small")).is_some());
    }
    check(CategoryGroup::from_u8, |t| t as u8, 7);
    check(GeneralCategory::from_u8, |t| t as u8, 30);
    check(BidiClass::from_u8, |t| t as u8, 23);
    check(GraphemeBreak::from_u8, |t| t as u8, 15);
    check(Script::from_u8, |t| t as u8, Script::BeriaErfe as usize + 1);
    check(
        BoolProp::from_u8,
        |t| t as u8,
        BoolProp::XidStart as usize + 1,
    );
}

// ---- caseless sets ----

#[test]
fn caseless_set_sigma() {
    let set = case::caseless_set(0x3c3).expect("sigma has a caseless set");
    assert_eq!(set, [0x3a3, 0x3c2, 0x3c3]);
    let mut p = build(vec![CaselessSet(0), Match], Mode::Utf);
    p.sets.push(set.to_vec());
    let p = ok(p);
    for s in ["\u{3a3}", "\u{3c2}", "\u{3c3}"] {
        assert_eq!(attempt(&p, s.as_bytes(), 0), Some(2), "{s:?}");
    }
    assert_eq!(attempt(&p, "\u{3c4}".as_bytes(), 0), None);
    assert_eq!(attempt(&p, b"s", 0), None);
}

#[test]
fn caseless_set_mixed_lengths() {
    // k, K and the Kelvin sign (3 bytes) in one set.
    let set = case::caseless_set(u32::from(b'k')).expect("k has a caseless set");
    assert_eq!(set, [0x4b, 0x6b, 0x212a]);
    let mut p = build(vec![CaselessSet(0), CaselessSet(0), Match], Mode::Utf);
    p.sets.push(set.to_vec());
    let p = ok(p);
    assert_eq!(attempt(&p, "k\u{212a}".as_bytes(), 0), Some(4));
    assert_eq!(attempt(&p, "\u{212a}K".as_bytes(), 0), Some(4));
    assert_eq!(attempt(&p, b"kx", 0), None);
}

// ---- \X ----

/// The clusters `\X` splits `s` into.
fn clusters(s: &str) -> Vec<&str> {
    let p = one(ExtGrapheme, Mode::Utf);
    let mut out = Vec::new();
    let mut at = 0;
    while at < s.len() {
        let end = attempt(&p, s.as_bytes(), at).expect("\\X matches a valid character");
        assert!(end > at);
        out.push(&s[at..end]);
        at = end;
    }
    assert_eq!(attempt(&p, s.as_bytes(), s.len()), None);
    out
}

#[test]
fn ext_grapheme_emoji_zwj_sequences() {
    let family = "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}";
    assert_eq!(clusters(family), [family]);
    let rainbow = "\u{1f3f3}\u{fe0f}\u{200d}\u{1f308}"; // Extend between EP and ZWJ
    assert_eq!(clusters(rainbow), [rainbow]);
    let thumbs = "\u{1f44d}\u{1f3fd}"; // emoji modifier (Extend)
    assert_eq!(clusters(&format!("{thumbs}x")), [thumbs, "x"]);
    // ZWJ joins an emoji only after another emoji.
    assert_eq!(clusters("a\u{200d}\u{1f600}"), ["a\u{200d}", "\u{1f600}"]);
}

#[test]
fn ext_grapheme_flags() {
    let us = "\u{1f1fa}\u{1f1f8}";
    let fr = "\u{1f1eb}\u{1f1f7}";
    assert_eq!(clusters(&format!("{us}{fr}")), [us, fr]);
    assert_eq!(clusters(&format!("{us}\u{1f1eb}")), [us, "\u{1f1eb}"]);
    // Starting inside a run of regional indicators counts the ones
    // before the start: after one, the next stands alone.
    let p = one(ExtGrapheme, Mode::Utf);
    let s = format!("{us}{fr}");
    assert_eq!(attempt(&p, s.as_bytes(), 4), Some(8));
    assert_eq!(attempt(&p, s.as_bytes(), 8), Some(16));
    assert_eq!(attempt(&p, s.as_bytes(), 12), Some(16));
}

#[test]
fn ext_grapheme_hangul_and_marks() {
    let lvt = "\u{1100}\u{1161}\u{11a8}"; // L V T jamo
    assert_eq!(clusters(lvt), [lvt]);
    let lv_t = "\u{ac00}\u{11a8}"; // precomposed LV + T
    assert_eq!(clusters(lv_t), [lv_t]);
    assert_eq!(clusters("\u{11a8}\u{1100}"), ["\u{11a8}", "\u{1100}"]); // T then L
    assert_eq!(clusters("e\u{301}\u{302}x"), ["e\u{301}\u{302}", "x"]);
    assert_eq!(clusters("\u{915}\u{93f}"), ["\u{915}\u{93f}"]); // SpacingMark
    assert_eq!(clusters("\u{600}1"), ["\u{600}1"]); // Prepend
}

#[test]
fn ext_grapheme_controls() {
    assert_eq!(clusters("\r\n\r\n"), ["\r\n", "\r\n"]);
    assert_eq!(clusters("\n\r"), ["\n", "\r"]);
    assert_eq!(clusters("a\r\u{301}"), ["a", "\r", "\u{301}"]);
}

#[test]
fn ext_grapheme_without_utf() {
    // Units are code points: CR LF joins, 0xe9 stands alone.
    let p = one(ExtGrapheme, Mode::Ucp);
    assert_eq!(attempt(&p, b"\r\nx", 0), Some(2));
    assert_eq!(attempt(&p, b"\xe9\xe9", 0), Some(1));
}

// ---- \R, \h, \v ----

#[test]
fn any_newline_bsr() {
    let unicode = one(AnyNewline, Mode::Utf);
    let mut p = build(vec![AnyNewline, Match], Mode::Utf);
    p.bsr = Bsr::AnyCrLf;
    let anycrlf = ok(p);
    for (s, len) in [("\r\n", 2), ("\r", 1), ("\n", 1), ("\r\r", 1)] {
        assert_eq!(attempt(&unicode, s.as_bytes(), 0), Some(len), "{s:?}");
        assert_eq!(attempt(&anycrlf, s.as_bytes(), 0), Some(len), "{s:?}");
    }
    for s in ["\u{b}", "\u{c}", "\u{85}", "\u{2028}", "\u{2029}"] {
        let len = Some(s.len());
        assert_eq!(attempt(&unicode, s.as_bytes(), 0), len, "{s:?}");
        assert_eq!(attempt(&anycrlf, s.as_bytes(), 0), None, "{s:?}");
    }
    assert_eq!(attempt(&unicode, b"a", 0), None);
    assert_eq!(attempt(&unicode, b"", 0), None);
    // Without UTF, NEL is the single byte 0x85.
    let bytes = one(AnyNewline, Mode::Bytes);
    assert_eq!(attempt(&bytes, b"\x85", 0), Some(1));
}

#[test]
fn any_newline_does_not_backtrack_into_crlf() {
    let p = ok(build(vec![AnyNewline, Char(0x0a), Match], Mode::Utf));
    assert_eq!(attempt(&p, b"\r\n", 0), None);
    assert_eq!(attempt(&p, b"\r\n\n", 0), Some(3));
}

#[test]
fn hspace_and_vspace() {
    let h = one(HSpace { negated: false }, Mode::Utf);
    let nh = one(HSpace { negated: true }, Mode::Utf);
    let v = one(VSpace { negated: false }, Mode::Utf);
    let nv = one(VSpace { negated: true }, Mode::Utf);
    let hs = [
        '\t', ' ', '\u{a0}', '\u{1680}', '\u{180e}', '\u{2000}', '\u{200a}', '\u{202f}',
        '\u{205f}', '\u{3000}',
    ];
    let vs = [
        '\n', '\u{b}', '\u{c}', '\r', '\u{85}', '\u{2028}', '\u{2029}',
    ];
    let neither = ['a', '\u{200b}', '\u{feff}', '\u{1f600}'];
    for c in hs.iter().chain(&vs).chain(&neither) {
        let s = c.to_string();
        let len = Some(s.len());
        let is_h = hs.contains(c);
        let is_v = vs.contains(c);
        assert_eq!(attempt(&h, s.as_bytes(), 0) == len, is_h, "\\h {c:?}");
        assert_eq!(attempt(&nh, s.as_bytes(), 0) == len, !is_h, "\\H {c:?}");
        assert_eq!(attempt(&v, s.as_bytes(), 0) == len, is_v, "\\v {c:?}");
        assert_eq!(attempt(&nv, s.as_bytes(), 0) == len, !is_v, "\\V {c:?}");
    }
    // Without UTF: NBSP and NEL are single bytes.
    let h = one(HSpace { negated: false }, Mode::Bytes);
    let v = one(VSpace { negated: false }, Mode::Bytes);
    assert_eq!(attempt(&h, b"\xa0", 0), Some(1));
    assert_eq!(attempt(&v, b"\x85", 0), Some(1));
}

// ---- UCP \b ----

#[test]
fn ucp_word_boundary() {
    let b = one(UcpWordBoundary { negated: false }, Mode::Utf);
    let nb = one(UcpWordBoundary { negated: true }, Mode::Utf);
    let s = "\u{e9}t\u{e9} \u{3b1}\u{301}_".as_bytes();
    // é t é | space | α  ́ _ : boundaries at 0, 5, 6 and the end, and
    // inside é, α and U+0301, where the unit after (0xa9, 0xb1, 0x81) is
    // no word character (#788; pcre2test's `^\C{i}\b` for each i).
    let at_boundary: Vec<usize> = (0..=s.len())
        .filter(|&i| attempt(&b, s, i).is_some())
        .collect();
    assert_eq!(at_boundary, [0, 1, 4, 5, 6, 7, 9, 11]);
    for i in [2, 3, 8, 10] {
        assert_eq!(attempt(&nb, s, i), Some(i), "\\B at {i}");
    }
    // The tables' \b does not see é as a word character.
    let tables = ok(build(
        vec![WordBoundary { negated: false }, Match],
        Mode::Utf,
    ));
    assert_eq!(attempt(&tables, "\u{e9}".as_bytes(), 0), None);
    assert_eq!(attempt(&b, "\u{e9}".as_bytes(), 0), Some(0));
    // UCP without UTF: 0xe9 is a letter.
    let ucp = one(UcpWordBoundary { negated: false }, Mode::Ucp);
    assert_eq!(attempt(&ucp, b" \xe9", 1), Some(1));
}

// ---- invalid UTF (negative) ----

/// Every Unicode instruction, plus classes with property items, plain and
/// negated: none of them may match an invalid sequence.
fn all_unicode_programs() -> Vec<VerifiedProgram<u8>> {
    let mut insts = vec![
        ExtGrapheme,
        AnyNewline,
        HSpace { negated: false },
        HSpace { negated: true },
        VSpace { negated: false },
        VSpace { negated: true },
        CaselessSet(0),
        Inst::Class(0),
        Inst::Class(1),
        Inst::Class(2),
    ];
    for (kind, value) in [
        (PropKind::Any, 0),
        (PropKind::LetterCased, 0),
        (PropKind::GeneralCategory, CategoryGroup::C as u16),
        (PropKind::Category, GeneralCategory::Cn as u16),
        (PropKind::Script, Script::Unknown as u16),
        (PropKind::ScriptExtensions, Script::Latin as u16),
        (PropKind::BidiClass, BidiClass::LeftToRight as u16),
        (PropKind::Binary, BoolProp::Ascii as u16),
        (PropKind::Xan, 0),
        (PropKind::Xps, 0),
        (PropKind::Xsp, 0),
        (PropKind::Xwd, 0),
        (PropKind::Xuc, 0),
    ] {
        insts.push(prop(kind, value, false));
        insts.push(prop(kind, value, true));
    }
    let any = ClassProp {
        prop: Property {
            kind: PropKind::Any,
            value: 0,
        },
        negated: false,
    };
    let mut with_any = Class::new();
    with_any.props.push(any);
    let mut negated_item = Class::new();
    negated_item.props.push(ClassProp {
        negated: true,
        ..any
    });
    let mut negated_class = Class::new();
    negated_class.add_range(0x61, 0x7a);
    negated_class.negated = true;
    insts
        .into_iter()
        .map(|inst| {
            let mut p = build(vec![inst, Match], Mode::Utf);
            p.sets.push(vec![0x80, 0x110000, u32::MAX]);
            p.classes = vec![
                with_any.clone(),
                negated_item.clone(),
                negated_class.clone(),
            ];
            ok(p)
        })
        .collect()
}

#[test]
fn invalid_utf_never_matches() {
    // A surrogate is not here: with PCRE2_NO_UTF_CHECK it decodes to its
    // code point, as upstream's does (vm/unicode.rs).
    let bad: [&[u8]; 8] = [
        b"\x80",
        b"\xbf\x80",
        b"\xc0\x80",         // overlong NUL
        b"\xe0\x80\x80",     // overlong
        b"\xf4\x90\x80\x80", // U+110000
        b"\xf7\xbf\xbf\xbf", // above U+10FFFF
        b"\xfe\xff",
        b"\xe2\x82", // truncated
    ];
    for p in all_unicode_programs() {
        for s in bad {
            for at in 0..=s.len() {
                assert_eq!(attempt(&p, s, at), None, "{:?} at {at} in {s:x?}", p.insts);
            }
        }
    }
}

#[test]
fn invalid_utf_lone_continuation_bytes_are_skipped() {
    // As with PCRE2_MATCH_INVALID_UTF: the bytes never match, so a search
    // finds the first valid character after them.
    let s = b"\x80\x80\xbf\xce\xb1\x80";
    let greek = one(
        prop(PropKind::ScriptExtensions, Script::Greek as u16, false),
        Mode::Utf,
    );
    assert_eq!(search(&greek, s), Some((3, 5)));
    let not_letter = one(
        prop(PropKind::GeneralCategory, CategoryGroup::L as u16, true),
        Mode::Utf,
    );
    assert_eq!(search(&not_letter, s), None);
    let x = one(ExtGrapheme, Mode::Utf);
    assert_eq!(search(&x, s), Some((3, 5)));
    let not_h = one(HSpace { negated: true }, Mode::Utf);
    assert_eq!(search(&not_h, s), Some((3, 5)));
    // \X stops before an invalid byte, even after a combining base.
    assert_eq!(search(&x, b"e\x80\xcc\x81"), Some((0, 1)));
    // \R does not take a stray continuation byte after CR.
    let r = one(AnyNewline, Mode::Utf);
    assert_eq!(search(&r, b"\x80\r\x80"), Some((1, 2)));
}

#[test]
fn invalid_utf_word_boundaries_and_flags() {
    // An invalid byte is not a word character, on either side.
    let b = one(UcpWordBoundary { negated: false }, Mode::Utf);
    let s = b"\x80a\x80";
    let hits: Vec<usize> = (0..=s.len())
        .filter(|&i| attempt(&b, s, i).is_some())
        .collect();
    assert_eq!(hits, [1, 2]);
    // An invalid byte inside a run of regional indicators ends the run for
    // the backward count.
    let us = "\u{1f1fa}\u{1f1f8}".as_bytes();
    let mut s = vec![0xf0, 0x9f, 0x87, 0xba, 0x80];
    s.extend_from_slice(us);
    let x = one(ExtGrapheme, Mode::Utf);
    assert_eq!(attempt(&x, &s, 5), Some(13));
}
