//! Spot tests for the Unicode property tables and the `\p{...}` name table
//! (issue #6). scripts/ucdgen --check-upstream compares every code
//! point and every name with PCRE2 10.49's own tables; these tests pin the
//! lookup API and a sample of the data.

use cg_pcre2_unicode::props::{
    BidiClass, BoolProp, CategoryGroup, DEFAULT_RECORD, GeneralCategory, GraphemeBreak, Script,
    record_runs,
};
use cg_pcre2_unicode::{Property, has_property, lookup_property, props};

/// Every name in PCRE2 10.49's `utt_names` (src/pcre2_ucptables_inc.h), in
/// its order.
const UPSTREAM_NAMES: &str = "
    adlam adlm aghb ahex ahom alpha alphabetic anatolianhieroglyphs any arab arabic armenian
    armi armn ascii asciihexdigit avestan avst bali balinese bamu bamum bass bassavah batak
    batk beng bengali berf beriaerfe bhaiksuki bhks bidial bidian bidib bidibn bidic
    bidicontrol bidics bidien bidies bidiet bidifsi bidil bidilre bidilri bidilro bidim
    bidimirrored bidinsm bidion bidipdf bidipdi bidir bidirle bidirli bidirlo bidis bidiws
    bopo bopomofo brah brahmi brai braille bugi buginese buhd buhid c cakm
    canadianaboriginal cans cari carian cased caseignorable caucasianalbanian cc cf chakma
    cham changeswhencasefolded changeswhencasemapped changeswhenlowercased
    changeswhentitlecased changeswhenuppercased cher cherokee chorasmian chrs ci cn co
    common copt coptic cpmn cprt cs cuneiform cwcf cwcm cwl cwt cwu cypriot cyprominoan
    cyrillic cyrl dash defaultignorablecodepoint dep deprecated deseret deva devanagari di
    dia diacritic diak divesakuru dogr dogra dsrt dupl duployan ebase ecomp egyp
    egyptianhieroglyphs elba elbasan elym elymaic emod emoji emojicomponent emojimodifier
    emojimodifierbase emojipresentation epres ethi ethiopic ext extendedpictographic
    extender extpict gara garay geor georgian glag glagolitic gong gonm goth gothic gran
    grantha graphemebase graphemeextend graphemelink grbase greek grek grext grlink gujarati
    gujr gukh gunjalagondi gurmukhi guru gurungkhema han hang hangul hani hanifirohingya
    hano hanunoo hatr hatran hebr hebrew hex hexdigit hira hiragana hluw hmng hmnp hung idc
    idcompatmathcontinue idcompatmathstart idcontinue ideo ideographic ids idsb
    idsbinaryoperator idst idstart idstrinaryoperator idsu idsunaryoperator imperialaramaic
    incb inherited inscriptionalpahlavi inscriptionalparthian ital java javanese joinc
    joincontrol kaithi kali kana kannada katakana kawi kayahli khar kharoshthi
    khitansmallscript khmer khmr khoj khojki khudawadi kiratrai kits knda krai kthi l l&
    lana lao laoo latin latn lc lepc lepcha limb limbu lina linb lineara linearb lisu ll lm
    lo loe logicalorderexception lower lowercase lt lu lyci lycian lydi lydian m mahajani
    mahj maka makasar malayalam mand mandaic mani manichaean marc marchen masaramgondi math
    mc mcm me medefaidrin medf meeteimayek mend mendekikakui merc mero meroiticcursive
    meroitichieroglyphs miao mlym mn modi modifiercombiningmark mong mongolian mro mroo mtei
    mult multani myanmar mymr n nabataean nagm nagmundari nand nandinagari narb nbat nchar
    nd newa newtailue nko nkoo nl no noncharactercodepoint nshu nushu nyiakengpuachuehmong
    ogam ogham olchiki olck oldhungarian olditalic oldnortharabian oldpermic oldpersian
    oldsogdian oldsoutharabian oldturkic olduyghur olonal onao oriya orkh orya osage osge
    osma osmanya ougr p pahawhhmong palm palmyrene patsyn patternsyntax patternwhitespace
    patws pauc paucinhau pc pcm pd pe perm pf phag phagspa phli phlp phnx phoenician pi plrd
    po prependedconcatenationmark prti ps psalterpahlavi qaac qaai qmark quotationmark
    radical regionalindicator rejang ri rjng rohg runic runr s samaritan samr sarb saur
    saurashtra sc sd sentenceterminal sgnw sharada shavian shaw shrd sidd siddham sidetic
    sidt signwriting sind sinh sinhala sk sm so softdotted sogd sogdian sogo sora
    sorasompeng soyo soyombo space sterm sund sundanese sunu sunuwar sylo sylotinagri syrc
    syriac tagalog tagb tagbanwa taile taitham taiviet taiyo takr takri tale talu tamil taml
    tang tangsa tangut tavt tayo telu telugu term terminalpunctuation tfng tglg thaa thaana
    thai tibetan tibt tifinagh tirh tirhuta tnsa todhri todr tolongsiki tols toto
    tulutigalari tutg ugar ugaritic uideo unifiedideograph unknown upper uppercase vai vaii
    variationselector vith vithkuqi vs wancho wara warangciti wcho whitespace wspace xan
    xidc xidcontinue xids xidstart xpeo xps xsp xsux xuc xwd yezi yezidi yi yiii z
    zanabazarsquare zanb zinh zl zp zs zyyy zzzz
";

#[test]
fn every_upstream_name_resolves() {
    let names: Vec<&str> = UPSTREAM_NAMES.split_whitespace().collect();
    assert_eq!(names.len(), 518);
    for n in &names {
        assert!(lookup_property(n.as_bytes()).is_some(), "{n}");
        // The upper-case spelling resolves too.
        let upper = n.to_ascii_uppercase();
        assert!(lookup_property(upper.as_bytes()).is_some(), "{upper}");
    }
}

#[test]
fn latin_capital_a() {
    let r = props(0x41);
    assert_eq!(r.category, GeneralCategory::Lu);
    assert_eq!(r.category.group(), CategoryGroup::L);
    assert_eq!(r.script, Script::Latin);
    assert_eq!(r.bidi, BidiClass::LeftToRight);
    assert_eq!(r.grapheme_break, GraphemeBreak::Other);
    assert!(r.has(BoolProp::Ascii));
    assert!(r.has(BoolProp::AsciiHexDigit));
    assert!(r.has(BoolProp::Uppercase));
    assert!(!r.has(BoolProp::Lowercase));
    assert!(has_property(0x41, Property::LAmp));
    assert!(has_property(0x41, Property::Script(Script::Latin)));
    assert!(!has_property(0x41, Property::Script(Script::Greek)));
}

#[test]
fn script_extensions_set() {
    // U+0951 DEVANAGARI STRESS SIGN UDATTA: Inherited, with a long
    // Script_Extensions list.
    let r = props(0x951);
    assert_eq!(r.script, Script::Inherited);
    assert_ne!(r.scx, 0);
    for s in [
        Script::Bengali,
        Script::Devanagari,
        Script::Grantha,
        Script::Gujarati,
        Script::Gurmukhi,
        Script::Kannada,
        Script::Latin,
        Script::Malayalam,
        Script::Nandinagari,
        Script::Newa,
        Script::Oriya,
        Script::Sharada,
        Script::Tamil,
        Script::Telugu,
        Script::Tirhuta,
    ] {
        assert!(r.in_script_extensions(s), "{s:?}");
        assert!(has_property(0x951, Property::ScriptExtensions(s)), "{s:?}");
        assert!(!has_property(0x951, Property::Script(s)), "{s:?}");
    }
    assert!(!r.in_script_extensions(Script::Greek));
    // U+0952 has the same list minus Nandinagari and Sharada.
    assert_ne!(props(0x952).scx, r.scx);
    assert!(!props(0x952).in_script_extensions(Script::Sharada));
    // No extensions: the set is empty, and scx= still matches the script.
    assert_eq!(props(0x41).scx, 0);
    assert!(has_property(
        0x41,
        Property::ScriptExtensions(Script::Latin)
    ));
    // A script that is in no extension list can never be in a set.
    assert!(!props(0x951).in_script_extensions(Script::Lao));
}

#[test]
fn extended_pictographic() {
    let r = props(0x1F600);
    assert!(r.has(BoolProp::ExtendedPictographic));
    assert!(r.has(BoolProp::Emoji));
    assert!(r.has(BoolProp::EmojiPresentation));
    assert_eq!(r.grapheme_break, GraphemeBreak::ExtendedPictographic);
    assert_eq!(r.category, GeneralCategory::So);
    assert_eq!(r.script, Script::Common);
    assert!(!props(0x41).has(BoolProp::ExtendedPictographic));
}

#[test]
fn grapheme_break_values() {
    assert_eq!(props(0x300).grapheme_break, GraphemeBreak::Extend);
    assert_eq!(props(0x300).bidi, BidiClass::NonspacingMark);
    assert_eq!(props(0x1100).grapheme_break, GraphemeBreak::L);
    assert_eq!(props(0x1160).grapheme_break, GraphemeBreak::V);
    assert_eq!(props(0x11A8).grapheme_break, GraphemeBreak::T);
    assert_eq!(props(0xAC00).grapheme_break, GraphemeBreak::Lv);
    assert_eq!(props(0xAC01).grapheme_break, GraphemeBreak::Lvt);
    assert_eq!(props(0x0D).grapheme_break, GraphemeBreak::Cr);
    assert_eq!(props(0x0A).grapheme_break, GraphemeBreak::Lf);
    assert_eq!(props(0x200D).grapheme_break, GraphemeBreak::Zwj);
    assert_eq!(
        props(0x1F1E6).grapheme_break,
        GraphemeBreak::RegionalIndicator
    );
}

#[test]
fn bidi_classes() {
    assert_eq!(props(0x5D0).bidi, BidiClass::RightToLeft);
    assert_eq!(props(0x5D0).script, Script::Hebrew);
    assert_eq!(props(0x627).bidi, BidiClass::ArabicLetter);
    assert_eq!(props(0x660).bidi, BidiClass::ArabicNumber);
    assert_eq!(props(0x20).bidi, BidiClass::WhiteSpace);
    assert!(has_property(0x5D0, Property::Bidi(BidiClass::RightToLeft)));
    // Bidi_Mirrored comes from BidiMirroring.txt.
    assert!(props(u32::from('(')).has(BoolProp::BidiMirrored));
    assert!(!props(u32::from('a')).has(BoolProp::BidiMirrored));
}

#[test]
fn out_of_range_and_last_code_point() {
    // U+10FFFF is a noncharacter: Cn and Unknown like the default record,
    // but Bidi_Class BN and Noncharacter_Code_Point, as in PCRE2.
    let r = props(0x10FFFF);
    assert_eq!(r.category, GeneralCategory::Cn);
    assert_eq!(r.script, Script::Unknown);
    assert_eq!(r.grapheme_break, GraphemeBreak::Other);
    assert_eq!(r.bidi, BidiClass::BoundaryNeutral);
    assert!(r.has(BoolProp::NoncharacterCodePoint));
    for cp in [0x110000, 0x110001, 0xD800_0000, u32::MAX] {
        assert_eq!(props(cp), &DEFAULT_RECORD, "{cp:#x}");
        assert!(has_property(cp, Property::Any));
        assert!(has_property(cp, Property::Category(GeneralCategory::Cn)));
        assert!(!has_property(cp, Property::Bool(BoolProp::Ascii)));
        assert!(!has_property(cp, Property::ScriptExtensions(Script::Latin)));
        // PCRE2's PT_UCNC test is a plain range check.
        assert!(has_property(cp, Property::Xuc));
    }
    assert_eq!(DEFAULT_RECORD.scx, 0);
    assert_eq!(DEFAULT_RECORD.bprops, 0);
}

#[test]
fn every_code_point_resolves() {
    // Exercise the whole two-stage table: no panics, and only the
    // out-of-range path gives the default record's address.
    let mut unknown = 0u32;
    for cp in 0..=0x10FFFF {
        let r = props(cp);
        assert!(!core::ptr::eq(r, &DEFAULT_RECORD), "{cp:#x}");
        if r.script == Script::Unknown {
            unknown += 1;
        }
    }
    assert!(unknown > 0);
}

#[test]
fn loose_matching() {
    let greek_scx = Some(Property::ScriptExtensions(Script::Greek));
    assert_eq!(lookup_property(b"Greek"), greek_scx);
    assert_eq!(lookup_property(b"greek"), greek_scx);
    assert_eq!(lookup_property(b"Grek"), greek_scx);
    assert_eq!(lookup_property(b" G-r_e e\tk "), greek_scx);
    assert_eq!(lookup_property(b"scx=Greek"), greek_scx);
    assert_eq!(lookup_property(b"Script_Extensions:greek"), greek_scx);
    let greek_sc = Some(Property::Script(Script::Greek));
    assert_eq!(lookup_property(b"sc=greek"), greek_sc);
    assert_eq!(lookup_property(b"Script = Greek"), greek_sc);
    assert_eq!(lookup_property(b"SC:Grek"), greek_sc);
    // A script in no Script_Extensions list is PT_SC however it is named.
    let lao = Some(Property::Script(Script::Lao));
    assert_eq!(lookup_property(b"Lao"), lao);
    assert_eq!(lookup_property(b"scx=Laoo"), lao);

    let lu = Some(Property::Category(GeneralCategory::Lu));
    assert_eq!(lookup_property(b"Lu"), lu);
    assert_eq!(lookup_property(b" L u "), lu);
    assert_eq!(lookup_property(b"lu"), lu);
    assert_eq!(
        lookup_property(b"L"),
        Some(Property::Group(CategoryGroup::L))
    );
    assert_eq!(
        lookup_property(b"l"),
        Some(Property::Group(CategoryGroup::L))
    );
    assert_eq!(lookup_property(b"L&"), Some(Property::LAmp));
    assert_eq!(lookup_property(b"LC"), Some(Property::LAmp));
    assert_eq!(lookup_property(b"Any"), Some(Property::Any));
    assert_eq!(lookup_property(b"Xan"), Some(Property::Xan));
    assert_eq!(lookup_property(b"Xps"), Some(Property::Xps));
    assert_eq!(lookup_property(b"Xsp"), Some(Property::Xsp));
    assert_eq!(lookup_property(b"Xuc"), Some(Property::Xuc));
    assert_eq!(lookup_property(b"XWD"), Some(Property::Xwd));

    let al = Some(Property::Bidi(BidiClass::ArabicLetter));
    assert_eq!(lookup_property(b"bc=AL"), al);
    assert_eq!(lookup_property(b"Bidi_Class:al"), al);
    assert_eq!(lookup_property(b"bidiAL"), al);
    // As in PCRE2, bc= just prefixes "bidi": bc=Control is Bidi_Control.
    assert_eq!(
        lookup_property(b"bc=control"),
        Some(Property::Bool(BoolProp::BidiControl))
    );

    let ws = Some(Property::Bool(BoolProp::WhiteSpace));
    assert_eq!(lookup_property(b"White_Space"), ws);
    assert_eq!(lookup_property(b"WSpace"), ws);
    assert_eq!(lookup_property(b"space"), ws);
    assert_eq!(
        lookup_property(b"Extended-Pictographic"),
        Some(Property::Bool(BoolProp::ExtendedPictographic))
    );
}

#[test]
fn unknown_and_rejected_names() {
    for n in [
        &b""[..],
        b"   ",
        b"Gree",
        b"Greekx",
        b"NotAProperty",
        // PCRE2 accepts only sc/scx/bc (and long forms) before a separator.
        b"gc=L",
        b"General_Category=Lu",
        b"=Lu",
        b"Lu=",
        // Script prefixes require a script value.
        b"sc=Lu",
        b"scx=L&",
        b"sc=bidial",
        // Only the first separator splits; another one stays in the name.
        b"sc=gr=eek",
        // The caller splits off negation first; it is never part of a name.
        b"^Lu",
        // Outside '&'..='z' (after ignorables): rejected, as in PCRE2.
        b"L\xc3\xa9",
        b"Lu}",
        b"L{u",
        b"Lu\0",
        b"Lu!",
    ] {
        assert_eq!(lookup_property(n), None, "{:?}", String::from_utf8_lossy(n));
    }
    // PCRE2 reads at most 48 significant characters; ignorables do not count.
    let long = [b'a'; 49];
    assert_eq!(lookup_property(&long), None);
    let mut padded = Vec::from(&b"Greek"[..]);
    padded.extend_from_slice(&[b'_'; 100]);
    assert!(lookup_property(&padded).is_some());
}

#[test]
fn special_properties() {
    // Xsp/Xps: Z plus the PCRE2 space list.
    for cp in [
        0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x20, 0x85, 0xA0, 0x180E, 0x2028, 0x3000,
    ] {
        assert!(has_property(cp, Property::Xsp), "{cp:#x}");
        assert!(has_property(cp, Property::Xps), "{cp:#x}");
    }
    assert!(!has_property(u32::from('a'), Property::Xsp));
    assert!(!has_property(0x200B, Property::Xsp));
    // Xwd: L, N, Mn, Pc.
    for cp in [
        u32::from('a'),
        u32::from('7'),
        0x300,
        u32::from('_'),
        0x2040,
    ] {
        assert!(has_property(cp, Property::Xwd), "{cp:#x}");
    }
    assert!(!has_property(u32::from('-'), Property::Xwd));
    assert!(has_property(u32::from('9'), Property::Xan));
    assert!(!has_property(0x300, Property::Xan));
    // Xuc: $, @, `, and U+00A0 up except surrogates.
    for cp in [0x24, 0x40, 0x60, 0xA0, 0xD7FF, 0xE000, 0x10FFFF] {
        assert!(has_property(cp, Property::Xuc), "{cp:#x}");
    }
    for cp in [0x41, 0x9F, 0xD800, 0xDFFF] {
        assert!(!has_property(cp, Property::Xuc), "{cp:#x}");
    }
    assert!(has_property(
        u32::from('a'),
        Property::Group(CategoryGroup::L)
    ));
    assert!(has_property(u32::from('a'), Property::LAmp));
    assert!(!has_property(0x2C6, Property::LAmp)); // Lm
}

/// The block walk gives the runs a test of every code point gives: each
/// run's first code point and record, by identity (issue #253).
#[test]
fn record_runs_match_a_full_scan() {
    let mut want: Vec<(u32, &'static cg_pcre2_unicode::Record)> = Vec::new();
    for cp in 0..=0x10_FFFF {
        let r = props(cp);
        if !want.last().is_some_and(|&(_, last)| std::ptr::eq(last, r)) {
            want.push((cp, r));
        }
    }
    let got: Vec<_> = record_runs().collect();
    assert_eq!(got.len(), want.len());
    for (g, w) in got.iter().zip(&want) {
        assert!(
            g.0 == w.0 && std::ptr::eq(g.1, w.1),
            "{:#x} vs {:#x}",
            g.0,
            w.0
        );
    }
    assert!(got.windows(2).all(|w| w[0].0 < w[1].0));
}
