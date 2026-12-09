//! Auto-possessification (#30, `analysis/possess.rs`): which repeats the
//! pass makes possessive, checked against upstream's choices; the switches
//! that turn it off; callouts between items; the call limit and the
//! bounds on large patterns; and a differential test showing that match
//! results on the testinput1 corpus are the same with and without it.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use std::sync::Arc;

use cg_pcre2::analysis::possess;
use cg_pcre2::maketables::{self, CLocale, Ctype};
use cg_pcre2::options::{
    ALLOW_EMPTY_CLASS, AUTO_CALLOUT, CASELESS, DOLLAR_ENDONLY, DOTALL, DUPNAMES, EXTENDED,
    EXTENDED_MORE, MULTILINE, NO_AUTO_CAPTURE, NO_AUTO_POSSESS, NO_START_OPTIMIZE,
    OPTIM_AUTO_POSSESS, OPTIMIZATION_ALL, UCP, UNGREEDY, UNSET, UTF,
};
use cg_pcre2::vm::{CalloutBlock, CalloutHandler};
use cg_pcre2::{CompileOptions, MatchLimits, MatchOptions, MatchState, MatchStatus, Regex, codes};
use cg_pcre2_syntax::ir::{self, Greed, Ir, LowerOptions, NodeId, NodeKind};
use cg_pcre2_syntax::parse::{self, ParseOptions};

/// Parses and lowers `pattern` as the compile pipeline does.
fn lower(pattern: &str, options: &CompileOptions) -> Ir {
    let po = ParseOptions {
        options: options.options,
        extra_options: options.extra_options,
        parens_nest_limit: options.parens_nest_limit,
        max_pattern_length: options.max_pattern_length,
        newline: options.newline,
        bsr: options.bsr,
    };
    let tables = options.tables.as_deref().map(|t| t.as_slice());
    let ast = match parse::parse_with_tables(pattern.as_bytes(), &po, tables) {
        Ok(ast) => ast,
        Err(e) => panic!("{pattern:?}: {e:?}"),
    };
    let lo = LowerOptions {
        pattern: pattern.as_bytes(),
        newline: options.newline,
        bsr: options.bsr,
        max_varlookbehind: options.max_varlookbehind,
        width: cg_pcre2_syntax::Width::W8,
    };
    match ir::lower_with_tables(&ast, &lo, tables) {
        Ok(ir) => ir,
        Err(e) => panic!("{pattern:?}: {e:?}"),
    }
}

fn is_char(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Literal(_)
            | NodeKind::CaselessLiteral(_)
            | NodeKind::Class(_)
            | NodeKind::Property(_)
            | NodeKind::AnyChar
            | NodeKind::AnyNotNewline
            | NodeKind::AnyCodeUnit
            | NodeKind::AnyNewline
            | NodeKind::ExtendedGrapheme
    )
}

/// The repeats upstream may possessify, in pattern order (as its bytecode
/// lists them; a repeated group's copies are listed once each): `P` for a
/// possessive one, `N` for one that is not.
fn listing(ir: &Ir) -> String {
    let mut out = String::new();
    let mut stack = vec![ir.root];
    while let Some(id) = stack.pop() {
        let node = &ir.nodes[id.index()];
        if let NodeKind::Repeat(r) = &node.kind {
            if is_char(&ir.nodes[r.child.index()].kind) {
                if r.max != Some(r.min) && r.max != Some(0) {
                    out.push(if r.greed == Greed::Possessive {
                        'P'
                    } else {
                        'N'
                    });
                }
                continue;
            }
            let copies = match (r.min, r.max) {
                (_, Some(0)) => 1,
                (_, Some(m)) => m.max(1),
                (n, None) => n.max(1),
            };
            for _ in 0..copies {
                stack.push(r.child);
            }
            continue;
        }
        let mut kids: Vec<NodeId> = Vec::new();
        node.kind.for_each_child(|c| kids.push(c));
        stack.extend(kids.into_iter().rev());
    }
    out
}

/// The listing after the pass runs with `options`.
fn possessive_with(pattern: &str, options: &CompileOptions) -> String {
    let mut ir = lower(pattern, options);
    if let Err(e) = possess::run(&mut ir, options) {
        panic!("{pattern:?}: {e:?}");
    }
    listing(&ir)
}

fn possessive(pattern: &str, options: u32) -> String {
    possessive_with(pattern, &CompileOptions::with_options(options))
}

/// Patterns and upstream's choices, from PCRE2 10.49's `pcre2test` with
/// `/B` (each letter is one repeat in the listing, see [`listing`]).
#[allow(clippy::type_complexity)]
const UPSTREAM: &[(&str, u32, &str)] = &[
    (r#"a+b"#, 0, "P"),
    (r#"x+$"#, DOLLAR_ENDONLY, "P"),
    (r#"\n+$"#, DOLLAR_ENDONLY, "N"),
    (r#"a+a"#, 0, "N"),
    (r#"a*?b"#, 0, "P"),
    (r#"a+?b"#, 0, "P"),
    (r#"a?b"#, 0, "P"),
    (r#"a{2,5}b"#, 0, "P"),
    (r#"a{0,5}b"#, 0, "P"),
    (r#"a{2,}b"#, 0, "P"),
    (r#"a*"#, 0, "P"),
    (r#"a*?"#, 0, "N"),
    (r#"a+b*"#, 0, "PP"),
    (r#"a+b*?"#, 0, "PN"),
    (r#"a+b*a"#, 0, "NP"),
    (r#"a+b*c"#, 0, "PP"),
    (r#"a+b?a"#, 0, "NP"),
    (r#"\d+\D"#, 0, "P"),
    (r#"\d+\d"#, 0, "N"),
    (r#"\D+\d"#, 0, "P"),
    (r#"\d+\s"#, 0, "P"),
    (r#"\d+\w"#, 0, "N"),
    (r#"\w+\W"#, 0, "P"),
    (r#"\s+\S"#, 0, "P"),
    (r#"\S+\s"#, 0, "P"),
    // Upstream possessifies these three, which loses matches (ABI-029).
    (r#"\R+\s"#, 0, "N"),
    (r#"\S+\v"#, 0, "N"),
    (r#".+\R"#, 0, "N"),
    (r#"\h+\H"#, 0, "P"),
    (r#"\h+\v"#, 0, "P"),
    (r#"\v+\h"#, 0, "P"),
    (r#".+\z"#, 0, "P"),
    (r#".+$"#, 0, "N"),
    (r#"\d+$"#, 0, "P"),
    (r#"\d+\Z"#, 0, "P"),
    (r#"\d+\z"#, 0, "P"),
    (r#"a+$"#, 0, "P"),
    (r#"a+\Z"#, 0, "P"),
    (r#"a+\z"#, 0, "P"),
    (r#"a+$"#, MULTILINE, "N"),
    (r#"\d+$"#, MULTILINE, "P"),
    (r#"[a-z]+\h"#, 0, "N"),
    (r#"[a-z]+$"#, 0, "N"),
    (r#"[a-z]+\z"#, 0, "N"),
    (r#"\h+[a-z]"#, 0, "N"),
    (r#"[a-z]+[0-9]"#, 0, "P"),
    (r#"[a-z]+[0-9a]"#, 0, "N"),
    (r#"[a-z]+\d"#, 0, "P"),
    (r#"[a-z]+\D"#, 0, "N"),
    (r#"\d+[a-z]"#, 0, "P"),
    (r#"[^a]+a"#, 0, "P"),
    (r#"[^a]+b"#, 0, "N"),
    (r#"[^a]+[ab]"#, 0, "N"),
    (r#"[ab]+[^a]"#, 0, "N"),
    (r#"[^a-z]+[a-z]"#, 0, "P"),
    (r#"a+[^a]"#, 0, "P"),
    (r#"a+[^b]"#, 0, "N"),
    (r#"[\d]+\D"#, 0, "P"),
    (r#"[\d]+[\D]"#, 0, "P"),
    (r#"a+\d"#, 0, "P"),
    (r#"1+\d"#, 0, "N"),
    (r#"a+\w"#, 0, "N"),
    (r#"a+\s"#, 0, "P"),
    (r#"\x{20}+\s"#, 0, "N"),
    (r#"\x{20}+\h"#, 0, "N"),
    (r#"\x{0a}+\v"#, 0, "N"),
    (r#"\x{0a}+\R"#, 0, "N"),
    (r#"a+\R"#, 0, "P"),
    (r#"\x{85}+\R"#, 0, "N"),
    (r#"a+."#, 0, "N"),
    (r#"a+\X"#, 0, "N"),
    (r#"\X+a"#, 0, "N"),
    (r#"\X+\z"#, 0, "P"),
    (r#"a+\C"#, 0, "N"),
    (r#"\C+a"#, 0, "N"),
    // `\C` is OP_ALLANY outside UTF mode (#362); in it, a compile error
    // (ABI-031).
    (r#"\C*\z"#, 0, "P"),
    (r#"\C?"#, 0, "P"),
    (r#"\C{2,}\z"#, 0, "P"),
    (r#"a+A"#, CASELESS, "N"),
    (r#"a+b"#, CASELESS, "P"),
    (r#"[aA]+b"#, CASELESS, "P"),
    (r#"[^a]+a"#, CASELESS, "P"),
    (r#"[^a]+b"#, CASELESS, "N"),
    (r#"[^ab]+a"#, CASELESS, "P"),
    (r#"\x{100}+\x{101}"#, UTF, "P"),
    (r#"\x{100}+\x{101}"#, UTF | CASELESS, "N"),
    (r#"k+\x{212a}"#, UTF | CASELESS, "N"),
    (r#"k+l"#, UTF | CASELESS, "P"),
    (r#"[a-z]+[^a-z]"#, UTF, "P"),
    (r#"[^a-z]+[a-z]"#, UTF, "P"),
    (r#"[^a-z]+[^0-9]"#, UTF, "N"),
    (r#"[a\x{100}]+[b\x{101}]"#, UTF, "N"),
    (r#"[a\x{100}]+b"#, UTF, "P"),
    (r#"[a\x{100}]+[bc]"#, UTF, "P"),
    (r#"\x{100}+[a\x{100}]"#, UTF, "N"),
    (r#"\p{L}+\p{N}"#, UTF, "P"),
    (r#"\p{L}+\P{L}"#, UTF, "P"),
    (r#"\p{L}+\p{L}"#, UTF, "N"),
    (r#"\p{Lu}+\p{Ll}"#, UTF, "P"),
    (r#"\p{Lu}+\p{L}"#, UTF, "N"),
    (r#"\p{L}+\p{Lu}"#, UTF, "N"),
    (r#"\p{L}+\p{Nd}"#, UTF, "P"),
    (r#"\p{Xan}+\p{Z}"#, UTF, "P"),
    // Upstream possessifies these two, which loses matches (ABI-027).
    (r#"\p{Xwd}+\p{Mn}"#, UTF, "N"),
    (r#"\x{300}+\p{Xwd}"#, UTF, "N"),
    // A negated word item takes upstream's set (L, N, `_`): cg-pcre2 possessifies
    // none of these, as upstream does not.
    (r#"\x{300}+\W"#, UTF | UCP, "N"),
    (r#"\W+\x{300}"#, UTF | UCP, "N"),
    (r#"\x{203f}+\P{Xwd}"#, UTF, "N"),
    (r#"a+\p{L}"#, UTF, "N"),
    (r#"a+\p{N}"#, UTF, "P"),
    (r#"\p{L}+a"#, UTF, "N"),
    (r#"\p{L}+1"#, UTF, "P"),
    (r#"\p{L}+\z"#, UTF, "P"),
    (r#"\p{L}+$"#, UTF, "N"),
    // Script extensions overlap: U+00B7 is Greek and Latin (ABI-027).
    (r#"\p{Greek}+\p{Latin}"#, UTF, "N"),
    (r#"\p{Greek}+\p{Greek}"#, UTF, "N"),
    // U+0964 is in both script extensions.
    (r#"\p{Dogra}+\p{Gunjala_Gondi}"#, UTF, "N"),
    // Scripts and script extensions no character shares stay possessive,
    // as upstream has them (`scripts_disjoint`).
    (r#"\p{Han}+\p{Arabic}"#, UTF, "P"),
    (r#"\p{sc=Han}+\p{Arabic}"#, UTF, "P"),
    (r#"\p{Arabic}+\p{sc=Han}"#, UTF, "P"),
    (r#"\p{Adlam}+\p{sc=Bhaiksuki}"#, UTF, "P"),
    (r#"\p{sc=Greek}+\p{sc=Latin}"#, UTF, "P"),
    // Repeats of one property share `scripts_disjoint` answers, which keep
    // a script and the script extension of that name apart; a repeat of
    // another property starts afresh.
    (r#"\p{Greek}+\p{sc=Latin}\p{Greek}+\p{Latin}"#, UTF, "PN"),
    (r#"\p{Greek}+\p{Latin}\p{Greek}+\p{sc=Latin}"#, UTF, "NP"),
    (r#"\p{Arabic}+\p{Latin}\p{Greek}+\p{Latin}"#, UTF, "PN"),
    // An item against its own negation.
    (r#"\p{Xuc}+\P{Xuc}"#, UTF | UCP, "P"),
    (r#"\p{L}+[0-9]"#, UTF, "N"),
    (r#"[\p{L}]+1"#, UTF, "P"),
    (r#"[\p{L}]+\p{N}"#, UTF, "N"),
    (r#"\p{Xsp}+a"#, UTF, "P"),
    (r#"\p{Xsp}+\s"#, UTF, "N"),
    (r#"\d+\D"#, UTF | UCP, "P"),
    (r#"\d+\w"#, UTF | UCP, "N"),
    (r#"\d+a"#, UTF | UCP, "P"),
    (r#"\w+\s"#, UTF | UCP, "P"),
    (r#"\s+\S"#, UTF | UCP, "P"),
    (r#"\d+\s"#, UCP, "P"),
    (r#"\w+[a-z]"#, UCP, "N"),
    (r#"(a+)b"#, 0, "P"),
    (r#"(?:a+)b"#, 0, "P"),
    (r#"(?:a+|b+)c"#, 0, "PP"),
    (r#"(?:a+|b+)a"#, 0, "NP"),
    (r#"a+(?:b|c)"#, 0, "P"),
    (r#"a+(?:b|a)"#, 0, "N"),
    (r#"a+(?:b|c)*d"#, 0, "P"),
    (r#"a+(?:b|c)*a"#, 0, "N"),
    (r#"a+(?:b|c)?a"#, 0, "N"),
    (r#"a+(?:b|)c"#, 0, "P"),
    (r#"a+(?:b|)a"#, 0, "N"),
    (r#"a+(b)"#, 0, "P"),
    (r#"a+()b"#, 0, "P"),
    (r#"a+(?:)b"#, 0, "P"),
    (r#"(?>a+)b"#, 0, "P"),
    (r#"(?>a+)a"#, 0, "P"),
    (r#"a+(?>b)"#, 0, "P"),
    (r#"(?=a+)"#, 0, "P"),
    (r#"(?=a+)b"#, 0, "P"),
    (r#"(?!a+)"#, 0, "P"),
    (r#"(?<=a)b+c"#, 0, "P"),
    (r#"(*napla:a+)"#, 0, "N"),
    (r#"(*sr:a+)b"#, 0, "P"),
    (r#"(*sr:\d+)b"#, 0, "N"),
    (r#"(*asr:a+)b"#, 0, "P"),
    (r#"(a)(*scs:(1)a+)b"#, 0, "P"),
    (r#"(?(1)a+|b+)c()"#, 0, "PP"),
    (r#"(?(?=a+)b)"#, 0, "P"),
    (r#"a+(?(1)b|c)()"#, 0, "N"),
    (r#"(a+)b(?1)"#, 0, "N"),
    (r#"(?:a+)b(?R)?"#, 0, "P"),
    (r#"(a+)+b"#, 0, "N"),
    (r#"(?:a+)+b"#, 0, "N"),
    (r#"(?:a+)*b"#, 0, "N"),
    (r#"(?:a+)?b"#, 0, "P"),
    (r#"(?:a+)?a"#, 0, "N"),
    (r#"(?:a+)++b"#, 0, "P"),
    (r#"(?:a+)*+b"#, 0, "P"),
    (r#"(?:a+)?+b"#, 0, "P"),
    (r#"(?:a+)?+a"#, 0, "P"),
    (r#"(a+)++b"#, 0, "P"),
    (r#"x+(?:a+)?+"#, 0, "PP"),
    (r#"x+(?:a+)*+"#, 0, "NP"),
    (r#"x+(?:a+)++"#, 0, "NP"),
    (r#"x+(?:a)+"#, 0, "P"),
    (r#"x+(?:a){0,3}"#, 0, "P"),
    (r#"x+(?:x){0,3}"#, 0, "N"),
    (r#"x+(?:a){2}x"#, 0, "P"),
    (r#"x+(?:a){0}"#, 0, "N"),
    (r#"x+a{0}x"#, 0, "N"),
    (r#"x+a{0}y"#, 0, "P"),
    (r#"x+a{1}"#, 0, "P"),
    (r#"x+x{1}"#, 0, "N"),
    (r#"x+a{2}"#, 0, "P"),
    (r#"x+a{0,1}x"#, 0, "NP"),
    // What follows a possessive optional group is walked too, with the
    // walk's `entered` (#2074, ABI-029); upstream stops at the group's
    // `OP_ONCE` end and makes the first two possessive.
    (r#"a+(?:b)?+a"#, 0, "N"),
    (r#"a+(?:b){0,2}+a"#, 0, "N"),
    (r#"a+(?:b)?+c"#, 0, "P"),
    (r#"a+(?:b){1,2}+a"#, 0, "P"),
    (r#"(?>a+(?:b)?+)a"#, 0, "P"),
    (r#"a+(?C1)b"#, 0, "P"),
    (r#"a+(?C"x")b"#, 0, "P"),
    (r#"a+b"#, AUTO_CALLOUT, "P"),
    (r#"a+a"#, AUTO_CALLOUT, "N"),
    (r#"(?:a+|b)c"#, AUTO_CALLOUT, "P"),
    (r#"a+\Kb"#, 0, "N"),
    (r#"a+\bb"#, 0, "N"),
    (r#"a+^b"#, 0, "N"),
    (r#"a+(*ACCEPT)"#, 0, "N"),
    (r#"a+(*COMMIT)b"#, 0, "N"),
    (r#"a+(*MARK:x)b"#, 0, "N"),
    (r#"a+\1(a)"#, 0, "N"),
    (r#"a+(?i)b"#, 0, "P"),
    (r#"a+(?i:b)"#, 0, "P"),
    (r#"a+(?i)a"#, 0, "N"),
    (r#"a+[]"#, ALLOW_EMPTY_CLASS, "P"),
    (r#"a+[^]"#, ALLOW_EMPTY_CLASS, "N"),
    (r#"[]+a"#, ALLOW_EMPTY_CLASS, "P"),
    (r#"[^]+\z"#, ALLOW_EMPTY_CLASS, "P"),
    (r#"\p{Any}+a"#, 0, "N"),
    (r#"\P{Any}+a"#, 0, "P"),
    (r#"a++b"#, 0, "P"),
    (r#"a*+a"#, 0, "P"),
    (r#"a{2,5}?b"#, 0, "P"),
    (r#"a{0,5}?a"#, 0, "N"),
    (r#"a+b"#, UNGREEDY, "P"),
    (r#"a+?b"#, UNGREEDY, "P"),
    (r#"a*"#, UNGREEDY, "N"),
    (r#".+\R"#, DOTALL, "N"),
    (r#".+a"#, DOTALL, "N"),
    (r#".+\z"#, DOTALL, "P"),
    // Upstream possessifies this, which loses `a\r` (ABI-029).
    (r#"\N+\R"#, 0, "N"),
    // `.` matches no vertical space under NEWLINE_ANY, nor CR or LF
    // under NEWLINE_ANYCRLF, and `\R` starts only with CR or LF under
    // BSR_ANYCRLF.
    (r#"(*ANY).+\R"#, 0, "P"),
    (r#"(*ANY)\N+\R"#, 0, "P"),
    (r#"(*ANY)\R+."#, 0, "P"),
    (r#"(*ANYCRLF)(*BSR_ANYCRLF).+\R"#, 0, "P"),
    (r#"(*ANYCRLF)(*BSR_ANYCRLF)\R+."#, 0, "P"),
    (r#"(*BSR_ANYCRLF)\S+\R"#, 0, "P"),
    // Upstream possessifies these, which lose `a\x0b` and `\r\r`: `.`
    // matches VT under NEWLINE_ANYCRLF, and CR under NEWLINE_LF.
    (r#"(*ANYCRLF).+\R"#, 0, "N"),
    (r#"(*BSR_ANYCRLF)(*LF)\R+."#, 0, "N"),
    // Upstream compares a character with `\R` by the vertical spaces,
    // whatever the BSR setting.
    (r#"(*BSR_ANYCRLF)\x0b+\R"#, 0, "N"),
    (r#"[ab]+[^\x{80}c]"#, 0, "N"),
    (r#"[ab]+[^\x{100}c]"#, UTF, "N"),
    (r#"[^\x{100}]+\x{100}"#, UTF, "P"),
    (r#"[^\x{100}]+a"#, UTF, "N"),
    (r#"[^\x{100}]+[ab]"#, UTF, "N"),
    (r#"[^aA]+a"#, CASELESS, "P"),
    (r#"[^aA]+[bc]"#, CASELESS, "N"),
    // In UTF mode a negated class that holds every character above 255
    // is an OP_CLASS of what it leaves below 256 (#673).
    (r#"[^\W]*\s*"#, 0, "PP"),
    (r#"[^\W]+\s"#, UTF, "P"),
    (r#"[^\W\x{100}]+\s"#, UTF, "P"),
    (r#"[^\x{100}-\x{10ffff}a]+a"#, UTF, "P"),
    (r#"[^\x{100}-\x{10ffff}a]+b"#, UTF, "N"),
    (r#"[^\W]+\s"#, UCP, "N"),
];

#[test]
fn matches_upstream() {
    let mut failures = Vec::new();
    for &(pattern, options, want) in UPSTREAM {
        let got = possessive(pattern, options);
        if got != want {
            failures.push(format!(
                "{pattern:?} ({options:#x}): want {want}, got {got}"
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// A repeated group is one IR node however many copies upstream compiles,
/// so a repeat inside it is possessive only when upstream would make every
/// copy's possessive. Upstream's per-copy choices are in the comments.
#[test]
fn group_copies_take_every_copy() {
    let cases: &[(&str, &str)] = &[
        // CBra a+ Ket CBra a++ Ket b
        ("(a+){2}b", "NN"),
        // three nested optional copies: a+, a+, a++
        ("(?:a+){0,3}b", "NNN"),
        // Once(Bra a+ Ket Bra a++ Ket) b
        ("(?:a+){2}+b", "NN"),
        // each copy: a++ before b
        ("(?:a+b){2}", "PP"),
        // two Once groups, each a++
        ("(?>a+){2}a", "PP"),
        // Bra a+ Ket Bra a+ KetRmax
        ("(?:a+){2,}b", "NN"),
    ];
    for &(pattern, want) in cases {
        assert_eq!(possessive(pattern, 0), want, "{pattern:?}");
    }
}

/// ISO 8859-1's `<ctype.h>` for the letters, as glibc's
/// fr_FR.ISO-8859-1 answers it.
struct Latin1;

fn latin1_upper(c: u8) -> bool {
    c.is_ascii_uppercase() || matches!(c, 0xc0..=0xd6 | 0xd8..=0xde)
}

fn latin1_lower(c: u8) -> bool {
    c.is_ascii_lowercase() || matches!(c, 0xdf..=0xf6 | 0xf8..=0xff)
}

impl Ctype for Latin1 {
    fn is_alnum(&self, c: u8) -> bool {
        self.is_alpha(c) || c.is_ascii_digit()
    }
    fn is_alpha(&self, c: u8) -> bool {
        latin1_upper(c) || latin1_lower(c)
    }
    fn is_cntrl(&self, c: u8) -> bool {
        CLocale.is_cntrl(c)
    }
    fn is_digit(&self, c: u8) -> bool {
        c.is_ascii_digit()
    }
    fn is_graph(&self, c: u8) -> bool {
        c.is_ascii_graphic() || c >= 0xa1
    }
    fn is_lower(&self, c: u8) -> bool {
        latin1_lower(c)
    }
    fn is_print(&self, c: u8) -> bool {
        self.is_graph(c) || c == b' ' || c == 0xa0
    }
    fn is_punct(&self, c: u8) -> bool {
        self.is_graph(c) && !self.is_alnum(c)
    }
    fn is_space(&self, c: u8) -> bool {
        CLocale.is_space(c)
    }
    fn is_upper(&self, c: u8) -> bool {
        latin1_upper(c)
    }
    fn is_xdigit(&self, c: u8) -> bool {
        c.is_ascii_hexdigit()
    }
    fn to_lower(&self, c: u8) -> i32 {
        i32::from(if latin1_upper(c) { c + 0x20 } else { c })
    }
    fn to_upper(&self, c: u8) -> i32 {
        i32::from(if latin1_lower(c) && c != 0xdf && c != 0xff {
            c - 0x20
        } else {
            c
        })
    }
}

/// The compile context's tables decide `\w` and the other cases, as
/// upstream's `ctypes`, `cbits` and `fcc` do. Expectations from
/// `pcre2test` with `locale=fr_FR.ISO8859-1`.
#[test]
fn character_tables() {
    let latin1 = |options: u32| {
        let mut co = CompileOptions::with_options(options);
        co.tables = Some(Arc::new(maketables::build(&Latin1)));
        co
    };
    let cases: &[(&str, u32, &str, &str)] = &[
        // (pattern, options, default tables, Latin-1 tables)
        ("\\w+\\xe9", 0, "P", "N"),
        ("\\xe9+\\w", 0, "P", "N"),
        // \xff is a Latin-1 letter; upstream tests `chr < 255` for `\w`, so
        // `pcre2test` shows `\x{ff}++` there and loses `\xff\xff`.
        ("\\xff+\\w", 0, "P", "N"),
        ("\\w+\\W", 0, "P", "P"),
        ("[a-z]+\\w", 0, "N", "N"),
        ("\\xe9+[\\w]", 0, "P", "N"),
        ("\\xe9+\\xc9", CASELESS, "P", "N"),
        ("[^\\xe9]+\\xc9", CASELESS, "N", "P"),
        ("[^\\xe9]+[\\xc9a]", CASELESS, "N", "N"),
    ];
    for &(pattern, options, default, local) in cases {
        assert_eq!(possessive(pattern, options), default, "{pattern:?}");
        assert_eq!(
            possessive_with(pattern, &latin1(options)),
            local,
            "{pattern:?} with Latin-1 tables"
        );
    }
}

// ---- The switches ----

#[test]
fn off_switches() {
    for (pattern, options) in [("a+b", 0), ("\\d+\\D", 0), ("[a-z]+\\d", UTF)] {
        assert_eq!(possessive(pattern, options), "P", "{pattern:?}");
        // PCRE2_NO_AUTO_POSSESS
        assert_eq!(
            possessive(pattern, options | NO_AUTO_POSSESS),
            "N",
            "{pattern:?}"
        );
        // (*NO_AUTO_POSSESS)
        let verb = format!("(*NO_AUTO_POSSESS){pattern}");
        assert_eq!(possessive(&verb, options), "N", "{verb:?}");
        // pcre2_set_optimize(PCRE2_AUTO_POSSESS_OFF), and
        // PCRE2_OPTIMIZATION_NONE.
        for flags in [OPTIMIZATION_ALL & !OPTIM_AUTO_POSSESS, 0] {
            let mut co = CompileOptions::with_options(options);
            co.optimization_flags = flags;
            assert_eq!(possessive_with(pattern, &co), "N", "{pattern:?}");
        }
        // The flag alone turns it on.
        let mut co = CompileOptions::with_options(options);
        co.optimization_flags = OPTIM_AUTO_POSSESS;
        assert_eq!(possessive_with(pattern, &co), "P", "{pattern:?}");
    }
}

/// The pass reads the options the compile pipeline hands it, so
/// `(*NO_AUTO_POSSESS)` also shows in the compiled pattern's options.
#[test]
fn no_auto_possess_verb_is_reported() {
    let re = match Regex::new(b"(*NO_AUTO_POSSESS)a+b", &CompileOptions::default()) {
        Ok(re) => re,
        Err(e) => panic!("{e:?}"),
    };
    assert_ne!(re.info().all_options & NO_AUTO_POSSESS, 0);
}

// ---- Callouts ----

/// Upstream skips callouts while it looks at what follows a repeat, so
/// callouts between items change nothing.
#[test]
fn callouts_between_items_change_nothing() {
    assert_eq!(possessive("a+(?C1)b", 0), "P");
    assert_eq!(possessive("a+(?C\"text\")b", 0), "P");
    assert_eq!(possessive("a+(?C1)(?C2)a", 0), "N");
    assert_eq!(possessive("\\d+(?C1)\\D", 0), "P");
    assert_eq!(possessive("[a-z]+(?C1)\\d", 0), "P");
    assert_eq!(possessive("\\p{L}+(?C1)\\p{N}", UTF), "P");
    // Automatic callouts before every item: every choice is the same.
    for &(pattern, options, want) in UPSTREAM {
        if pattern.contains("(?C") || options & AUTO_CALLOUT != 0 {
            continue;
        }
        assert_eq!(
            possessive(pattern, options | AUTO_CALLOUT),
            want,
            "{pattern:?} ({options:#x}) with auto callouts"
        );
    }
}

// ---- Bounds ----

/// Upstream's `rec_limit`: one pattern gets at most 999 successful calls
/// of `compare_opcodes()`; every repeat examined after that stays as it
/// is. With one call per repeat, the first 999 of 1200 are possessive.
#[test]
fn call_limit_matches_upstream() {
    let got = possessive(&"a+b".repeat(1200), 0);
    assert_eq!(got.len(), 1200);
    assert_eq!(got.matches('P').count(), 999);
    assert!(got.starts_with(&"P".repeat(999)) && got.ends_with(&"N".repeat(201)));
    // Each branch but the last of a group is a call of its own.
    let got = possessive(&"(?:a+|b+|c+)d".repeat(400), 0);
    assert_eq!(got.matches('P').count(), 999);
    let got = possessive(&"a+(?:b|c|d|e)".repeat(300), 0);
    assert_eq!(got.matches('P').count(), 249);
}

/// Large and deep patterns: no native recursion, and the work is bounded
/// by the call limit times the pattern size.
#[test]
fn large_patterns_are_bounded() {
    // Many branches after a repeat: the call limit stops the walk.
    let wide = format!("a+(?:{})", vec!["b"; 100_000].join("|"));
    assert_eq!(possessive(&wide, 0), "N");
    // Deep nesting, up to the default parens_nest_limit.
    let depth = 240;
    let deep = format!("{}a+{}b", "(?:".repeat(depth), ")".repeat(depth));
    assert_eq!(possessive(&deep, 0), "P");
    let deep = format!("{}a+{}a", "(".repeat(depth), ")".repeat(depth));
    assert_eq!(possessive(&deep, 0), "N");
    // A long run of items that may be empty between a repeat and what
    // decides it.
    let long = format!("a+{}b", "(?:)".repeat(50_000));
    assert_eq!(possessive(&long, 0), "P");
    let long = format!("a+{}a", "c?".repeat(50_000));
    assert!(possessive(&long, 0).starts_with('N'));
}

/// A program with possessive repeats still verifies, and compiles through
/// the whole pipeline.
#[test]
fn possessified_programs_compile() {
    for &(pattern, options, _) in UPSTREAM {
        let co = CompileOptions::with_options(options);
        if let Err(e) = Regex::new(pattern.as_bytes(), &co) {
            panic!("{pattern:?}: {e:?}");
        }
    }
}

// ---- Match results ----

type Outcome = Result<Option<Vec<usize>>, i32>;

fn run_match(re: &Regex, subject: &[u8]) -> Outcome {
    let pairs = usize::try_from(re.capture_count()).unwrap_or(0) + 1;
    let mut ov = vec![UNSET; 2 * pairs];
    let mut st = MatchState::new();
    // A lower match limit than the default keeps the catastrophic patterns
    // of the corpus quick.
    let mo = MatchOptions {
        limits: MatchLimits {
            match_limit: 100_000,
            ..MatchLimits::default()
        },
        ..MatchOptions::default()
    };
    match re.match_at(subject, 0, &mo, &mut st, &mut ov) {
        Err(e) => Err(e.code),
        Ok(out) => match out.status {
            MatchStatus::Matched => Ok(Some(ov)),
            MatchStatus::NoMatch => Ok(None),
            MatchStatus::Partial => Err(-2),
        },
    }
}

fn compile(pattern: &[u8], options: u32) -> Option<Regex> {
    Regex::new(pattern, &CompileOptions::with_options(options)).ok()
}

/// libpcre2 10.49 possessifies these repeats though what follows shares a
/// character with them, and loses the match (`pcre2test` shows `No
/// match`): eleven `AUTOPOSSTAB` entries that share a character with the
/// default tables (three of them, `\S` before `$`, `\Z` and multiline
/// `$`, only under `NEWLINE_ANY` or `NEWLINE_NUL`), NUL before `$` or `\Z`,
/// a branch reaching the end of its own atomic group, and what follows an
/// optional group inside an atomic group. cg-pcre2 keeps each match
/// (ABI-029).
#[test]
fn auto_possess_keeps_matches() {
    // `NEWLINE_LF`, `NEWLINE_ANY` and `NEWLINE_NUL` (pcre2.h).
    const LF: u32 = 2;
    const ANY: u32 = 4;
    const NUL: u32 = 6;
    let cases: &[(&str, u32, u32, &[u8])] = &[
        // \R+ becomes possessive before \s.
        ("\\R+\\s", 0, LF, b"\n\n"),
        // NEL is \S without UCP and \v.
        ("\\S+\\v", 0, LF, b"a\x85"),
        ("\\v+\\S", 0, LF, b"\x85\x85"),
        ("\\S+\\R", 0, LF, b"\x85\x85"),
        // NBSP is \S in the C locale and \h.
        ("\\S+\\h", 0, LF, b"\xa0\xa0"),
        ("\\h+\\S", 0, LF, b"\xa0\xa0"),
        // Above 255, every space is \S.
        ("\\S+\\h", UTF, LF, "\u{2000}\u{2000}".as_bytes()),
        ("\\S+\\v", UTF, LF, "\u{2028}\u{2028}".as_bytes()),
        // `.` matches CR under NEWLINE_LF, \R too.
        (".+\\R", 0, LF, b"a\r"),
        ("\\R+.", 0, LF, b"\r\r"),
        // NUL is a newline under NEWLINE_NUL.
        ("\\x00+$(?s:.)", 0, NUL, b"\0\0"),
        ("\\x00+\\Z(?s:.)", 0, NUL, b"\0\0"),
        ("\\S+$(?s:.)", 0, NUL, b"a\0\0"),
        // NEL is a newline under NEWLINE_ANY.
        ("\\S+$(?s:.)", 0, ANY, b"a\x85\x85"),
        ("\\S+\\Z(?s:.)", 0, ANY, b"a\x85\x85"),
        // A branch but the last of an atomic group reaches its end.
        ("a+(?>b?|c)a", 0, LF, b"aa"),
        ("a+(?>b?|c)(?:d|a)", 0, LF, b"aa"),
        // What follows an optional group is checked in its own call, which
        // has entered the atomic group around it too.
        ("a+(?>(?:b)?)a", 0, LF, b"aa"),
        ("a+(?>(?:b){0,2})a", 0, LF, b"aa"),
        ("a+(?>(b)?)a", 0, LF, b"aa"),
        ("a+(?>(?:b)?c?)a", 0, LF, b"aa"),
        // What follows a possessive optional group, which upstream checks
        // only up to the end of its `OP_ONCE` (#2074).
        ("a+(?:b)?+a", 0, LF, b"aa"),
        ("a+(?:b){0,2}+a", 0, LF, b"aa"),
    ];
    for &(pattern, options, newline, subject) in cases {
        let build = |options: u32| {
            let mut co = CompileOptions::with_options(options);
            co.newline = newline;
            Regex::new(pattern.as_bytes(), &co).ok()
        };
        let Some(on) = build(options) else {
            panic!("{pattern:?}");
        };
        let Some(off) = build(options | NO_AUTO_POSSESS) else {
            panic!("{pattern:?}");
        };
        let without = run_match(&off, subject);
        assert!(
            matches!(without, Ok(Some(_))),
            "{pattern:?} without the pass"
        );
        assert_eq!(run_match(&on, subject), without, "{pattern:?}");
    }
}

/// A repeat before a possessive optional group, with enough before it
/// that libpcre2 10.49's auto-possess budget runs out and it matches
/// (#2074): cg-pcre2 matches whatever the budget, with and without the
/// pass.
#[test]
fn possessive_optional_group_keeps_matches() {
    let a = format!("x*{}a+(?:b)?+a", "(?:y?)?".repeat(10));
    let b = format!("{}a+(?:b)?+a", "x+y".repeat(998));
    let b_subject = format!("{}aa", "xy".repeat(998));
    let c = format!("{}a+(?:b)?+a", "(?:wx+){1,3}y".repeat(200));
    let c_subject = format!("{}aa", "wxy".repeat(200));
    let d = format!("q*{}Zk+(?:m)?+k", "(?:r?)?".repeat(12));
    let cases: [(&str, &str, usize); 5] = [
        (&a, "aa", 2),
        (&b, &b_subject, 1998),
        (&c, &c_subject, 602),
        (&d, "ZkkZkk", 3),
        ("a+(?:b)?+a", "aa", 2),
    ];
    for (pattern, subject, end) in cases {
        for options in [0, NO_AUTO_POSSESS] {
            let Some(re) = compile(pattern.as_bytes(), options) else {
                panic!("{pattern:?}");
            };
            let Ok(Some(ov)) = run_match(&re, subject.as_bytes()) else {
                panic!("{pattern:?} with options {options:#x}");
            };
            assert_eq!(&ov[..2], &[0, end], "{pattern:?} with options {options:#x}");
        }
    }
}

/// The type escapes the type pairs are written with, in `AUTOPOSSTAB`'s
/// column order (`None` for `\C`, `\P` and `\p`, which are not types
/// here).
const TYPES: [Option<&str>; 21] = [
    Some("\\D"),
    Some("\\d"),
    Some("\\S"),
    Some("\\s"),
    Some("\\W"),
    Some("\\w"),
    Some("."),
    Some("(?s:.)"),
    None,
    None,
    None,
    Some("\\R"),
    Some("\\H"),
    Some("\\h"),
    Some("\\V"),
    Some("\\v"),
    Some("\\X"),
    Some("\\Z"),
    Some("\\z"),
    Some("$"),
    Some("(?m:$)"),
];

/// Upstream's `autoposstab` (`pcre2_auto_possess.c`), rows the repeated
/// type in [`TYPES`]' order up to `\X`.
const AUTOPOSSTAB: [&str; 17] = [
    "010000000000000000100",
    "100110000001010101111",
    "000100000001010101111",
    "011001000000000000100",
    "010001000000000000100",
    "000110000001010101111",
    "000000000001000000100",
    "000000000000000000100",
    "000000000000000000100",
    "000000000000000000000",
    "000000000000000000000",
    "010101100000010000100",
    "000000000000010000100",
    "011001000001100100100",
    "000000000001000100100",
    "011001000000011000100",
    "000000000000000000100",
];

/// With the default tables, every type pair is possessified exactly where
/// upstream's table says, but for the entries that share a character
/// (ABI-029): five under every newline convention and BSR setting
/// (`UNSOUND`), three more under `NEWLINE_ANY` and `NEWLINE_NUL`
/// (`UNSOUND_NL`), `.` and `\R` but under `NEWLINE_ANY`, and under
/// `NEWLINE_ANYCRLF` with `BSR_ANYCRLF` (`DOT_R`), and `\S` before `\R`
/// but under `BSR_ANYCRLF`. Outside UTF, in UTF and under UCP (where
/// `\d`, `\s` and `\w` are properties, which are compared otherwise, so
/// only the other types are checked).
#[test]
fn type_pairs_follow_the_table() {
    // (row, column) in [`TYPES`]' order: `\S` before `\h` and `\v`; `\h`
    // and `\v` before `\S`; `\R` before `\s`.
    const UNSOUND: [(usize, usize); 5] = [(2, 13), (2, 15), (13, 2), (15, 2), (11, 3)];
    // `\S` before `\Z`, `$` and multiline `$`, which hold before NEL under
    // NEWLINE_ANY and before NUL under NEWLINE_NUL.
    const UNSOUND_NL: [(usize, usize); 3] = [(2, 17), (2, 19), (2, 20)];
    // `.` before `\R` and `\R` before `.`: `.` matches a character `\R`
    // starts with (CR under NEWLINE_LF, VT under NEWLINE_ANYCRLF, ...).
    const DOT_R: [(usize, usize); 2] = [(6, 11), (11, 6)];
    // `\S` before `\R`: NEL, LS and PS are `\S`, and `\R` under
    // BSR_UNICODE.
    const S_R: (usize, usize) = (2, 11);
    // `NEWLINE_CR` to `NEWLINE_NUL` (pcre2.h).
    const ANY: u32 = 4;
    const ANYCRLF: u32 = 5;
    const NUL: u32 = 6;
    // `PCRE2_BSR_ANYCRLF`.
    const BSR_ANYCRLF: u32 = 2;
    let ctype = |i: usize| i <= 5;
    for (newline, bsr) in (1..=6).flat_map(|n| [(n, 1), (n, BSR_ANYCRLF)]) {
        for options in [0, UTF, UTF | UCP] {
            let mut co = CompileOptions::with_options(options);
            co.newline = newline;
            co.bsr = bsr;
            for (l, row) in AUTOPOSSTAB.iter().enumerate() {
                let Some(lp) = TYPES[l] else { continue };
                for (r, entry) in row.bytes().enumerate() {
                    let Some(rp) = TYPES[r] else { continue };
                    if options & UCP != 0 && (ctype(l) || ctype(r)) {
                        continue;
                    }
                    // A repeated `(?s:.)` would be a group: `(?s)` makes `.`
                    // the dotall one, and its table entries are 0 either way
                    // against `.`.
                    let pattern = if l == 7 {
                        format!("(?s).+{rp}")
                    } else {
                        format!("{lp}+{rp}")
                    };
                    let dot_apart = newline == ANY || (newline == ANYCRLF && bsr == BSR_ANYCRLF);
                    let unsound = UNSOUND.contains(&(l, r))
                        || (matches!(newline, ANY | NUL) && UNSOUND_NL.contains(&(l, r)))
                        || (!dot_apart && DOT_R.contains(&(l, r)))
                        || (bsr != BSR_ANYCRLF && (l, r) == S_R);
                    let want = if entry == b'1' && !unsound { "P" } else { "N" };
                    assert_eq!(
                        possessive_with(&pattern, &co),
                        want,
                        "{pattern:?} with {options:#x} under newline {newline}, bsr {bsr}"
                    );
                }
            }
        }
    }
}

/// The C locale, with `1` also a space and `5` a digit that is not
/// alphanumeric: tables a caller can supply that break the `ctypes`
/// relations `AUTOPOSSTAB` assumes.
struct Odd;

impl Ctype for Odd {
    fn is_alnum(&self, c: u8) -> bool {
        c != b'5' && CLocale.is_alnum(c)
    }
    fn is_alpha(&self, c: u8) -> bool {
        CLocale.is_alpha(c)
    }
    fn is_cntrl(&self, c: u8) -> bool {
        CLocale.is_cntrl(c)
    }
    fn is_digit(&self, c: u8) -> bool {
        CLocale.is_digit(c)
    }
    fn is_graph(&self, c: u8) -> bool {
        CLocale.is_graph(c)
    }
    fn is_lower(&self, c: u8) -> bool {
        CLocale.is_lower(c)
    }
    fn is_print(&self, c: u8) -> bool {
        CLocale.is_print(c)
    }
    fn is_punct(&self, c: u8) -> bool {
        CLocale.is_punct(c)
    }
    fn is_space(&self, c: u8) -> bool {
        c == b'1' || CLocale.is_space(c)
    }
    fn is_upper(&self, c: u8) -> bool {
        CLocale.is_upper(c)
    }
    fn is_xdigit(&self, c: u8) -> bool {
        CLocale.is_xdigit(c)
    }
    fn to_lower(&self, c: u8) -> i32 {
        CLocale.to_lower(c)
    }
    fn to_upper(&self, c: u8) -> i32 {
        CLocale.to_upper(c)
    }
}

/// With a caller's tables, a type pair is possessified only where those
/// tables' `ctypes` bear the entry out; with tables where `1` is a digit
/// and a space, `\d+\s` keeps its match on `11`, which libpcre2 10.49
/// loses (ABI-028).
#[test]
fn type_pairs_follow_the_tables_contents() {
    let odd = || {
        let mut co = CompileOptions::with_options(0);
        co.tables = Some(Arc::new(maketables::build(&Odd)));
        co
    };
    let cases: &[(&str, &str, &str, &[u8])] = &[
        // (pattern, default tables, odd tables, a subject both items share)
        ("\\d+\\s", "P", "N", b"11"),
        ("\\s+\\d", "P", "N", b"11"),
        ("\\w+\\s", "P", "N", b"11"),
        ("\\s+\\w", "P", "N", b"11"),
        ("\\d+\\W", "P", "N", b"55"),
        ("\\W+\\d", "P", "N", b"55"),
        // Complements stay disjoint whatever the tables say.
        ("\\d+\\D", "P", "P", b""),
        ("\\S+\\s", "P", "P", b""),
        ("\\w+\\W", "P", "P", b""),
    ];
    for &(pattern, default, local, subject) in cases {
        assert_eq!(possessive(pattern, 0), default, "{pattern:?}");
        assert_eq!(
            possessive_with(pattern, &odd()),
            local,
            "{pattern:?} with odd tables"
        );
        if !subject.is_empty() {
            let Ok(re) = Regex::new(pattern.as_bytes(), &odd()) else {
                panic!("{pattern:?}");
            };
            assert!(
                matches!(run_match(&re, subject), Ok(Some(_))),
                "{pattern:?} on {subject:?}"
            );
        }
    }
}

/// The automatic callouts a match passes, as (pattern position, subject
/// position).
struct Trace(Vec<(usize, usize)>);

impl CalloutHandler for Trace {
    fn callout(&mut self, b: &CalloutBlock<'_>) -> i32 {
        self.0.push((b.pattern_position, b.current_position));
        0
    }
}

/// A non-UTF `\C*` before `\z` is possessive, so the match does not
/// backtrack into it: libpcre2 10.49 passes three callouts (`+0` at 0, `+3`
/// and `+5` at 2) and cg-pcre2 used to go back to `+3` at 1 and at 0 (#362).
#[test]
fn non_utf_any_code_unit_repeat_is_possessive() {
    let options = AUTO_CALLOUT | NO_START_OPTIMIZE;
    let Some(re) = compile(br"\C*\zx", options) else {
        panic!("compile");
    };
    let mut trace = Trace(Vec::new());
    let mut ov = [UNSET; 2];
    let out = re.match_with_callout(
        b"aa",
        0,
        &MatchOptions::default(),
        &mut MatchState::new(),
        &mut ov,
        Some(&mut trace),
    );
    assert!(matches!(out.map(|o| o.status), Ok(MatchStatus::NoMatch)));
    assert_eq!(trace.0, [(0, 0), (3, 2), (5, 2)]);
}

/// Under NEWLINE_ANY `.+` is possessive before `\R`, so the match does not
/// backtrack into it: libpcre2 10.49 passes `+6` and `+8` once from each
/// start, with `\R` at the end of the subject.
#[test]
fn any_newline_dot_repeat_is_possessive() {
    let options = AUTO_CALLOUT | NO_START_OPTIMIZE;
    let Some(re) = compile(br"(*ANY).+\R", options) else {
        panic!("compile");
    };
    let mut trace = Trace(Vec::new());
    let mut ov = [UNSET; 2];
    let out = re.match_with_callout(
        b"abc",
        0,
        &MatchOptions::default(),
        &mut MatchState::new(),
        &mut ov,
        Some(&mut trace),
    );
    assert!(matches!(out.map(|o| o.status), Ok(MatchStatus::NoMatch)));
    assert_eq!(
        trace.0,
        [(6, 0), (8, 3), (6, 1), (8, 3), (6, 2), (8, 3), (6, 3)]
    );
}

/// The `.`/`\R` and `\S`/`\R` pairs that are possessive under NEWLINE_ANY
/// or BSR_ANYCRLF keep their matches.
#[test]
fn newline_type_repeats_keep_their_matches() {
    let cases: &[(&[u8], &[u8])] = &[
        (br"(*ANY).+\R", b"ab\x85"),
        (br"(*ANY).+\R", b"ab\r\n"),
        (br"(*ANY)\R+.", b"\n\nx"),
        (br"(*ANYCRLF)(*BSR_ANYCRLF).+\R", b"ab\r\n"),
        (br"(*ANYCRLF)(*BSR_ANYCRLF)\R+.", b"\r\n\rx"),
        (br"(*BSR_ANYCRLF)\S+\R", b"a\x85\r\n"),
    ];
    for &(pattern, subject) in cases {
        let (Some(on), Some(off)) = (compile(pattern, 0), compile(pattern, NO_AUTO_POSSESS)) else {
            panic!("{pattern:?}");
        };
        let without = run_match(&off, subject);
        assert!(
            matches!(without, Ok(Some(_))),
            "{pattern:?} without the pass"
        );
        assert_eq!(run_match(&on, subject), without, "{pattern:?}");
    }
}

/// The pattern blocks of testinput1 whose modifiers are plain options,
/// with the subjects that need no match-time modifiers:
/// `(pattern, options, subjects)`.
fn testinput1() -> Vec<(Vec<u8>, u32, Vec<Vec<u8>>)> {
    let tf = match cg_pcre2_testdata::load(1) {
        Ok(tf) => tf,
        Err(e) => panic!("cannot read testinput1: {e}"),
    };
    let mut blocks = Vec::new();
    for block in tf.blocks {
        let (Ok(pattern), Ok(mods)) = (block.pattern, block.modifiers) else {
            continue;
        };
        let Some(options) = plain_options(&mods) else {
            continue;
        };
        let subjects = block
            .subjects
            .iter()
            .filter(|s| plain_options(&s.defaults) == Some(0))
            .filter_map(|s| s.parsed.as_ref().ok())
            .filter(|line| line.modifiers.is_empty())
            .filter_map(|line| line.encode(false).ok())
            .collect();
        blocks.push((pattern, options, subjects));
    }
    blocks
}

/// Modifiers (`#pattern` or `#subject` defaults first) as options, or
/// `None` if one is not a plain option.
fn plain_options(mods: &[cg_pcre2_testdata::Modifier]) -> Option<u32> {
    let mut options = 0;
    for m in mods {
        if m.value.is_some() {
            return None;
        }
        let bit = match m.name {
            // No compile effect; with g, only the first match is compared.
            "mark" | "aftertext" | "global" => 0,
            "dupnames" => DUPNAMES,
            "no_start_optimize" => NO_START_OPTIMIZE,
            "caseless" => CASELESS,
            "multiline" => MULTILINE,
            "dotall" => DOTALL,
            "extended" => EXTENDED,
            "no_auto_capture" => NO_AUTO_CAPTURE,
            _ => return None,
        };
        if m.off {
            options &= !bit;
        } else if bit == EXTENDED && m.short && options & EXTENDED != 0 {
            // A second one-letter x is xx.
            options = (options & !EXTENDED) | EXTENDED_MORE;
        } else {
            options |= bit;
        }
    }
    Some(options)
}

/// The reader's option rules take effect on testinput1: a later
/// `#pattern -no_start_optimize` clears the default, and `xx` is
/// EXTENDED_MORE.
#[test]
fn testinput1_reader_options() {
    let blocks = testinput1();
    let first_nso = blocks
        .iter()
        .position(|b| b.1 & NO_START_OPTIMIZE != 0)
        .expect("no block under #pattern no_start_optimize");
    assert!(
        blocks[first_nso..]
            .iter()
            .any(|b| b.1 & NO_START_OPTIMIZE == 0),
        "#pattern -no_start_optimize is not honoured"
    );
    assert!(
        blocks
            .iter()
            .any(|b| b.1 & EXTENDED_MORE != 0 && b.1 & EXTENDED == 0),
        "no xx block reads as EXTENDED_MORE"
    );
}

/// The differential test the issue asks for: on testinput1's patterns and
/// subjects, the pass never changes a match result.
#[test]
fn testinput1_results_unchanged() {
    let mut compared = 0usize;
    let mut changed_patterns = 0usize;
    let mut failures = Vec::new();
    for (pattern, options, subjects) in testinput1() {
        let (Some(on), Some(off)) = (
            compile(&pattern, options),
            compile(&pattern, options | NO_AUTO_POSSESS),
        ) else {
            continue;
        };
        if let Ok(text) = std::str::from_utf8(&pattern)
            && possessive(text, options).contains('P')
        {
            changed_patterns += 1;
        }
        for subject in subjects {
            let (a, b) = (run_match(&on, &subject), run_match(&off, &subject));
            // The pass saves steps, so only one side may run out of them.
            if a == Err(codes::ERROR_MATCHLIMIT) || b == Err(codes::ERROR_MATCHLIMIT) {
                continue;
            }
            compared += 1;
            if a != b {
                failures.push(format!(
                    "{:?} /{options:#x} on {:?}: {a:?} with the pass, {b:?} without",
                    String::from_utf8_lossy(&pattern),
                    String::from_utf8_lossy(&subject)
                ));
            }
        }
    }
    eprintln!("compared {compared} subjects, {changed_patterns} patterns changed");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    // The corpus must exercise the pass: guard against a reader that
    // silently finds nothing.
    assert!(compared > 1000, "only {compared} subjects compared");
    assert!(
        changed_patterns > 100,
        "only {changed_patterns} patterns changed"
    );
}

/// Property repeats under UTF or UCP where upstream's property rules
/// possessify past a character the next item matches, and lose the match
/// (ABI-027): cg-pcre2 compares properties by what the matcher matches, so
/// each gives the result it gives without the pass.
#[test]
fn property_repeats_keep_their_matches() {
    let cases: &[(&str, u32, &str)] = &[
        // \w under UCP is L, N, Mn and Pc, not L, N and `_`.
        ("\\w+\\x{300}", UTF | UCP, "a\u{300}"),
        ("\\x{300}+\\w", UTF | UCP, "\u{300}\u{300}"),
        ("\\w+\\x{203f}", UTF | UCP, "a\u{203f}"),
        ("\\x{300}+\\p{Xwd}", UTF, "\u{300}\u{300}"),
        ("\\w+\\p{Mn}", UTF | UCP, "a\u{300}"),
        ("\\w+\\p{M}", UTF | UCP, "a\u{300}"),
        ("\\p{M}+\\w", UTF | UCP, "\u{300}\u{300}"),
        ("\\w+\\p{Pc}", UTF | UCP, "a_"),
        ("\\p{Pc}+\\w", UTF | UCP, "__"),
        // U+180E is a space to PCRE and Cf.
        ("\\s+\\p{Cf}", UTF | UCP, "\u{180e}\u{180e}"),
        ("\\p{Cf}+\\s", UTF | UCP, "\u{180e}\u{180e}"),
        // L& is part of Xan: a digit is in \P{L&} and \p{Xan}.
        ("\\P{L&}+\\p{Xan}", UTF, "11"),
        ("\\p{Xan}+\\P{L&}", UTF, "11"),
        // Two negated items share whatever neither excludes.
        ("\\P{Greek}+\\P{Latin}", UTF, "11"),
        ("\\P{Lu}+\\P{Ll}", UTF, "11"),
        // U+00B7 is Greek and Latin by extension; U+0342 is Inherited by
        // script and Greek by extension.
        ("\\p{Greek}+\\p{Latin}", UTF, "\u{b7}\u{b7}"),
        ("\\p{sc=Inherited}+\\p{scx=Greek}", UTF, "\u{342}\u{342}"),
        ("\\p{scx=Greek}+\\p{scx=Inherited}", UTF, "\u{342}\u{342}"),
        // U+0964 is Devanagari by script, and Dogra and Gunjala Gondi among
        // its extensions.
        ("\\p{Dogra}+\\p{Gunjala_Gondi}", UTF, "\u{964}\u{964}"),
    ];
    for &(pattern, options, subject) in cases {
        let Some(on) = compile(pattern.as_bytes(), options) else {
            panic!("{pattern:?}");
        };
        let Some(off) = compile(pattern.as_bytes(), options | NO_AUTO_POSSESS) else {
            panic!("{pattern:?}");
        };
        let without = run_match(&off, subject.as_bytes());
        assert!(
            matches!(without, Ok(Some(_))),
            "{pattern:?} without the pass"
        );
        assert_eq!(run_match(&on, subject.as_bytes()), without, "{pattern:?}");
    }
}

/// The comparisons the fix narrows still possessify where no character is
/// shared: `\w` before a space separator, a positive L& before a negated
/// Xan, `\s` before a letter.
#[test]
fn property_repeats_still_possessified() {
    for (pattern, options) in [
        ("\\w+\\p{Zs}", UTF | UCP),
        ("\\p{L&}+\\P{Xan}", UTF),
        ("\\s+\\p{Lu}", UTF | UCP),
        ("\\w+\\p{Cc}", UTF | UCP),
    ] {
        assert_eq!(possessive(pattern, options), "P", "{pattern:?}");
    }
}
