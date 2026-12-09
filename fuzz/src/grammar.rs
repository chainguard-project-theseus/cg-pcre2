//! The grammar-aware mutator behind the `regex` target (design 8,
//! architecture 4.3).
//!
//! Byte mutations of a pattern mostly produce compile errors, so the
//! matcher sees few new shapes. This module parses the pattern part of an
//! input into a loose syntax tree (atoms, groups, alternatives,
//! quantified items), mutates the tree with the PCRE2 10.49 grammar written
//! as the tables below, and writes it back:
//!
//! - insert, delete or replace a node, or an alternative;
//! - wrap a run of nodes in a group (any group form: capturing, named,
//!   atomic, lookaround, non-atomic, script run, conditional, with
//!   options) or in a quantifier;
//! - swap, add or drop one item of a character class;
//! - copy a node elsewhere, or (in [`crossover`]) splice in a node from a
//!   second input.
//!
//! The parse is lossless: writing an unmutated tree gives back the same
//! bytes, malformed patterns included. The header keeps its layout (only
//! the pattern length changes) and the subject is left alone; [`mutate`]
//! hands those, and a fixed share of whole inputs, to libFuzzer's byte
//! mutator so malformed patterns stay covered.
//!
//! No recursion: the tree is built, written and walked with explicit
//! stacks, and a mutation that would nest groups deeper than the default
//! `parens_nest_limit` is dropped (design 6 rule 5).

use cg_pcre2::defaults::PARENS_NEST_LIMIT;
use cg_pcre2::options::UTF;

use crate::{HEADER_LEN, MAX_LEN, PLEN_AT, split_input};

/// Percent of [`mutate`] calls left to libFuzzer's byte mutator, over the
/// whole input.
const BYTES_PERCENT: u64 = 20;

/// Percent of [`mutate`] calls that byte-mutate only the subject.
const SUBJECT_PERCENT: u64 = 10;

/// Attempts at a mutation that fits before giving up on one input.
const ATTEMPTS: usize = 8;

/// The deepest group nesting a mutation may produce.
pub const MAX_DEPTH: usize = PARENS_NEST_LIMIT as usize;

// The grammar, as tables. Each entry is written as it is; `N` and `M`
// below stand for a group number and a group name the generator fills in.

/// Literal characters, escaped metacharacters and short runs.
const LITERALS: &[&[u8]] = &[
    b"a",
    b"b",
    b"c",
    b"x",
    b"z",
    b"A",
    b"0",
    b"7",
    b" ",
    b"-",
    b"_",
    b",",
    b":",
    b"ab",
    b"abc",
    b"\\.",
    b"\\*",
    b"\\+",
    b"\\?",
    b"\\(",
    b"\\)",
    b"\\[",
    b"\\]",
    b"\\{",
    b"\\}",
    b"\\|",
    b"\\\\",
    b"\\$",
    b"\\^",
    b"\\/",
    b"\\-",
    b"}",
    b"]",
    b"{",
    b"#",
    b"\n",
    b"\r",
    b"\t",
    b"\xc3\xa9",
    b"\xe2\x82\xac",
    b"\xf0\x9f\x98\x80",
    b"\xc4\xb0",
    b"\xc5\xbf",
    b"K",
];

/// Backslash escapes: character types, assertions, code points.
const ESCAPES: &[&[u8]] = &[
    b"\\d",
    b"\\D",
    b"\\w",
    b"\\W",
    b"\\s",
    b"\\S",
    b"\\h",
    b"\\H",
    b"\\v",
    b"\\V",
    b"\\R",
    b"\\N",
    b"\\X",
    b"\\C",
    b"\\b",
    b"\\B",
    b"\\A",
    b"\\z",
    b"\\Z",
    b"\\G",
    b"\\K",
    b"\\x41",
    b"\\x7f",
    b"\\xff",
    b"\\x{7f}",
    b"\\o{101}",
    b"\\101",
    b"\\0",
    b"\\07",
    b"\\n",
    b"\\t",
    b"\\e",
    b"\\f",
    b"\\r",
    b"\\a",
    b"\\cA",
    b"\\c?",
    b"\\c[",
    b"\\E",
    b"\\x",
    b"\\u0041",
    b"\\U",
    b"\\l",
];

/// Escapes and literals that need UTF mode.
const WIDE: &[&[u8]] = &[
    b"\\x{100}",
    b"\\x{263a}",
    b"\\x{10ffff}",
    b"\\x{d800}",
    b"\\N{U+263A}",
    b"\\o{400}",
    b"\\x{130}",
    b"\\x{212a}",
];

/// Unicode property names for `\p{..}` and `\P{..}`.
const PROPERTIES: &[&[u8]] = &[
    b"L",
    b"Lu",
    b"Ll",
    b"Lt",
    b"Lm",
    b"Lo",
    b"L&",
    b"Lc",
    b"M",
    b"Mn",
    b"N",
    b"Nd",
    b"Nl",
    b"No",
    b"P",
    b"Pd",
    b"Ps",
    b"Pe",
    b"S",
    b"Sm",
    b"Sc",
    b"Z",
    b"Zs",
    b"C",
    b"Cc",
    b"Cf",
    b"Co",
    b"Cn",
    b"Cs",
    b"Any",
    b"Xan",
    b"Xps",
    b"Xsp",
    b"Xwd",
    b"Xuc",
    b"Greek",
    b"Latin",
    b"Han",
    b"Arabic",
    b"Cyrillic",
    b"Hebrew",
    b"Common",
    b"Inherited",
    b"Unknown",
    b"sc=Greek",
    b"scx=Latin",
    b"Script=Han",
    b"Script_Extensions=Greek",
    b"bc=L",
    b"bc=AL",
    b"bidiclass=R",
    b"Bidi_Class:EN",
    b"Bidi_C",
    b"Alpha",
    b"Hex",
    b"ASCII",
    b"Lowercase",
    b"Uppercase",
    b"White_Space",
    b"Emoji",
    b"Ideographic",
    b"^L",
    b"^Nd",
    b" l u ",
    b"Nonesuch",
];

/// POSIX class names, for `[:name:]` inside a class.
const POSIX: &[&[u8]] = &[
    b"alpha", b"digit", b"alnum", b"space", b"upper", b"lower", b"punct", b"print", b"graph",
    b"cntrl", b"xdigit", b"word", b"blank", b"ascii", b"^alpha", b"^digit", b"^space",
];

/// Class items other than POSIX names and properties.
const CLASS_ITEMS: &[&[u8]] = &[
    b"a",
    b"z",
    b"a-z",
    b"A-Z",
    b"0-9",
    b"a-f",
    b"\\d",
    b"\\D",
    b"\\w",
    b"\\W",
    b"\\s",
    b"\\S",
    b"\\h",
    b"\\v",
    b"\\R",
    b"\\N",
    b"\\]",
    b"\\\\",
    b"\\-",
    b"-",
    b"^",
    b".",
    b"$",
    b"(",
    b"\\n",
    b"\\x00-\\x1f",
    b"\\x41-\\x5a",
    b"\\b",
    b"\\Qa]\\E",
    b"\xc3\xa9",
    b"[",
    b"\\E",
];

/// Whole classes the item generator does not build.
const CLASSES: &[&[u8]] = &[
    b"[]a]",
    b"[^]a]",
    b"[]",
    b"[^]",
    b"[[:<:]]",
    b"[[:>:]]",
    b"[[.a.]]",
    b"[[=a=]]",
    b"(?[ [a-z] - [aeiou] ])",
    b"(?[ \\d & [0-5] ])",
    b"(?[ [a] | [b] ])",
    b"(?[ ![a] ])",
    b"(?[ [abc] ^ [b] ])",
    b"(?[ \\p{L} + \\d ])",
    b"(?[ ( [a-z] - [b] ) & [a-c] ])",
    b"[a-z--aeiou]",
    b"[\\w&&\\d]",
    b"[[a-z]||[0-9]]",
    b"[a~~b]",
];

/// Group openers; each is closed by `)`. Named openers are built apart.
const GROUPS: &[&[u8]] = &[
    b"(",
    b"(",
    b"(?:",
    b"(?:",
    b"(?|",
    b"(?>",
    b"(?=",
    b"(?!",
    b"(?<=",
    b"(?<!",
    b"(*pla:",
    b"(*plb:",
    b"(*nla:",
    b"(*nlb:",
    b"(*atomic:",
    b"(*sr:",
    b"(*asr:",
    b"(*napla:",
    b"(*naplb:",
    b"(*positive_lookahead:",
    b"(*negative_lookbehind:",
    b"(*non_atomic_positive_lookahead:",
    b"(*script_run:",
    b"(*atomic_script_run:",
    b"(?*",
    b"(?<*",
    b"(?i:",
    b"(?-i:",
    b"(?^:",
    b"(?x:",
    b"(?xx:",
    b"(?s:",
    b"(?m:",
    b"(?n:",
    b"(?U:",
    b"(?J:",
    b"(?i-s:",
    b"(?aD:",
    b"(?r:",
    b"(?^i:",
];

/// Conditions that need no group to exist; `(?(N)` and the named forms
/// are built apart.
const CONDITIONS: &[&[u8]] = &[
    b"(?(R)",
    b"(?(R1)",
    b"(?(DEFINE)",
    b"(?(VERSION>=10.0)",
    b"(?(VERSION=10.49)",
    b"(?(?=a)",
    b"(?(?!a)",
    b"(?(?<=a)",
    b"(?(?<!\\d)",
    b"(?(*pla:b)",
];

/// Quantifiers, greedy, lazy and possessive.
const QUANTIFIERS: &[&[u8]] = &[
    b"*",
    b"+",
    b"?",
    b"*?",
    b"+?",
    b"??",
    b"*+",
    b"++",
    b"?+",
    b"{2}",
    b"{1,3}",
    b"{2,}",
    b"{,2}",
    b"{0}",
    b"{0,1}?",
    b"{1,2}+",
    b"{3,5}",
    b"{1,}?",
    b"{ 1 , 2 }",
    b"{100}",
];

/// Backtracking control verbs.
const VERBS: &[&[u8]] = &[
    b"(*ACCEPT)",
    b"(*FAIL)",
    b"(*F)",
    b"(*COMMIT)",
    b"(*PRUNE)",
    b"(*PRUNE:A)",
    b"(*SKIP)",
    b"(*SKIP:A)",
    b"(*THEN)",
    b"(*THEN:B)",
    b"(*MARK:A)",
    b"(*:A)",
    b"(*:B)",
    b"(*ACCEPT:X)",
    b"(*COMMIT:X)",
    b"(*FAIL:X)",
    b"(*F:)",
];

/// Callouts, numbered and with each string delimiter.
const CALLOUTS: &[&[u8]] = &[
    b"(?C)",
    b"(?C0)",
    b"(?C1)",
    b"(?C255)",
    b"(?C\"x\")",
    b"(?C'a)b')",
    b"(?C{t})",
    b"(?C`q`)",
    b"(?C^z^)",
    b"(?C%p%)",
    b"(?C#h#)",
    b"(?C$d$)",
    b"(?C\"\"\"\")",
];

/// Inline option settings.
const OPTIONS: &[&[u8]] = &[
    b"(?i)",
    b"(?-i)",
    b"(?m)",
    b"(?s)",
    b"(?x)",
    b"(?xx)",
    b"(?n)",
    b"(?U)",
    b"(?J)",
    b"(?^)",
    b"(?^i)",
    b"(?im-sx)",
    b"(?aD)",
    b"(?aS)",
    b"(?aW)",
    b"(?aP)",
    b"(?aT)",
    b"(?a)",
    b"(?r)",
    b"(?-r)",
];

/// Start-of-pattern items, inserted only at the very start.
const START: &[&[u8]] = &[
    b"(*UTF)",
    b"(*UCP)",
    b"(*NO_AUTO_POSSESS)",
    b"(*NO_START_OPT)",
    b"(*NO_DOTSTAR_ANCHOR)",
    b"(*NO_JIT)",
    b"(*NOTEMPTY)",
    b"(*NOTEMPTY_ATSTART)",
    b"(*LIMIT_MATCH=10)",
    b"(*LIMIT_DEPTH=10)",
    b"(*LIMIT_HEAP=1)",
    b"(*CR)",
    b"(*LF)",
    b"(*CRLF)",
    b"(*ANYCRLF)",
    b"(*ANY)",
    b"(*NUL)",
    b"(*BSR_ANYCRLF)",
    b"(*BSR_UNICODE)",
    b"(*CASELESS_RESTRICT)",
    b"(*TURKISH_CASING)",
];

/// `\Q..\E` quoting, always terminated so it quotes only itself.
const QUOTES: &[&[u8]] = &[
    b"\\Qa.b\\E",
    b"\\Q(*\\E",
    b"\\Q\\E",
    b"\\Q]|\\E",
    b"\\Q\\\\E",
];

/// Anchors and the dot.
const ANCHORS: &[&[u8]] = &[b"^", b"$", b"."];

/// A small deterministic generator (SplitMix64): a mutation depends only
/// on its seed, as libFuzzer requires.
#[derive(Debug)]
pub struct Rng(u64);

impl Rng {
    /// A generator seeded with `seed`.
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `n`, or 0 when `n` is 0.
    fn below(&mut self, n: usize) -> usize {
        match u64::try_from(n) {
            Ok(0) | Err(_) => 0,
            Ok(m) => usize::try_from(self.next() % m).unwrap_or(0),
        }
    }

    fn percent(&mut self, p: u64) -> bool {
        self.next() % 100 < p
    }

    fn pick<'a>(&mut self, table: &[&'a [u8]]) -> &'a [u8] {
        table.get(self.below(table.len())).copied().unwrap_or(b"a")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// Bytes copied as they are: a literal, an escape, a class, a verb,
    /// a callout, an option setting, a back reference or recursion.
    Atom,
    /// `text` is the opener (`(`, `(?:`, `(?(1)`, `(*pla:`, ...), the
    /// children are [`Kind::Alt`] nodes, and `)` follows when closed. The
    /// root is a group with no opener that is never closed.
    Group { closed: bool },
    /// A sequence of items.
    Alt,
    /// One child, the item; `text` is the quantifier.
    Quant,
}

#[derive(Clone, Debug)]
struct Node {
    kind: Kind,
    text: Vec<u8>,
    kids: Vec<usize>,
}

/// A pattern as a tree of nodes in an arena (index 0 is the root). Nodes a
/// mutation unlinks stay in the arena; only those reachable from the root
/// are written.
#[derive(Clone, Debug)]
pub struct Tree {
    nodes: Vec<Node>,
}

/// An item of an alternative, with the group depth it sits at.
#[derive(Clone, Copy, Debug)]
struct Site {
    alt: usize,
    index: usize,
    depth: usize,
}

/// What a walk of the tree finds.
#[derive(Debug, Default)]
struct Walk {
    sites: Vec<Site>,
    /// Alternatives, with their depth.
    alts: Vec<(usize, usize)>,
    /// Groups, with their depth (the root at 0).
    groups: Vec<(usize, usize)>,
    depth: usize,
}

/// What the generator knows about the pattern: groups it may refer to.
#[derive(Debug)]
struct Ctx {
    captures: usize,
    names: Vec<Vec<u8>>,
    utf: bool,
}

/// The length of the UTF-8 character (or stray byte) at `i`.
fn char_len(p: &[u8], i: usize) -> usize {
    let mut n = 1;
    if p.get(i).is_some_and(|&b| b >= 0xc0) {
        while n < 4 && p.get(i + n).is_some_and(|&b| b & 0xc0 == 0x80) {
            n += 1;
        }
    }
    n
}

/// The index just past the first `close` at or after `from`, or the end.
fn past(p: &[u8], from: usize, close: u8) -> usize {
    p.get(from..)
        .and_then(|s| s.iter().position(|&b| b == close))
        .map_or(p.len(), |k| from + k + 1)
}

/// The index just past the first `\E` at or after `from`, or the end.
fn past_quote(p: &[u8], from: usize) -> usize {
    p.get(from..)
        .and_then(|s| s.windows(2).position(|w| w == b"\\E"))
        .map_or(p.len(), |k| from + k + 2)
}

fn count(p: &[u8], from: usize, max: usize, f: fn(&u8) -> bool) -> usize {
    p.get(from..)
        .map_or(0, |s| s.iter().take(max).take_while(|b| f(b)).count())
}

/// The length of the escape starting with the backslash at `i`.
fn escape_len(p: &[u8], i: usize) -> usize {
    let Some(&c) = p.get(i + 1) else {
        return 1;
    };
    let next = p.get(i + 2).copied();
    let end = match (c, next) {
        (b'Q', _) => past_quote(p, i + 2),
        (b'x' | b'o' | b'N' | b'p' | b'P' | b'g' | b'k', Some(b'{')) => past(p, i + 3, b'}'),
        (b'g' | b'k', Some(b'<')) => past(p, i + 3, b'>'),
        (b'g' | b'k', Some(b'\'')) => past(p, i + 3, b'\''),
        (b'p' | b'P' | b'c', Some(_)) => i + 2 + char_len(p, i + 2),
        (b'x', _) => i + 2 + count(p, i + 2, 2, u8::is_ascii_hexdigit),
        (b'0'..=b'9', _) => i + 2 + count(p, i + 2, usize::MAX, u8::is_ascii_digit),
        (b'g', _) => {
            let sign = usize::from(matches!(next, Some(b'-' | b'+')));
            i + 2 + sign + count(p, i + 2 + sign, usize::MAX, u8::is_ascii_digit)
        }
        _ => i + 1 + char_len(p, i + 1),
    };
    end.min(p.len()) - i
}

/// The length of the class starting with the `[` at `i`.
fn class_len(p: &[u8], i: usize) -> usize {
    let mut j = i + 1;
    if p.get(j) == Some(&b'^') {
        j += 1;
    }
    if p.get(j) == Some(&b']') {
        j += 1;
    }
    while let Some(&b) = p.get(j) {
        match b {
            b'\\' => j += escape_len(p, j),
            b'[' if matches!(p.get(j + 1), Some(b':' | b'.' | b'=')) => {
                let close = [p[j + 1], b']'];
                j = p
                    .get(j + 2..)
                    .and_then(|s| s.windows(2).position(|w| w == close))
                    .map_or(j + 1, |k| j + 2 + k + 2);
            }
            b']' => return j + 1 - i,
            _ => j += char_len(p, j),
        }
    }
    p.len() - i
}

/// The length of a callout `(?C..)` at `i`, through its `)`.
fn callout_len(p: &[u8], i: usize) -> usize {
    let open = p.get(i + 3).copied();
    let close = match open {
        Some(b'{') => b'}',
        Some(d @ (b'`' | b'\'' | b'"' | b'^' | b'%' | b'#' | b'$')) => d,
        _ => return past(p, i + 3, b')') - i,
    };
    let mut j = i + 4;
    loop {
        let k = past(p, j, close);
        if k >= p.len() {
            return p.len() - i;
        }
        if p[k] == close {
            j = k + 1; // a doubled delimiter
        } else {
            return past(p, k, b')') - i;
        }
    }
}

/// The length of a Perl extended class `(?[..])` at `i`.
fn ext_class_len(p: &[u8], i: usize) -> usize {
    let mut j = i + 3;
    let mut depth = 0usize;
    while let Some(&b) = p.get(j) {
        match b {
            b'\\' => j += escape_len(p, j),
            b'[' => {
                depth += 1;
                j += 1;
            }
            b']' if depth == 0 => {
                if p.get(j + 1) == Some(&b')') {
                    return j + 2 - i;
                }
                j += 1;
            }
            b']' => {
                depth -= 1;
                j += 1;
            }
            _ => j += 1,
        }
    }
    p.len() - i
}

/// What a `(` at `i` opens: an atom (comment, verb, callout, option
/// setting, reference) or a group, with its length.
enum Open {
    Atom(usize),
    Group(usize),
}

fn open(p: &[u8], i: usize) -> Open {
    let at = |k: usize| p.get(i + k).copied();
    let to_close = |from: usize| Open::Atom(past(p, i + from, b')') - i);
    match at(1) {
        Some(b'*') => {
            let name = count(p, i + 2, usize::MAX, |b| {
                b.is_ascii_alphanumeric() || *b == b'_'
            });
            if name > 0
                && at(2).is_some_and(|b| b.is_ascii_lowercase())
                && at(2 + name) == Some(b':')
            {
                Open::Group(3 + name)
            } else {
                to_close(2)
            }
        }
        Some(b'?') => match (at(2), at(3)) {
            (Some(b'#'), _) => to_close(2),
            (Some(b'('), Some(b'?' | b'*')) => Open::Group(2),
            (Some(b'('), _) => Open::Group(past(p, i + 3, b')') - i),
            (Some(b'C'), _) => Open::Atom(callout_len(p, i)),
            (Some(b'R' | b'0'..=b'9' | b'&'), _) => to_close(2),
            (Some(b'+' | b'-'), Some(b'0'..=b'9')) => to_close(2),
            (Some(b'P'), Some(b'<')) => Open::Group(past(p, i + 4, b'>') - i),
            (Some(b'P'), Some(b'>' | b'=')) => to_close(2),
            (Some(b'<'), Some(b'=' | b'!' | b'*')) => Open::Group(4),
            (Some(b'<'), _) => Open::Group(past(p, i + 3, b'>') - i),
            (Some(b'\''), _) => Open::Group(past(p, i + 3, b'\'') - i),
            (Some(b':' | b'|' | b'>' | b'=' | b'!' | b'*'), _) => Open::Group(3),
            (Some(b'['), _) => Open::Atom(ext_class_len(p, i)),
            _ => {
                let j = i
                    + 2
                    + count(p, i + 2, usize::MAX, |b| {
                        b.is_ascii_alphabetic() || *b == b'^' || *b == b'-'
                    });
                match p.get(j) {
                    Some(b')') => Open::Atom(j + 1 - i),
                    Some(b':') => Open::Group(j + 1 - i),
                    _ => Open::Group(2),
                }
            }
        },
        _ => Open::Group(1),
    }
}

/// The length of a quantifier at `i` (with its lazy or possessive
/// suffix), or 0 when there is none.
fn quantifier_len(p: &[u8], i: usize) -> usize {
    let base = match p.get(i) {
        Some(b'*' | b'+' | b'?') => 1,
        Some(b'{') => {
            let space = |j: usize| j + count(p, j, usize::MAX, |b| *b == b' ');
            let mut j = space(i + 1);
            let lo = count(p, j, usize::MAX, u8::is_ascii_digit);
            j = space(j + lo);
            let mut hi = 0;
            let comma = p.get(j) == Some(&b',');
            if comma {
                j = space(j + 1);
                hi = count(p, j, usize::MAX, u8::is_ascii_digit);
                j = space(j + hi);
            }
            if p.get(j) == Some(&b'}') && (lo > 0 || (comma && hi > 0)) {
                j + 1 - i
            } else {
                return 0;
            }
        }
        _ => return 0,
    };
    base + usize::from(matches!(p.get(i + base), Some(b'+' | b'?')))
}

impl Tree {
    fn add(&mut self, kind: Kind, text: &[u8], kids: Vec<usize>) -> usize {
        self.nodes.push(Node {
            kind,
            text: text.to_vec(),
            kids,
        });
        self.nodes.len() - 1
    }

    fn atom(&mut self, text: &[u8]) -> usize {
        self.add(Kind::Atom, text, Vec::new())
    }

    fn alt(&mut self, items: Vec<usize>) -> usize {
        self.add(Kind::Alt, b"", items)
    }

    fn group(&mut self, opener: &[u8], alts: Vec<Vec<usize>>) -> usize {
        let alts = alts.into_iter().map(|a| self.alt(a)).collect();
        self.add(Kind::Group { closed: true }, opener, alts)
    }

    fn quant(&mut self, item: usize, q: &[u8]) -> usize {
        self.add(Kind::Quant, q, vec![item])
    }

    /// Parses `p`, losslessly: [`Tree::write`] gives back `p`.
    pub fn parse(p: &[u8]) -> Tree {
        let mut t = Tree { nodes: Vec::new() };
        t.add(Kind::Group { closed: false }, b"", Vec::new());
        let first = t.alt(Vec::new());
        t.nodes[0].kids.push(first);
        // Open groups, innermost last.
        let mut open_groups = vec![0usize];
        let mut i = 0;
        while i < p.len() {
            let top = open_groups.last().copied().unwrap_or(0);
            let alt = t.nodes[top].kids.last().copied().unwrap_or(0);
            let (item, len) = match p[i] {
                b'\\' => (Kind::Atom, escape_len(p, i)),
                b'[' => (Kind::Atom, class_len(p, i)),
                b'(' => match open(p, i) {
                    Open::Atom(n) => (Kind::Atom, n),
                    Open::Group(n) => (Kind::Group { closed: false }, n),
                },
                b')' if open_groups.len() > 1 => {
                    t.nodes[top].kind = Kind::Group { closed: true };
                    open_groups.pop();
                    i += 1;
                    continue;
                }
                b'|' => {
                    let a = t.alt(Vec::new());
                    t.nodes[top].kids.push(a);
                    i += 1;
                    continue;
                }
                _ => match quantifier_len(p, i) {
                    0 => (Kind::Atom, char_len(p, i)),
                    n => (Kind::Quant, n),
                },
            };
            let len = len.clamp(1, p.len() - i);
            let text = &p[i..i + len];
            i += len;
            match item {
                Kind::Quant => match t.nodes[alt].kids.pop() {
                    Some(last) => {
                        let q = t.quant(last, text);
                        t.nodes[alt].kids.push(q);
                    }
                    None => {
                        let a = t.atom(text);
                        t.nodes[alt].kids.push(a);
                    }
                },
                Kind::Group { .. } => {
                    let first = t.alt(Vec::new());
                    let g = t.add(item, text, vec![first]);
                    t.nodes[alt].kids.push(g);
                    open_groups.push(g);
                }
                _ => {
                    let a = t.atom(text);
                    t.nodes[alt].kids.push(a);
                }
            }
        }
        t
    }

    /// Writes the tree as a pattern.
    pub fn write(&self) -> Vec<u8> {
        enum Emit {
            Node(usize),
            Text(usize),
            Bytes(&'static [u8]),
        }
        let mut out = Vec::new();
        let mut stack = vec![Emit::Node(0)];
        while let Some(e) = stack.pop() {
            let n = match e {
                Emit::Bytes(b) => {
                    out.extend_from_slice(b);
                    continue;
                }
                Emit::Text(n) => {
                    out.extend_from_slice(&self.nodes[n].text);
                    continue;
                }
                Emit::Node(n) => n,
            };
            let node = &self.nodes[n];
            match node.kind {
                Kind::Atom => out.extend_from_slice(&node.text),
                Kind::Alt => stack.extend(node.kids.iter().rev().map(|&k| Emit::Node(k))),
                Kind::Quant => {
                    stack.push(Emit::Text(n));
                    stack.extend(node.kids.iter().rev().map(|&k| Emit::Node(k)));
                }
                Kind::Group { closed } => {
                    out.extend_from_slice(&node.text);
                    if closed {
                        stack.push(Emit::Bytes(b")"));
                    }
                    for (x, &k) in node.kids.iter().enumerate().rev() {
                        stack.push(Emit::Node(k));
                        if x > 0 {
                            stack.push(Emit::Bytes(b"|"));
                        }
                    }
                }
            }
        }
        out
    }

    /// The items, alternatives and groups reachable from the root, and the
    /// deepest group nesting.
    fn walk(&self) -> Walk {
        let mut w = Walk::default();
        let mut stack = vec![(0usize, 0usize)];
        while let Some((n, depth)) = stack.pop() {
            let node = &self.nodes[n];
            match node.kind {
                Kind::Atom => {}
                Kind::Alt => {
                    w.alts.push((n, depth));
                    for (index, &k) in node.kids.iter().enumerate() {
                        w.sites.push(Site {
                            alt: n,
                            index,
                            depth,
                        });
                        stack.push((k, depth));
                    }
                }
                Kind::Quant => stack.extend(node.kids.iter().map(|&k| (k, depth))),
                Kind::Group { .. } => {
                    let inner = if n == 0 { 0 } else { depth + 1 };
                    w.groups.push((n, depth));
                    w.depth = w.depth.max(inner);
                    stack.extend(node.kids.iter().map(|&k| (k, inner)));
                }
            }
        }
        w
    }

    /// The deepest group nesting.
    pub fn depth(&self) -> usize {
        self.walk().depth
    }

    /// Whether some group, the whole pattern included, has two or more
    /// alternatives (`|` outside a class or escape).
    pub fn has_alternation(&self) -> bool {
        self.walk()
            .groups
            .iter()
            .any(|&(g, _)| self.nodes[g].kids.len() > 1)
    }

    /// The capturing groups and group names, as far as the openers show.
    fn ctx(&self, utf: bool) -> Ctx {
        let mut ctx = Ctx {
            captures: 0,
            names: Vec::new(),
            utf,
        };
        for (g, _) in self.walk().groups {
            let t = &self.nodes[g].text;
            let name = if let Some(r) = t.strip_prefix(b"(?P<") {
                r.strip_suffix(b">")
            } else if let Some(r) = t.strip_prefix(b"(?<") {
                r.strip_suffix(b">")
            } else if let Some(r) = t.strip_prefix(b"(?'") {
                r.strip_suffix(b"'")
            } else {
                None
            };
            match name {
                Some(n) if !n.is_empty() && n.iter().all(|b| b.is_ascii_alphanumeric()) => {
                    ctx.captures += 1;
                    ctx.names.push(n.to_vec());
                }
                _ if t.as_slice() == b"(" => ctx.captures += 1,
                _ => {}
            }
        }
        ctx
    }

    /// Copies the subtree at `src` of `other` into this tree.
    fn copy_from(&mut self, other: &Tree, src: usize) -> usize {
        let mut order = Vec::new();
        let mut stack = vec![src];
        while let Some(n) = stack.pop() {
            order.push(n);
            stack.extend(other.nodes[n].kids.iter().copied());
        }
        let base = self.nodes.len();
        let mut map = vec![usize::MAX; other.nodes.len()];
        for (x, &n) in order.iter().enumerate() {
            map[n] = base + x;
        }
        for &n in &order {
            let node = &other.nodes[n];
            let kids = node.kids.iter().map(|&k| map[k]).collect();
            self.add(node.kind, &node.text, kids);
        }
        base
    }

    // The generator.

    fn simple(&mut self, rng: &mut Rng, ctx: &Ctx) -> usize {
        let text = match rng.below(10) {
            0..=4 => rng.pick(LITERALS).to_vec(),
            5..=6 => rng.pick(ESCAPES).to_vec(),
            7 if ctx.utf => rng.pick(WIDE).to_vec(),
            7 => rng.pick(ANCHORS).to_vec(),
            _ => class(rng, ctx),
        };
        self.atom(&text)
    }

    fn name(&self, rng: &mut Rng, ctx: &Ctx) -> Vec<u8> {
        match ctx.names.get(rng.below(ctx.names.len())) {
            Some(n) => n.clone(),
            None => b"n0".to_vec(),
        }
    }

    /// A group number to refer to: one that exists when any does.
    fn number(rng: &mut Rng, ctx: &Ctx) -> Vec<u8> {
        (1 + rng.below(ctx.captures.max(1)))
            .to_string()
            .into_bytes()
    }

    /// A group opener, which may be capturing, named or a condition.
    fn opener(&self, rng: &mut Rng, ctx: &mut Ctx) -> Vec<u8> {
        match rng.below(12) {
            0 => {
                let name = format!("n{}", ctx.names.len()).into_bytes();
                let form: &[&[u8]] = match rng.below(3) {
                    0 => &[b"(?<", b">"],
                    1 => &[b"(?'", b"'"],
                    _ => &[b"(?P<", b">"],
                };
                ctx.captures += 1;
                ctx.names.push(name.clone());
                [form[0], &name, form[1]].concat()
            }
            1 if ctx.captures > 0 => {
                let n = Self::number(rng, ctx);
                match rng.below(4) {
                    0 => b"(?(+1)".to_vec(),
                    1 => b"(?(-1)".to_vec(),
                    2 => [&b"(?(R"[..], &n, b")"].concat(),
                    _ => [&b"(?("[..], &n, b")"].concat(),
                }
            }
            2 if !ctx.names.is_empty() => {
                let name = self.name(rng, ctx);
                let form: &[&[u8]] = match rng.below(4) {
                    0 => &[b"(?(<", b">)"],
                    1 => &[b"(?('", b"')"],
                    2 => &[b"(?(R&", b")"],
                    _ => &[b"(?(", b")"],
                };
                [form[0], &name, form[1]].concat()
            }
            1..=2 => rng.pick(CONDITIONS).to_vec(),
            _ => {
                let o = rng.pick(GROUPS);
                if o == b"(" {
                    ctx.captures += 1;
                }
                o.to_vec()
            }
        }
    }

    /// A new node from the grammar; groups only when `room` allows one
    /// more level of nesting.
    fn generate(&mut self, rng: &mut Rng, ctx: &mut Ctx, room: usize) -> usize {
        let text: Vec<u8> = match rng.below(100) {
            0..=17 => rng.pick(LITERALS).to_vec(),
            18..=27 => rng.pick(ESCAPES).to_vec(),
            28..=29 if ctx.utf => rng.pick(WIDE).to_vec(),
            28..=37 => class(rng, ctx),
            38..=42 => property(rng),
            43..=46 => rng.pick(ANCHORS).to_vec(),
            47..=49 => rng.pick(CLASSES).to_vec(),
            50..=63 if room > 0 => {
                let opener = self.opener(rng, ctx);
                let alts = (0..1 + rng.below(2))
                    .map(|_| {
                        (0..1 + rng.below(2))
                            .map(|_| self.simple(rng, ctx))
                            .collect()
                    })
                    .collect();
                return self.group(&opener, alts);
            }
            50..=72 => {
                let item = self.simple(rng, ctx);
                return self.quant(item, rng.pick(QUANTIFIERS));
            }
            73..=77 if ctx.captures > 0 || !ctx.names.is_empty() => self.reference(rng, ctx),
            73..=80 => self.recursion(rng, ctx),
            81..=85 => rng.pick(VERBS).to_vec(),
            86..=88 => rng.pick(CALLOUTS).to_vec(),
            89..=93 => rng.pick(OPTIONS).to_vec(),
            94..=96 => rng.pick(QUOTES).to_vec(),
            _ => rng.pick(LITERALS).to_vec(),
        };
        self.atom(&text)
    }

    fn reference(&self, rng: &mut Rng, ctx: &Ctx) -> Vec<u8> {
        if !ctx.names.is_empty() && (ctx.captures == 0 || rng.percent(40)) {
            let name = self.name(rng, ctx);
            let form: &[&[u8]] = match rng.below(5) {
                0 => &[b"\\k<", b">"],
                1 => &[b"\\k'", b"'"],
                2 => &[b"\\k{", b"}"],
                3 => &[b"\\g{", b"}"],
                _ => &[b"(?P=", b")"],
            };
            return [form[0], &name, form[1]].concat();
        }
        let n = Self::number(rng, ctx);
        let form: &[&[u8]] = match rng.below(5) {
            0 => &[b"\\", b""],
            1 => &[b"\\g", b""],
            2 => &[b"\\g{", b"}"],
            3 => return b"\\g{-1}".to_vec(),
            _ => return b"\\g-1".to_vec(),
        };
        [form[0], &n, form[1]].concat()
    }

    fn recursion(&self, rng: &mut Rng, ctx: &Ctx) -> Vec<u8> {
        if !ctx.names.is_empty() && rng.percent(30) {
            let name = self.name(rng, ctx);
            let form: &[&[u8]] = match rng.below(3) {
                0 => &[b"(?&", b")"],
                1 => &[b"(?P>", b")"],
                _ => &[b"\\g<", b">"],
            };
            return [form[0], &name, form[1]].concat();
        }
        if ctx.captures == 0 {
            return if rng.percent(50) { b"(?R)" } else { b"(?0)" }.to_vec();
        }
        let n = Self::number(rng, ctx);
        match rng.below(6) {
            0 => b"(?R)".to_vec(),
            1 => b"(?-1)".to_vec(),
            2 => b"(?+1)".to_vec(),
            3 => [&b"\\g<"[..], &n, b">"].concat(),
            4 => [&b"\\g'"[..], &n, b"'"].concat(),
            _ => [&b"(?"[..], &n, b")"].concat(),
        }
    }

    // The mutations. Each returns false when it found nothing to change.

    fn insert(&mut self, rng: &mut Rng, ctx: &mut Ctx, w: &Walk) -> bool {
        let Some(&(alt, depth)) = w.alts.get(rng.below(w.alts.len())) else {
            return false;
        };
        let at = rng.below(self.nodes[alt].kids.len() + 1);
        let n = self.generate(rng, ctx, MAX_DEPTH.saturating_sub(depth));
        self.nodes[alt].kids.insert(at, n);
        true
    }

    fn delete(&mut self, rng: &mut Rng, w: &Walk) -> bool {
        if rng.percent(15) {
            // A whole alternative, when its group has another.
            let multi: Vec<usize> = w
                .groups
                .iter()
                .map(|&(g, _)| g)
                .filter(|&g| self.nodes[g].kids.len() > 1)
                .collect();
            if let Some(&g) = multi.get(rng.below(multi.len())) {
                let x = rng.below(self.nodes[g].kids.len());
                self.nodes[g].kids.remove(x);
                return true;
            }
        }
        let Some(&s) = w.sites.get(rng.below(w.sites.len())) else {
            return false;
        };
        self.nodes[s.alt].kids.remove(s.index);
        true
    }

    fn replace(&mut self, rng: &mut Rng, ctx: &mut Ctx, w: &Walk) -> bool {
        let Some(&s) = w.sites.get(rng.below(w.sites.len())) else {
            return false;
        };
        let n = self.generate(rng, ctx, MAX_DEPTH.saturating_sub(s.depth));
        self.nodes[s.alt].kids[s.index] = n;
        true
    }

    /// Whether a quantifier may follow `n` directly.
    fn repeatable(&self, n: usize) -> bool {
        let node = &self.nodes[n];
        match node.kind {
            Kind::Group { .. } => true,
            Kind::Atom => {
                let t = &node.text;
                !t.starts_with(b"(")
                    && !matches!(t.as_slice(), b"^" | b"$")
                    && !(t.len() == 2
                        && t[0] == b'\\'
                        && matches!(t[1], b'b' | b'B' | b'A' | b'z' | b'Z' | b'G' | b'K' | b'E'))
            }
            _ => false,
        }
    }

    fn wrap(&mut self, rng: &mut Rng, ctx: &mut Ctx, w: &Walk) -> bool {
        let Some(&s) = w.sites.get(rng.below(w.sites.len())) else {
            return false;
        };
        let len = self.nodes[s.alt].kids.len();
        let run = if rng.percent(75) {
            1
        } else {
            1 + rng.below((len - s.index).min(3))
        };
        let items: Vec<usize> = self.nodes[s.alt]
            .kids
            .drain(s.index..s.index + run)
            .collect();
        let wrapped = if rng.percent(55) {
            let opener = self.opener(rng, ctx);
            let mut alts = vec![items];
            if rng.percent(20) {
                alts.push(vec![self.simple(rng, ctx)]);
            }
            self.group(&opener, alts)
        } else {
            let item = match items.as_slice() {
                &[one] if self.repeatable(one) => one,
                _ => self.group(b"(?:", vec![items]),
            };
            self.quant(item, rng.pick(QUANTIFIERS))
        };
        self.nodes[s.alt].kids.insert(s.index, wrapped);
        true
    }

    fn class_item(&mut self, rng: &mut Rng, ctx: &mut Ctx, w: &Walk) -> bool {
        let classes: Vec<usize> = w
            .sites
            .iter()
            .map(|s| self.nodes[s.alt].kids[s.index])
            .filter(|&n| {
                let t = &self.nodes[n].text;
                self.nodes[n].kind == Kind::Atom
                    && t.len() >= 3
                    && t.starts_with(b"[")
                    && t.ends_with(b"]")
            })
            .collect();
        let Some(&n) = classes.get(rng.below(classes.len())) else {
            return self.insert(rng, ctx, w);
        };
        let text = std::mem::take(&mut self.nodes[n].text);
        self.nodes[n].text = mutate_class(&text, rng, ctx);
        true
    }

    fn alternative(&mut self, rng: &mut Rng, ctx: &mut Ctx, w: &Walk) -> bool {
        let Some(&(g, depth)) = w.groups.get(rng.below(w.groups.len())) else {
            return false;
        };
        let room = MAX_DEPTH.saturating_sub(depth + usize::from(g != 0));
        let item = self.generate(rng, ctx, room);
        let alt = self.alt(vec![item]);
        let at = rng.below(self.nodes[g].kids.len() + 1);
        self.nodes[g].kids.insert(at, alt);
        true
    }

    fn start_item(&mut self, rng: &mut Rng) -> bool {
        let Some(&first) = self.nodes[0].kids.first() else {
            return false;
        };
        let a = self.atom(rng.pick(START));
        self.nodes[first].kids.insert(0, a);
        true
    }

    /// Puts `n` (already in the arena) in at a random place: a new item of
    /// an alternative, or in place of an item.
    fn place(&mut self, rng: &mut Rng, w: &Walk, n: usize) -> bool {
        if rng.percent(50)
            && let Some(&s) = w.sites.get(rng.below(w.sites.len()))
        {
            self.nodes[s.alt].kids[s.index] = n;
            return true;
        }
        let Some(&(alt, _)) = w.alts.get(rng.below(w.alts.len())) else {
            return false;
        };
        let at = rng.below(self.nodes[alt].kids.len() + 1);
        self.nodes[alt].kids.insert(at, n);
        true
    }

    fn copy(&mut self, rng: &mut Rng, w: &Walk) -> bool {
        let Some(&s) = w.sites.get(rng.below(w.sites.len())) else {
            return false;
        };
        let src = self.nodes[s.alt].kids[s.index];
        let snapshot = self.clone();
        let n = self.copy_from(&snapshot, src);
        self.place(rng, w, n)
    }

    /// One structural mutation.
    fn mutate_once(&mut self, rng: &mut Rng, ctx: &mut Ctx) -> bool {
        let w = self.walk();
        match rng.below(100) {
            0..=24 => self.insert(rng, ctx, &w),
            25..=39 => self.delete(rng, &w),
            40..=54 => self.replace(rng, ctx, &w),
            55..=74 => self.wrap(rng, ctx, &w),
            75..=84 => self.class_item(rng, ctx, &w),
            85..=89 => self.alternative(rng, ctx, &w),
            90..=91 => self.start_item(rng),
            _ => self.copy(rng, &w),
        }
    }
}

/// A class built from 1 to 3 items, sometimes negated.
fn class(rng: &mut Rng, ctx: &Ctx) -> Vec<u8> {
    let mut out = b"[".to_vec();
    if rng.percent(20) {
        out.push(b'^');
    }
    for _ in 0..1 + rng.below(3) {
        out.extend_from_slice(&class_entry(rng, ctx));
    }
    out.push(b']');
    out
}

/// One class item from the tables.
fn class_entry(rng: &mut Rng, ctx: &Ctx) -> Vec<u8> {
    match rng.below(10) {
        0..=5 => rng.pick(CLASS_ITEMS).to_vec(),
        6..=7 => [&b"[:"[..], rng.pick(POSIX), b":]"].concat(),
        8 if ctx.utf => rng.pick(WIDE).to_vec(),
        _ => property(rng),
    }
}

/// `\p{..}`, `\P{..}` or a one-letter `\pL`.
fn property(rng: &mut Rng) -> Vec<u8> {
    let p: &[u8] = if rng.percent(25) { b"\\P" } else { b"\\p" };
    if rng.percent(15) {
        let letter = b"LNPSZCM"[rng.below(7)];
        return [p, &[letter]].concat();
    }
    [p, b"{", rng.pick(PROPERTIES), b"}"].concat()
}

/// The items of a class body (between `[`, its `^` and `]`): escapes,
/// POSIX names, ranges and characters.
fn class_items(body: &[u8]) -> Vec<&[u8]> {
    let one = |i: usize| -> usize {
        match body[i] {
            b'\\' => escape_len(body, i),
            b'[' if matches!(body.get(i + 1), Some(b':' | b'.' | b'=')) => {
                let close = [body[i + 1], b']'];
                body.get(i + 2..)
                    .and_then(|s| s.windows(2).position(|w| w == close))
                    .map_or(1, |k| k + 4)
            }
            _ => char_len(body, i),
        }
    };
    let mut items = Vec::new();
    let mut i = 0;
    while i < body.len() {
        let mut end = (i + one(i)).min(body.len());
        if body.get(end) == Some(&b'-') && end + 1 < body.len() {
            end = (end + 1 + one(end + 1)).min(body.len());
        }
        items.push(&body[i..end]);
        i = end;
    }
    items
}

/// Swaps, adds or drops one item of `class` (`[...]`), or flips its
/// negation.
fn mutate_class(class: &[u8], rng: &mut Rng, ctx: &Ctx) -> Vec<u8> {
    let inner = &class[1..class.len() - 1];
    let (mut negated, body) = match inner.strip_prefix(b"^") {
        Some(b) => (true, b),
        None => (false, inner),
    };
    let mut items: Vec<Vec<u8>> = class_items(body).into_iter().map(<[u8]>::to_vec).collect();
    let at = rng.below(items.len());
    match rng.below(10) {
        0..=3 if !items.is_empty() => items[at] = class_entry(rng, ctx),
        4..=5 if items.len() > 1 => {
            items.remove(at);
        }
        6 => negated = !negated,
        _ => items.insert(rng.below(items.len() + 1), class_entry(rng, ctx)),
    }
    let mut out = b"[".to_vec();
    if negated {
        out.push(b'^');
    }
    for (x, item) in items.iter().enumerate() {
        // A literal `]` keeps its meaning only first.
        if x > 0 && item.as_slice() == b"]" {
            out.extend_from_slice(b"\\]");
        } else {
            out.extend_from_slice(item);
        }
    }
    out.push(b']');
    out
}

/// What [`mutate`] wants done with an input.
#[derive(Debug, PartialEq, Eq)]
pub enum Plan {
    /// Leave the whole input to libFuzzer's byte mutator.
    Bytes,
    /// Byte-mutate only the subject, which starts at this index.
    Subject(usize),
    /// Use this input, the pattern mutated through the grammar.
    Input(Vec<u8>),
}

/// The input with `pattern` in place of the old one: the same header but
/// for the pattern length, and the same subject. `None` when it would be
/// longer than `max` or nest groups deeper than [`MAX_DEPTH`].
fn assemble(header: &[u8], pattern: &[u8], subject: &[u8], max: usize) -> Option<Vec<u8>> {
    let plen = u16::try_from(pattern.len()).ok()?;
    let len = HEADER_LEN
        .checked_add(pattern.len())?
        .checked_add(subject.len())?;
    if len > max.min(MAX_LEN) || Tree::parse(pattern).depth() > MAX_DEPTH {
        return None;
    }
    let mut out = Vec::with_capacity(len);
    out.extend_from_slice(&header[..PLEN_AT]);
    out.extend_from_slice(&plen.to_le_bytes());
    out.extend_from_slice(pattern);
    out.extend_from_slice(subject);
    Some(out)
}

fn utf(header: &[u8]) -> bool {
    let b = [header[0], header[1], header[2], header[3]];
    u32::from_le_bytes(b) & UTF != 0
}

/// One to three structural mutations of the pattern of `data`, giving an
/// input of at most `max` bytes; `None` when none fits or the input has no
/// header or nests too deep already.
pub fn mutate_pattern(data: &[u8], max: usize, rng: &mut Rng) -> Option<Vec<u8>> {
    let (header, pattern, subject) = split_input(data)?;
    let tree = Tree::parse(pattern);
    if tree.depth() > MAX_DEPTH {
        return None;
    }
    for _ in 0..ATTEMPTS {
        let mut t = tree.clone();
        let mut ctx = t.ctx(utf(header));
        let steps = match rng.below(10) {
            0..=6 => 1,
            7..=8 => 2,
            _ => 3,
        };
        let mut changed = false;
        for _ in 0..steps {
            changed |= t.mutate_once(rng, &mut ctx);
        }
        let new = t.write();
        if !changed || new == pattern {
            continue;
        }
        if let Some(out) = assemble(header, &new, subject, max) {
            return Some(out);
        }
    }
    None
}

/// The mutator: what to do with the first `data.len()` bytes of an input,
/// growing to at most `max`. Deterministic in `seed`.
pub fn mutate(data: &[u8], max: usize, seed: u32) -> Plan {
    let mut rng = Rng::new(u64::from(seed));
    let roll = rng.next() % 100;
    if roll < BYTES_PERCENT {
        return Plan::Bytes;
    }
    if roll < BYTES_PERCENT + SUBJECT_PERCENT {
        return match split_input(data) {
            Some((h, p, s)) if !s.is_empty() && data.len() < max => {
                Plan::Subject(h.len() + p.len())
            }
            _ => Plan::Bytes,
        };
    }
    mutate_pattern(data, max, &mut rng).map_or(Plan::Bytes, Plan::Input)
}

/// Crossover: the first input with a node of the second's pattern spliced
/// into its pattern, at most `max` bytes. When no node can be spliced, the
/// first input's header and pattern with the second's subject; `None` when
/// that does not fit either.
pub fn crossover(a: &[u8], b: &[u8], max: usize, seed: u32) -> Option<Vec<u8>> {
    let mut rng = Rng::new(u64::from(seed));
    let (header, pattern, subject) = split_input(a)?;
    let (_, other, other_subject) = split_input(b)?;
    let tree = Tree::parse(pattern);
    let donor = Tree::parse(other);
    let from = donor.walk();
    if tree.depth() <= MAX_DEPTH && !from.sites.is_empty() {
        for _ in 0..ATTEMPTS {
            let mut t = tree.clone();
            let s = from.sites[rng.below(from.sites.len())];
            let n = t.copy_from(&donor, donor.nodes[s.alt].kids[s.index]);
            let w = t.walk();
            if t.place(&mut rng, &w, n)
                && let Some(out) = assemble(header, &t.write(), subject, max)
            {
                return Some(out);
            }
        }
    }
    assemble(header, pattern, other_subject, max)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Input;
    use cg_pcre2::{Regex, codes};

    /// Every seed's pattern, and some odd ones, written back unchanged.
    #[test]
    fn parse_is_lossless() {
        let odd: &[&[u8]] = &[
            b"",
            b")",
            b"(((",
            b"a|b|",
            b"[",
            b"[]",
            b"[^]a-]",
            b"\\",
            b"\\Qab",
            b"(?C\"a\"\")\")b",
            b"(?[ [a] ])",
            b"(?(?=a)b|c)",
            b"a{1,2}+{3}*",
            b"{2}",
            b"(*:A)(*pla:x)",
            b"\xff\xc3(",
            b"x{,3}{ 2 , }",
        ];
        for p in odd {
            assert_eq!(
                Tree::parse(p).write(),
                *p,
                "{:?}",
                String::from_utf8_lossy(p)
            );
        }
        for s in crate::seed::all() {
            let (_, p, _) = split_input(&s).unwrap();
            assert_eq!(
                Tree::parse(p).write(),
                p,
                "{:?}",
                String::from_utf8_lossy(p)
            );
        }
    }

    fn header_ok(before: &[u8], after: &[u8]) -> bool {
        let (hb, _, sb) = split_input(before).unwrap();
        let Some((ha, pa, sa)) = split_input(after) else {
            return false;
        };
        let plen = usize::from(u16::from_le_bytes([ha[PLEN_AT], ha[PLEN_AT + 1]]));
        ha[..PLEN_AT] == hb[..PLEN_AT] && plen == pa.len() && sa == sb
    }

    /// 10,000 grammar mutations of the seeds: within `MAX_LEN`, the header
    /// layout kept, at least half compile, and none nests deeper than
    /// `parens_nest_limit` unless the compiler says error 119.
    #[test]
    fn mutations_keep_the_input_valid() {
        let seeds = crate::seed::all();
        let mut rng = Rng::new(1);
        let (mut done, mut compiled, mut tries) = (0usize, 0usize, 0usize);
        while done < 10_000 {
            tries += 1;
            assert!(tries < 100_000, "only {done} mutations in {tries} tries");
            let seed = &seeds[rng.below(seeds.len())];
            let Some(out) = mutate_pattern(seed, MAX_LEN, &mut rng) else {
                continue;
            };
            done += 1;
            assert!(out.len() <= MAX_LEN);
            assert!(header_ok(seed, &out), "header changed: {out:?}");
            let input = Input::decode(&out).unwrap();
            let got = Regex::new(input.pattern, &input.compile);
            if got.is_ok() {
                compiled += 1;
            }
            let depth = Tree::parse(input.pattern).depth();
            assert!(depth <= MAX_DEPTH, "nests {depth} deep");
            if depth > MAX_DEPTH {
                assert_eq!(
                    got.err().map(|e| e.code),
                    Some(codes::ERROR_PARENTHESES_NEST_TOO_DEEP)
                );
            }
        }
        println!("{compiled} of {done} compile, {tries} tries");
        assert!(compiled * 2 >= done, "{compiled} of {done} compile");
    }

    #[test]
    fn mutation_is_deterministic() {
        let seed = crate::encode(0, 0, b"a(b|c)*[d-f]\\d+$", b"xabcd1").unwrap();
        for s in 0..200 {
            assert_eq!(
                mutate(&seed, MAX_LEN, s),
                mutate(&seed, MAX_LEN, s),
                "seed {s}"
            );
        }
    }

    /// The plans mix: bytes, subject only, and grammar mutations.
    #[test]
    fn plans_mix() {
        let seed = crate::encode(0, 0, b"a(b|c)*", b"xabc").unwrap();
        let (mut bytes, mut subject, mut grammar) = (0, 0, 0);
        for s in 0..1000 {
            match mutate(&seed, MAX_LEN, s) {
                Plan::Bytes => bytes += 1,
                Plan::Subject(at) => {
                    assert_eq!(at, HEADER_LEN + 7);
                    subject += 1;
                }
                Plan::Input(out) => {
                    assert!(header_ok(&seed, &out));
                    grammar += 1;
                }
            }
        }
        assert!(
            bytes > 100 && subject > 50 && grammar > 600,
            "{bytes} {subject} {grammar}"
        );
    }

    // Negative: a pattern at the nesting limit is never nested deeper, and
    // one past it is left to the byte mutator.
    #[test]
    fn nesting_stays_within_the_limit() {
        let deep = |n: usize| {
            let p = [b"(".repeat(n), b"a".to_vec(), b")".repeat(n)].concat();
            crate::encode(0, 0, &p, b"a").unwrap()
        };
        let at_limit = deep(MAX_DEPTH);
        let mut rng = Rng::new(7);
        for _ in 0..2000 {
            if let Some(out) = mutate_pattern(&at_limit, MAX_LEN, &mut rng) {
                let input = Input::decode(&out).unwrap();
                assert!(Tree::parse(input.pattern).depth() <= MAX_DEPTH);
            }
        }
        assert_eq!(
            mutate_pattern(&deep(MAX_DEPTH + 1), MAX_LEN, &mut rng),
            None
        );
        // The compiler agrees about where the limit is.
        let input_ok = deep(MAX_DEPTH);
        let i = Input::decode(&input_ok).unwrap();
        assert!(Regex::new(i.pattern, &i.compile).is_ok());
        let past = deep(MAX_DEPTH + 1);
        let i = Input::decode(&past).unwrap();
        assert_eq!(
            Regex::new(i.pattern, &i.compile).unwrap_err().code,
            codes::ERROR_PARENTHESES_NEST_TOO_DEEP
        );
    }

    // Negative: nothing grows past the size given.
    #[test]
    fn mutations_respect_max() {
        let seed = crate::encode(0, 0, b"(a|b)+c", b"abc").unwrap();
        let mut rng = Rng::new(3);
        for _ in 0..2000 {
            if let Some(out) = mutate_pattern(&seed, seed.len() + 4, &mut rng) {
                assert!(out.len() <= seed.len() + 4);
            }
        }
        assert_eq!(
            mutate_pattern(&seed[..HEADER_LEN - 1], MAX_LEN, &mut rng),
            None
        );
    }

    #[test]
    fn crossover_splices_a_node() {
        let a = crate::encode(0, 0, b"ab", b"xyz").unwrap();
        let b = crate::encode(0, 0, b"(?<n0>q+)", b"qq").unwrap();
        let mut spliced = 0;
        for s in 0..200 {
            let out = crossover(&a, &b, MAX_LEN, s).unwrap();
            let (h, p, sub) = split_input(&out).unwrap();
            assert_eq!(h[..PLEN_AT], a[..PLEN_AT]);
            if sub == b"xyz" {
                assert!(p.windows(2).any(|w| w == b"q+") || p.contains(&b'q'));
                spliced += 1;
            }
        }
        assert!(spliced > 150, "{spliced}");
        // No header: nothing to do.
        assert_eq!(crossover(b"short", &b, MAX_LEN, 0), None);
    }

    #[test]
    fn alternation_is_seen_outside_classes_only() {
        for p in [&b"a|b"[..], b"x(?:a|b)", b"(?(1)a|b)", b"((a)|)"] {
            assert!(Tree::parse(p).has_alternation(), "{p:?}");
        }
        for p in [&b"ab"[..], b"[a|b]", br"a\|b", b"(a)(b)", b"\\Qa|b\\E"] {
            assert!(!Tree::parse(p).has_alternation(), "{p:?}");
        }
    }

    #[test]
    fn class_items_split() {
        let items = class_items(b"a-z\\d[:alpha:]\\x{41}-\\x{5a}.-");
        assert_eq!(
            items,
            [
                &b"a-z"[..],
                b"\\d",
                b"[:alpha:]",
                b"\\x{41}-\\x{5a}",
                b".",
                b"-"
            ]
        );
    }
}
