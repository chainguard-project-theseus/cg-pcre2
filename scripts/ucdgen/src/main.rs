//! Generates the Unicode tables of cg-pcre2-unicode (design 4.6) from the
//! pinned UCD 17.0.0 files:
//!
//! ```text
//! crates/cg-pcre2-unicode/src/props_tables.rs   per-code-point records
//! crates/cg-pcre2-unicode/src/names.rs          the \p{...} name table
//! crates/cg-pcre2-unicode/src/case_tables.rs    the case data (case.rs here)
//! ```
//!
//! Run it from the repository root:
//!
//! ```text
//! cargo run --release --manifest-path scripts/ucdgen/Cargo.toml -- --ucd DIR
//! ```
//!
//! `DIR` holds the UCD files, each checked against the SHA-256 pinned
//! below. The tool reads nothing from the network; when a file is missing
//! or differs it prints the URL to fetch it from. `--check` compares the
//! output with the checked-in files instead of writing them.
//! `--check-upstream DIR` also decodes the tables of a PCRE2 10.49 source
//! tree and fails unless every code point's properties and every property
//! name agree with ours.
//!
//! The derivation follows upstream's maint/GenerateCommon.py,
//! GenerateUcd.py and GenerateUcpTables.py at pcre2-10.49, so the enum
//! values equal PCRE2's ucp_* values: script order (scripts used in
//! Script_Extensions first, then Unknown, then the rest), the Boolean
//! property list (PropList.txt, DerivedCoreProperties.txt and
//! emoji-data.txt minus Other_* and Hyphen, plus ASCII and Bidi_Mirrored;
//! InCB counts as one Boolean), the grapheme break values with
//! Extended_Pictographic folded in, and the name table (lowercased,
//! underscores removed, plus the specials Any, L&, LC, Xan, Xps, Xsp, Xuc,
//! Xwd).
//!
//! Alongside the data it emits what the Verus proofs need to read it
//! (verus/README.md): each table is an `exec static` whose `ensures` ties
//! it to an opaque `const` holding the entries, so that specifications can
//! name them (the case tables' `CASELESS_SETS`, whose entries are slices,
//! is tied set by set to an opaque `spec fn` instead); `from_u8` and
//! `group` carry their match as a `spec fn`; and
//! `lemma_stage1_blocks` proves, by evaluating the table, that every
//! `STAGE1` entry names a whole block of `STAGE2`. Ordinary builds erase
//! the proofs and compile the same statics.

#![forbid(unsafe_code)]

mod case;
mod sha256;
mod upstream;

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const UCD_VERSION: &str = "17.0.0";
const BASE: &str = "https://www.unicode.org/Public/17.0.0/ucd/";

/// File name, path under `BASE`, SHA-256.
const UCD_FILES: [(&str, &str, &str); 13] = [
    (
        "BidiMirroring.txt",
        "BidiMirroring.txt",
        "a2f16fb873ab4fcdf3221cb1a8a85a134ddd6ed03603181823ff5206af3741ce",
    ),
    (
        "CaseFolding.txt",
        "CaseFolding.txt",
        "ff8d8fefbf123574205085d6714c36149eb946d717a0c585c27f0f4ef58c4183",
    ),
    (
        "DerivedBidiClass.txt",
        "extracted/DerivedBidiClass.txt",
        "4867b4b7f0731ed1bfcd34cc6251211ff1542541fce0734b6fbda139ee80b3a4",
    ),
    (
        "DerivedCoreProperties.txt",
        "DerivedCoreProperties.txt",
        "24c7fed1195c482faaefd5c1e7eb821c5ee1fb6de07ecdbaa64b56a99da22c08",
    ),
    (
        "DerivedGeneralCategory.txt",
        "extracted/DerivedGeneralCategory.txt",
        "d62e5bab70ca74f099343f71224fa051cb1fdd61a1ab45c0488c44cfc0b6102e",
    ),
    (
        "emoji-data.txt",
        "emoji/emoji-data.txt",
        "2cb2bb9455cda83e8481541ecf5b6dfda66a3bb89efa3fa7c5297eccf607b72b",
    ),
    (
        "GraphemeBreakProperty.txt",
        "auxiliary/GraphemeBreakProperty.txt",
        "d6b51d1d2ae5c33b451b7ed994b48f1f4dc62b2272a5831e7fd418514a6bae89",
    ),
    (
        "PropertyAliases.txt",
        "PropertyAliases.txt",
        "4441f573caf952ffece1d7c892e7715bd7136dfc26f96eb6f268bf1e474715fb",
    ),
    (
        "PropertyValueAliases.txt",
        "PropertyValueAliases.txt",
        "64e9a5f76f7a1e8b5a47d6a1f9a26522a251208f5276bdfa1559dac7cf2e827a",
    ),
    (
        "PropList.txt",
        "PropList.txt",
        "130dcddcaadaf071008bdfce1e7743e04fdfbc910886f017d9f9ac931d8c64dd",
    ),
    (
        "ScriptExtensions.txt",
        "ScriptExtensions.txt",
        "ec2107e58825a1586acee8e0911ce18260394ac8b87e535ca325f1ccbeb06bc6",
    ),
    (
        "Scripts.txt",
        "Scripts.txt",
        "9f5e50d3abaee7d6ce09480f325c706f485ae3240912527e651954d2d6b035bf",
    ),
    (
        "UnicodeData.txt",
        "UnicodeData.txt",
        "2e1efc1dcb59c575eedf5ccae60f95229f706ee6d031835247d843c11d96470c",
    ),
];

const MAX_UNICODE: usize = 0x11_0000;
const OUT_TABLES: &str = "crates/cg-pcre2-unicode/src/props_tables.rs";
const OUT_NAMES: &str = "crates/cg-pcre2-unicode/src/names.rs";
const OUT_CASE: &str = "crates/cg-pcre2-unicode/src/case_tables.rs";

// Fixed lists, as in upstream's GenerateCommon.py (order = ucp_* value).

const BIDI_CLASSES: [(&str, &str); 23] = [
    ("AL", "Arabic_Letter"),
    ("AN", "Arabic_Number"),
    ("B", "Paragraph_Separator"),
    ("BN", "Boundary_Neutral"),
    ("CS", "Common_Separator"),
    ("EN", "European_Number"),
    ("ES", "European_Separator"),
    ("ET", "European_Terminator"),
    ("FSI", "First_Strong_Isolate"),
    ("L", "Left_To_Right"),
    ("LRE", "Left_To_Right_Embedding"),
    ("LRI", "Left_To_Right_Isolate"),
    ("LRO", "Left_To_Right_Override"),
    ("NSM", "Nonspacing_Mark"),
    ("ON", "Other_Neutral"),
    ("PDF", "Pop_Directional_Format"),
    ("PDI", "Pop_Directional_Isolate"),
    ("R", "Right_To_Left"),
    ("RLE", "Right_To_Left_Embedding"),
    ("RLI", "Right_To_Left_Isolate"),
    ("RLO", "Right_To_Left_Override"),
    ("S", "Segment_Separator"),
    ("WS", "White_Space"),
];

const CATEGORIES: [(&str, &str); 30] = [
    ("Cc", "Control"),
    ("Cf", "Format"),
    ("Cn", "Unassigned"),
    ("Co", "Private use"),
    ("Cs", "Surrogate"),
    ("Ll", "Lower case letter"),
    ("Lm", "Modifier letter"),
    ("Lo", "Other letter"),
    ("Lt", "Title case letter"),
    ("Lu", "Upper case letter"),
    ("Mc", "Spacing mark"),
    ("Me", "Enclosing mark"),
    ("Mn", "Non-spacing mark"),
    ("Nd", "Decimal number"),
    ("Nl", "Letter number"),
    ("No", "Other number"),
    ("Pc", "Connector punctuation"),
    ("Pd", "Dash punctuation"),
    ("Pe", "Close punctuation"),
    ("Pf", "Final punctuation"),
    ("Pi", "Initial punctuation"),
    ("Po", "Other punctuation"),
    ("Ps", "Open punctuation"),
    ("Sc", "Currency symbol"),
    ("Sk", "Modifier symbol"),
    ("Sm", "Mathematical symbol"),
    ("So", "Other symbol"),
    ("Zl", "Line separator"),
    ("Zp", "Paragraph separator"),
    ("Zs", "Space separator"),
];

const GROUPS: [(&str, &str); 7] = [
    ("C", "Other"),
    ("L", "Letter"),
    ("M", "Mark"),
    ("N", "Number"),
    ("P", "Punctuation"),
    ("S", "Symbol"),
    ("Z", "Separator"),
];

/// (UCD value, Rust variant, doc)
const BREAKS: [(&str, &str, &str); 15] = [
    ("CR", "Cr", "Carriage return"),
    ("LF", "Lf", "Line feed"),
    ("Control", "Control", "Control"),
    ("Extend", "Extend", "Extend"),
    ("Prepend", "Prepend", "Prepend"),
    ("SpacingMark", "SpacingMark", "Spacing mark"),
    ("L", "L", "Hangul syllable type L"),
    ("V", "V", "Hangul syllable type V"),
    ("T", "T", "Hangul syllable type T"),
    ("LV", "Lv", "Hangul syllable type LV"),
    ("LVT", "Lvt", "Hangul syllable type LVT"),
    (
        "Regional_Indicator",
        "RegionalIndicator",
        "Regional indicator",
    ),
    ("Other", "Other", "Any other character"),
    ("ZWJ", "Zwj", "Zero width joiner"),
    (
        "Extended_Pictographic",
        "ExtendedPictographic",
        "Extended_Pictographic (from emoji-data.txt, otherwise Other)",
    ),
];

const BOOL_FILES: [&str; 3] = [
    "PropList.txt",
    "DerivedCoreProperties.txt",
    "emoji-data.txt",
];
const BOOL_EXTRAS: [&str; 2] = ["ASCII", "Bidi_Mirrored"];

type Result<T> = std::result::Result<T, String>;

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("ucdgen: {e}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<()> {
    let mut ucd = None;
    let mut root = PathBuf::from(".");
    let mut check = false;
    let mut upstream = None;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--ucd" => ucd = Some(PathBuf::from(args.next().ok_or("--ucd needs a directory")?)),
            "--root" => root = PathBuf::from(args.next().ok_or("--root needs a directory")?),
            "--check" => check = true,
            "--check-upstream" => {
                upstream = Some(PathBuf::from(
                    args.next().ok_or("--check-upstream needs a directory")?,
                ));
            }
            _ => {
                return Err(format!(
                    "unknown argument {a:?} (--ucd DIR [--root DIR] [--check] [--check-upstream DIR])"
                ));
            }
        }
    }
    let ucd = Ucd::open(&ucd.ok_or("--ucd DIR is required")?)?;
    let d = build(&ucd)?;
    let names = name_table(&d)?;
    if let Some(tree) = upstream {
        upstream::check(&d, &names, &tree)?;
    }
    let cases = case::build(&ucd)?;
    let outputs = [
        (OUT_TABLES, gen_tables(&d)),
        (OUT_NAMES, gen_names(&names)),
        (OUT_CASE, case::gen_tables(&cases)),
    ];
    let mut stale = Vec::new();
    for (path, text) in &outputs {
        let path = root.join(path);
        if check {
            let have = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            if have != text.as_bytes() {
                stale.push(path.display().to_string());
            }
        } else {
            std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
            eprintln!("wrote {}", path.display());
        }
    }
    if !stale.is_empty() {
        return Err(format!("out of date: {}", stale.join(", ")));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Input

/// The pinned UCD files, read and checked.
struct Ucd {
    files: HashMap<&'static str, String>,
}

impl Ucd {
    fn open(dir: &Path) -> Result<Self> {
        let mut files = HashMap::new();
        for (name, path, sha) in UCD_FILES {
            let file = dir.join(name);
            let fetch = format!("fetch it from {BASE}{path}");
            let data =
                std::fs::read(&file).map_err(|e| format!("{}: {e}; {fetch}", file.display()))?;
            let got = sha256::hex(&data);
            if got != sha {
                return Err(format!(
                    "{}: SHA-256 {got}, want {sha}; {fetch}",
                    file.display()
                ));
            }
            let text = String::from_utf8(data).map_err(|e| format!("{}: {e}", file.display()))?;
            files.insert(name, text);
        }
        Ok(Self { files })
    }

    /// The file's lines (Python's `str.splitlines`).
    fn lines(&self, name: &str) -> impl Iterator<Item = &str> {
        splitlines(&self.files[name])
    }
}

/// Python's `str.splitlines()`: every Unicode line boundary ends a line,
/// `\r\n` counts once, and a final boundary adds no empty line.
fn splitlines(s: &str) -> impl Iterator<Item = &str> {
    let mut rest = s;
    std::iter::from_fn(move || {
        if rest.is_empty() {
            return None;
        }
        let Some((i, c)) = rest.char_indices().find(|&(_, c)| {
            matches!(
                c,
                '\n' | '\r'
                    | '\x0b'
                    | '\x0c'
                    | '\x1c'
                    | '\x1d'
                    | '\x1e'
                    | '\u{85}'
                    | '\u{2028}'
                    | '\u{2029}'
            )
        }) else {
            let line = rest;
            rest = "";
            return Some(line);
        };
        let line = &rest[..i];
        let mut next = i + c.len_utf8();
        if c == '\r' && rest[next..].starts_with('\n') {
            next += 1;
        }
        rest = &rest[next..];
        Some(line)
    })
}

/// `re.sub(r"#.*", "", line)`.
fn strip_comment(line: &str) -> &str {
    line.find('#').map_or(line, |i| &line[..i])
}

/// `[s.strip() for s in line.split(";")]`.
fn fields(line: &str) -> Vec<&str> {
    line.split(';').map(str::trim).collect()
}

/// `code_range()`: `XXXX` or `XXXX..YYYY`, hex.
fn code_range(field: &str) -> Result<std::ops::RangeInclusive<usize>> {
    let bad = || format!("bad code point range {field:?}");
    let hex = |s: &str| {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(bad());
        }
        usize::from_str_radix(s, 16).map_err(|_| bad())
    };
    match field.split_once("..") {
        Some((a, b)) => Ok(hex(a)?..=hex(b)?),
        None => {
            let a = hex(field)?;
            Ok(a..=a)
        }
    }
}

/// Upstream's `read_table()`: one value per code point, later lines win.
/// DerivedBidiClass.txt's `# @missing:` lines count as data.
fn read_table<T: Clone>(
    ucd: &Ucd,
    name: &str,
    mut get_value: impl FnMut(&[&str]) -> Result<T>,
    default: T,
) -> Result<Vec<T>> {
    let mut table = vec![default; MAX_UNICODE];
    for line in ucd.lines(name) {
        let line = if name == "DerivedBidiClass.txt" {
            line.replace("# @missing: ", "")
        } else {
            line.to_string()
        };
        let data = fields(strip_comment(&line));
        if data.len() <= 1 {
            continue;
        }
        let value = get_value(&data)?;
        for c in code_range(data[0])? {
            *table
                .get_mut(c)
                .ok_or_else(|| format!("{name}: U+{c:X} out of range"))? = value.clone();
        }
    }
    Ok(table)
}

fn index_of(list: &[&str], v: &str) -> Result<usize> {
    list.iter()
        .position(|x| *x == v)
        .ok_or_else(|| format!("{v:?} is not in the list"))
}

fn index_of_string(list: &[String], v: &str) -> Result<usize> {
    list.iter()
        .position(|x| x == v)
        .ok_or_else(|| format!("{v:?} is not in the list"))
}

// ---------------------------------------------------------------------------
// The regular expressions of upstream's scripts, by hand.

/// Consumes `^[0-9A-F]{4,6}(?:\.\.[0-9A-F]{4,6})? +; ` and returns the rest.
fn range_prefix(line: &str) -> Option<&str> {
    fn hex4to6(s: &str) -> Option<&str> {
        let n = s
            .bytes()
            .take_while(|b| matches!(b, b'0'..=b'9' | b'A'..=b'F'))
            .count();
        (4..=6).contains(&n).then(|| &s[n..])
    }
    let mut rest = hex4to6(line)?;
    if let Some(r) = rest.strip_prefix("..") {
        rest = hex4to6(r)?;
    }
    let spaces = rest.bytes().take_while(|&b| b == b' ').count();
    if spaces == 0 {
        return None;
    }
    rest[spaces..].strip_prefix("; ")
}

fn word_len(s: &str) -> usize {
    s.bytes()
        .take_while(|b| b.is_ascii_alphabetic() || *b == b'_')
        .count()
}

/// Consumes `[A-Za-z_]+` and returns it with the rest.
fn word(s: &str) -> Option<(&str, &str)> {
    let n = word_len(s);
    (n > 0).then(|| s.split_at(n))
}

fn skip_spaces(s: &str) -> &str {
    s.trim_start_matches(' ')
}

/// Consumes ` *; *` and returns the rest.
fn separator(s: &str) -> Option<&str> {
    Some(skip_spaces(skip_spaces(s).strip_prefix(';')?))
}

/// `^... +; ([A-Za-z_]+) #` (Scripts.txt's script names).
fn script_line(line: &str) -> Option<&str> {
    let (name, rest) = word(range_prefix(line)?)?;
    rest.starts_with(" #").then_some(name)
}

/// `^... +; ([A-Za-z_ ]+[A-Za-z]) +#` (ScriptExtensions.txt's lists).
fn scx_line(line: &str) -> Option<&str> {
    let rest = range_prefix(line)?;
    let run = rest
        .bytes()
        .take_while(|b| b.is_ascii_alphabetic() || matches!(b, b'_' | b' '))
        .count();
    if !rest[run..].starts_with('#') {
        return None;
    }
    let group = rest[..run].trim_end_matches(' ');
    let ok = group.len() < run
        && group.len() >= 2
        && group.as_bytes().last().is_some_and(u8::is_ascii_alphabetic);
    ok.then_some(group)
}

/// ` *([A-Za-z_]+) *; *([A-Za-z_]+) *; *([A-Za-z_]+)(?: *; *([A-Za-z_ ]+))?`,
/// anchored at the start only (PropertyValueAliases.txt).
fn value_alias_line(line: &str) -> Option<(&str, &str, &str, Option<&str>)> {
    let (g1, rest) = word(skip_spaces(line))?;
    let (g2, rest) = word(separator(rest)?)?;
    let (g3, rest) = word(separator(rest)?)?;
    let g4 = (|| {
        let after = skip_spaces(rest).strip_prefix(';')?;
        let spaces = after.len() - skip_spaces(after).len();
        let body = skip_spaces(after);
        let n = body
            .bytes()
            .take_while(|b| b.is_ascii_alphabetic() || matches!(b, b'_' | b' '))
            .count();
        if n > 0 {
            Some(&body[..n])
        } else if spaces > 0 {
            // ` *` gives back one space to the group.
            Some(&after[spaces - 1..spaces])
        } else {
            None
        }
    })();
    Some((g1, g2, g3, g4))
}

/// ` *([A-Za-z_]+) *; *([A-Za-z_]+)(?: *; *([A-Za-z_]+))?`, anchored at the
/// start only (PropertyAliases.txt).
fn alias_line(line: &str) -> Option<(&str, &str, Option<&str>)> {
    let (g1, rest) = word(skip_spaces(line))?;
    let (g2, rest) = word(separator(rest)?)?;
    let g3 = separator(rest).and_then(word).map(|(w, _)| w);
    Some((g1, g2, g3))
}

// ---------------------------------------------------------------------------
// Derived lists (upstream GenerateCommon.py)

fn bool_property_names(ucd: &Ucd) -> Vec<String> {
    let mut bplist: Vec<String> = Vec::new();
    let mut bplast = String::new();
    for name in BOOL_FILES {
        for line in ucd.lines(name) {
            let data = fields(strip_comment(line));
            if data.len() <= 1 || data[1] == bplast {
                continue;
            }
            bplast = data[1].to_string();
            if bplast.starts_with("Other_") || bplast == "Hyphen" {
                continue;
            }
            if !bplist.contains(&bplast) {
                bplist.push(bplast.clone());
            }
        }
    }
    bplist.extend(BOOL_EXTRAS.iter().map(|s| s.to_string()));
    bplist.sort();
    bplist
}

/// Script names (long), their abbreviations, and every alias list
/// (script and Boolean property) keyed by long name.
type Aliases = HashMap<String, Vec<String>>;

fn script_names_and_aliases(
    ucd: &Ucd,
    bool_props: &[String],
) -> Result<(Vec<String>, Vec<String>, Aliases)> {
    let mut script_names = vec!["Unknown".to_string()];
    let mut last = "";
    for line in ucd.lines("Scripts.txt") {
        let Some(name) = script_line(line) else {
            continue;
        };
        if name == last {
            continue;
        }
        last = name;
        script_names.push(name.to_string());
    }
    let mut seen = std::collections::HashSet::new();
    if !script_names.iter().all(|n| seen.insert(n)) {
        return Err("script listed twice".into());
    }

    let mut abbreviations: Aliases = HashMap::new();
    for line in ucd.lines("PropertyValueAliases.txt") {
        let Some((g1, g2, g3, g4)) = value_alias_line(line) else {
            continue;
        };
        if g1 != "sc" {
            continue;
        }
        let v = if g2 == g3 {
            vec![]
        } else {
            match g4 {
                None => vec![g2.to_string()],
                Some(g4) => vec![g2.to_string(), g4.to_string()],
            }
        };
        abbreviations.insert(g3.to_string(), v);
    }

    for line in ucd.lines("PropertyAliases.txt") {
        let Some((g1, g2, g3)) = alias_line(line) else {
            continue;
        };
        if g2 != g1 && bool_props.iter().any(|b| b == g2) {
            let v = match g3 {
                None => vec![g1.to_string()],
                Some(g3) => vec![g1.to_string(), g3.to_string()],
            };
            abbreviations.insert(g2.to_string(), v);
        }
    }

    // Scripts that occur in some Script_Extensions list come first.
    let mut abbrevs = Vec::with_capacity(script_names.len());
    for n in &script_names {
        let a = abbreviations
            .get(n)
            .ok_or_else(|| format!("no alias entry for script {n}"))?;
        abbrevs.push(a.first().unwrap_or(n).clone());
    }
    let mut used = std::collections::HashSet::new();
    for line in ucd.lines("ScriptExtensions.txt") {
        if let Some(list) = scx_line(line) {
            used.extend(list.split(' ').map(str::to_string));
        }
    }
    let order: Vec<usize> = (0..abbrevs.len())
        .filter(|&i| used.contains(&abbrevs[i]))
        .chain((0..abbrevs.len()).filter(|&i| !used.contains(&abbrevs[i])))
        .collect();
    let script_names = order.iter().map(|&i| script_names[i].clone()).collect();
    let abbrevs = order.iter().map(|&i| abbrevs[i].clone()).collect();
    Ok((script_names, abbrevs, abbreviations))
}

// ---------------------------------------------------------------------------
// Per-code-point data (upstream GenerateUcd.py, minus case folding)

/// Script, category, grapheme break, Bidi class, Script_Extensions set,
/// Boolean property set.
type RecordKey = (usize, usize, usize, usize, usize, usize);

struct Data {
    bool_props: Vec<String>,
    scripts: Vec<String>,
    aliases: Aliases,
    n_scx: usize,
    scx_words: usize,
    bool_words: usize,
    /// Each set's members, sorted.
    scx_sets: Vec<Vec<usize>>,
    bool_sets: Vec<Vec<usize>>,
    records: Vec<RecordKey>,
    shift: u32,
    stage1: Vec<usize>,
    stage2: Vec<usize>,
    stage1_type: &'static str,
    /// Per code point: script, category, grapheme break, Bidi class,
    /// Script_Extensions set and Boolean property set.
    per_cp: [Vec<usize>; 6],
}

/// Interns `key`, giving it the next index the first time it is seen.
fn intern<K: Eq + std::hash::Hash + Clone>(
    index: &mut HashMap<K, usize>,
    list: &mut Vec<K>,
    key: K,
) -> usize {
    match index.entry(key) {
        Entry::Occupied(e) => *e.get(),
        Entry::Vacant(e) => {
            let i = list.len();
            list.push(e.key().clone());
            e.insert(i);
            i
        }
    }
}

fn build(ucd: &Ucd) -> Result<Data> {
    let bool_props = bool_property_names(ucd);
    let (scripts, script_abbrevs, aliases) = script_names_and_aliases(ucd, &bool_props)?;
    let n_scx = index_of_string(&scripts, "Unknown")?;
    let scx_words = n_scx.div_ceil(32);
    let bool_words = bool_props.len().div_ceil(32);

    let category_names: Vec<&str> = CATEGORIES.iter().map(|c| c.0).collect();
    let break_names: Vec<&str> = BREAKS.iter().map(|b| b.0).collect();
    let bidi_short: Vec<&str> = BIDI_CLASSES.iter().map(|b| b.0).collect();
    let bidi_long: Vec<&str> = BIDI_CLASSES.iter().map(|b| b.1).collect();

    let script = read_table(
        ucd,
        "Scripts.txt",
        |f| index_of_string(&scripts, f[1]),
        n_scx,
    )?;
    let category = read_table(
        ucd,
        "DerivedGeneralCategory.txt",
        |f| index_of(&category_names, f[1]),
        index_of(&category_names, "Cn")?,
    )?;
    let mut gcb = read_table(
        ucd,
        "GraphemeBreakProperty.txt",
        |f| index_of(&break_names, f[1]),
        index_of(&break_names, "Other")?,
    )?;
    let bidi = read_table(
        ucd,
        "DerivedBidiClass.txt",
        |f| {
            if f[1].chars().count() > 3 {
                index_of(&bidi_long, f[1])
            } else {
                index_of(&bidi_short, f[1])
            }
        },
        index_of(&bidi_short, "L")?,
    )?;

    // Extended_Pictographic becomes a grapheme break value (upstream does
    // this unconditionally; every such code point is Other in GCB).
    let ep = index_of(&break_names, "Extended_Pictographic")?;
    for line in ucd.lines("emoji-data.txt") {
        let data = fields(strip_comment(line));
        if data.len() > 1 && data[1] == "Extended_Pictographic" {
            for c in code_range(data[0])? {
                gcb[c] = ep;
            }
        }
    }

    // Script_Extensions: one bitmap per distinct set, set 0 empty.
    let mut scx_sets: Vec<Vec<usize>> = vec![vec![]];
    let mut scx_index: HashMap<Vec<usize>, usize> = HashMap::from([(vec![], 0)]);
    let scx = read_table(
        ucd,
        "ScriptExtensions.txt",
        |f| {
            let mut s = f[1]
                .split(' ')
                .map(|a| index_of_string(&script_abbrevs, a))
                .collect::<Result<Vec<_>>>()?;
            s.sort_unstable();
            s.dedup();
            if s.iter().any(|&i| i >= n_scx) {
                return Err(format!(
                    "Script_Extensions {:?} names a script past Unknown",
                    f[1]
                ));
            }
            Ok(intern(&mut scx_index, &mut scx_sets, s))
        },
        0,
    )?;

    // Boolean properties.
    if bool_props.len() > 128 {
        return Err("more than 128 Boolean properties".into());
    }
    let mut bprops = vec![0u128; MAX_UNICODE];
    for name in BOOL_FILES {
        for line in ucd.lines(name) {
            let data = fields(strip_comment(line));
            if data.len() <= 1 {
                continue;
            }
            let Some(ix) = bool_props.iter().position(|b| b == data[1]) else {
                continue;
            };
            for c in code_range(data[0])? {
                bprops[c] |= 1 << ix;
            }
        }
    }
    let ix = index_of_string(&bool_props, "ASCII")?;
    for p in &mut bprops[..128] {
        *p |= 1 << ix;
    }
    let ix = index_of_string(&bool_props, "Bidi_Mirrored")?;
    for line in ucd.lines("BidiMirroring.txt") {
        let data = fields(strip_comment(line));
        if data.len() > 1 {
            let c =
                usize::from_str_radix(data[0], 16).map_err(|e| format!("{:?}: {e}", data[0]))?;
            bprops[c] |= 1 << ix;
        }
    }

    let mut bool_bits: Vec<u128> = vec![0];
    let mut bool_index: HashMap<u128, usize> = HashMap::from([(0, 0)]);
    let bool_of: Vec<usize> = bprops
        .iter()
        .map(|&s| intern(&mut bool_index, &mut bool_bits, s))
        .collect();
    let bool_sets = bool_bits
        .iter()
        .map(|&s| (0..128).filter(|i| s >> i & 1 != 0).collect())
        .collect();

    // Records, in first-use order, and the two-stage table.
    let mut records = Vec::new();
    let mut rec_index = HashMap::new();
    let table: Vec<usize> = (0..MAX_UNICODE)
        .map(|c| {
            let r = (script[c], category[c], gcb[c], bidi[c], scx[c], bool_of[c]);
            intern(&mut rec_index, &mut records, r)
        })
        .collect();
    if records.len() > 0xFFFF || scx_sets.len() > 0xFFFF || bool_bits.len() > 0xFFFF {
        return Err("a table has more than 0xFFFF entries".into());
    }

    let mut best: Option<(usize, u32, Vec<usize>, Vec<usize>)> = None;
    for shift in 5..10u32 {
        let size = 1usize << shift;
        let mut blocks: HashMap<&[usize], usize> = HashMap::new();
        let mut stage1 = Vec::new();
        let mut stage2 = Vec::new();
        for block in table.chunks(size) {
            let n = blocks.len();
            let b = *blocks.entry(block).or_insert_with(|| {
                stage2.extend_from_slice(block);
                n
            });
            stage1.push(b);
        }
        let s1_bytes = if stage1.iter().max().is_some_and(|&m| m <= 0xFF) {
            1
        } else {
            2
        };
        let total = stage1.len() * s1_bytes + stage2.len() * 2;
        if best.as_ref().is_none_or(|b| total < b.0) {
            best = Some((total, shift, stage1, stage2));
        }
    }
    let (_, shift, stage1, stage2) = best.ok_or("no block size")?;
    let stage1_type = if stage1.iter().max().is_some_and(|&m| m <= 0xFF) {
        "u8"
    } else {
        "u16"
    };

    Ok(Data {
        bool_props,
        scripts,
        aliases,
        n_scx,
        scx_words,
        bool_words,
        scx_sets,
        bool_sets,
        records,
        shift,
        stage1,
        stage2,
        stage1_type,
        per_cp: [script, category, gcb, bidi, scx, bool_of],
    })
}

// ---------------------------------------------------------------------------
// The property name table (upstream GenerateUcpTables.py)

fn stdname(x: &str) -> String {
    x.to_lowercase().replace('_', "")
}

/// (standardized name, PT_ type, upstream ucp_ suffix or None).
type NameEntry = (String, &'static str, Option<String>);

fn name_table(d: &Data) -> Result<Vec<NameEntry>> {
    let mut t: Vec<NameEntry> = Vec::new();
    for (idx, name) in d.scripts.iter().enumerate() {
        let pt = if idx < d.n_scx { "PT_SCX" } else { "PT_SC" };
        t.push((stdname(name), pt, Some(name.clone())));
        for a in &d.aliases[name] {
            t.push((stdname(a), pt, Some(name.clone())));
        }
    }
    t.extend(
        CATEGORIES
            .iter()
            .map(|c| (stdname(c.0), "PT_PC", Some(c.0.to_string()))),
    );
    t.extend(
        GROUPS
            .iter()
            .map(|g| (stdname(g.0), "PT_GC", Some(g.0.to_string()))),
    );
    t.extend(BIDI_CLASSES.iter().map(|b| {
        let n = format!("bidi{}", b.0);
        (stdname(&n), "PT_BIDICL", Some(n))
    }));
    for name in &d.bool_props {
        t.push((stdname(name), "PT_BOOL", Some(name.clone())));
        for a in d.aliases.get(name).into_iter().flatten() {
            t.push((stdname(a), "PT_BOOL", Some(name.clone())));
        }
    }
    for (n, pt) in [
        ("any", "PT_ANY"),
        ("l&", "PT_LAMP"),
        ("lc", "PT_LAMP"),
        ("xan", "PT_ALNUM"),
        ("xps", "PT_PXSPACE"),
        ("xsp", "PT_SPACE"),
        ("xuc", "PT_UCNC"),
        ("xwd", "PT_WORD"),
    ] {
        t.push((n.to_string(), pt, None));
    }
    t.sort();
    t.dedup();
    let mut dup: Vec<&str> = t
        .windows(2)
        .filter(|w| w[0].0 == w[1].0)
        .map(|w| w[0].0.as_str())
        .collect();
    dup.dedup();
    if !dup.is_empty() {
        return Err(format!("ambiguous property names: {dup:?}"));
    }
    Ok(t)
}

// ---------------------------------------------------------------------------
// Output

/// Python's `str.isupper()` for ASCII text: some cased letter, none lower.
fn is_upper(s: &str) -> bool {
    s.bytes().any(|b| b.is_ascii_uppercase()) && !s.bytes().any(|b| b.is_ascii_lowercase())
}

fn camel(name: &str) -> String {
    let mut out = String::new();
    for p in name.split('_') {
        let p = if p.len() > 1 && is_upper(p) {
            format!("{}{}", &p[..1], p[1..].to_lowercase())
        } else {
            p.to_string()
        };
        out.push_str(&p[..1].to_uppercase());
        out.push_str(&p[1..]);
    }
    out
}

fn bitmap(s: &[usize], words: usize) -> String {
    let mut w = vec![0u32; words];
    for &i in s {
        w[i / 32] |= 1 << (i % 32);
    }
    let parts: Vec<String> = w.iter().map(|x| format!("0x{x:08x}")).collect();
    format!("[{}]", parts.join(", "))
}

fn wrap(items: &[String]) -> String {
    const INDENT: &str = "    ";
    const WIDTH: usize = 100;
    let mut lines = Vec::new();
    let mut cur = INDENT.to_string();
    for it in items {
        let piece = format!("{it},");
        if cur != INDENT && cur.len() + 1 + piece.len() > WIDTH {
            lines.push(std::mem::replace(&mut cur, format!("{INDENT}{piece}")));
        } else if cur == INDENT {
            cur.push_str(&piece);
        } else {
            cur.push(' ');
            cur.push_str(&piece);
        }
    }
    if cur != INDENT {
        lines.push(cur);
    }
    lines.join("\n")
}

fn header() -> String {
    format!(
        "// Generated by scripts/ucdgen from UCD {UCD_VERSION}. Do not edit by hand.\n\
         // Derived from the Unicode Character Database (Unicode License v3, NOTICE)\n\
         // the way PCRE2 10.49's maint/Generate*.py scripts derive theirs."
    )
}

/// `variants`: (rust name, doc) in discriminant order.
fn write_enum(out: &mut Vec<String>, name: &str, doc: &str, variants: &[(String, String)]) {
    out.push(format!("/// {doc}"));
    out.push(
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, StructuralEq)]".into(),
    );
    out.push("#[repr(u8)]".into());
    out.push(format!("pub enum {name} {{"));
    for (i, (v, vdoc)) in variants.iter().enumerate() {
        out.push(format!("    /// {vdoc}"));
        out.push(format!("    {v} = {i},"));
    }
    out.push("}".into());
    out.push(String::new());
    out.push(format!("impl {name} {{"));
    out.push("    /// The value whose discriminant (PCRE2's `ucp_*` number) is `v`.".into());
    out.push("    pub const fn from_u8(v: u8) -> (r: Option<Self>)".into());
    out.push("        ensures".into());
    out.push("            r == Self::spec_from_u8(v),".into());
    out.push("    {".into());
    out.push("        Some(match v {".into());
    for (i, (v, _)) in variants.iter().enumerate() {
        out.push(format!("            {i} => Self::{v},"));
    }
    out.push("            _ => return None,".into());
    out.push("        })".into());
    out.push("    }".into());
    out.push(String::new());
    out.push("    /// [`from_u8`](Self::from_u8), in specifications.".into());
    out.push("    pub open spec fn spec_from_u8(v: u8) -> Option<Self> {".into());
    out.push("        match v {".into());
    for (i, (v, _)) in variants.iter().enumerate() {
        out.push(format!("            {i} => Some(Self::{v}),"));
    }
    out.push("            _ => None,".into());
    out.push("        }".into());
    out.push("    }".into());
    out.push("}".into());
    out.push(String::new());
}

fn gen_tables(d: &Data) -> String {
    let mut out = vec![header(), String::new()];
    out.push("use crate::props::Record;".into());
    // Inside verus! so that verified code can read the tables
    // (verus/README.md).
    out.push("use vstd::prelude::*;".into());
    out.push(String::new());
    out.push("verus! {".into());
    out.push(String::new());
    let v = |list: &[(&str, &str)]| -> Vec<(String, String)> {
        list.iter()
            .map(|(c, doc)| (c.to_string(), format!("{doc} (`{c}`)")))
            .collect()
    };
    write_enum(
        &mut out,
        "CategoryGroup",
        "A General_Category group (`ucp_C`..`ucp_Z`), the first letter of a category.",
        &v(&GROUPS),
    );
    write_enum(
        &mut out,
        "GeneralCategory",
        "A General_Category value (`ucp_Cc`..`ucp_Zs`).",
        &v(&CATEGORIES),
    );
    out.push("impl GeneralCategory {".into());
    out.push("    /// The group this category belongs to (PCRE2's `ucp_gentype`).".into());
    out.push("    pub const fn group(self) -> (r: CategoryGroup)".into());
    out.push("        ensures".into());
    out.push("            r == self.spec_group(),".into());
    out.push("    {".into());
    out.push("        match self {".into());
    group_arms(&mut out);
    out.push("        }".into());
    out.push("    }".into());
    out.push(String::new());
    out.push("    /// [`group`](Self::group), in specifications.".into());
    out.push("    pub open spec fn spec_group(self) -> CategoryGroup {".into());
    out.push("        match self {".into());
    group_arms(&mut out);
    out.push("        }".into());
    out.push("    }".into());
    out.push("}".into());
    out.push(String::new());
    write_enum(
        &mut out,
        "BidiClass",
        "A Bidi_Class value (`ucp_bidiAL`..`ucp_bidiWS`).",
        &BIDI_CLASSES
            .iter()
            .map(|(s, l)| (camel(l), format!("`{s}` ({l})")))
            .collect::<Vec<_>>(),
    );
    write_enum(
        &mut out,
        "GraphemeBreak",
        "A Grapheme_Cluster_Break value (`ucp_gbCR`..`ucp_gbExtended_Pictographic`).",
        &BREAKS
            .iter()
            .map(|(_, v, doc)| (v.to_string(), doc.to_string()))
            .collect::<Vec<_>>(),
    );
    write_enum(
        &mut out,
        "Script",
        "A Script value. Scripts that occur in some Script_Extensions list come first,\n\
         /// then `Unknown`, as PCRE2's `ucp_*` script values do.",
        &d.scripts
            .iter()
            .map(|s| (camel(s), format!("`{s}`")))
            .collect::<Vec<_>>(),
    );
    write_enum(
        &mut out,
        "BoolProp",
        "A Boolean property PCRE2 supports (`ucp_ASCII`..`ucp_XID_Start`).",
        &d.bool_props
            .iter()
            .map(|b| (camel(b), format!("`{b}`")))
            .collect::<Vec<_>>(),
    );

    out.push("/// Number of `Script` values below `Script::Unknown`: the ones a".into());
    out.push("/// Script_Extensions set can contain.".into());
    out.push(format!(
        "pub(crate) const SCX_SCRIPTS: usize = {};",
        d.n_scx
    ));
    out.push("/// Number of Boolean properties.".into());
    out.push(format!(
        "pub(crate) const BOOL_PROPS: usize = {};",
        d.bool_props.len()
    ));
    out.push("/// log2 of the stage-2 block size.".into());
    out.push(format!("pub(crate) const BLOCK_SHIFT: u32 = {};", d.shift));
    out.push(String::new());

    table(
        &mut out,
        "Script_Extensions sets, as bitmaps over `Script` values; set 0 is empty.",
        "SCX_SETS",
        &format!("[[u32; {}]; {}]", d.scx_words, d.scx_sets.len()),
        d.scx_sets
            .iter()
            .map(|s| format!("    {},", bitmap(s, d.scx_words)))
            .collect(),
    );
    table(
        &mut out,
        "Boolean property sets, as bitmaps over `BoolProp` values; set 0 is empty.",
        "BOOL_SETS",
        &format!("[[u32; {}]; {}]", d.bool_words, d.bool_sets.len()),
        d.bool_sets
            .iter()
            .map(|s| format!("    {},", bitmap(s, d.bool_words)))
            .collect(),
    );
    table(
        &mut out,
        "The distinct per-code-point records.",
        "RECORDS",
        &format!("[Record; {}]", d.records.len()),
        d.records
            .iter()
            .map(|&(sc, gc, gb, bc, sx, bp)| {
                format!(
                    "    Record {{ script: Script::{}, category: GeneralCategory::{}, \
                     grapheme_break: GraphemeBreak::{}, bidi: BidiClass::{}, scx: {sx}, \
                     bprops: {bp} }},",
                    camel(&d.scripts[sc]),
                    CATEGORIES[gc].0,
                    BREAKS[gb].1,
                    camel(BIDI_CLASSES[bc].1),
                )
            })
            .collect(),
    );
    table(
        &mut out,
        "Stage 1: code point >> `BLOCK_SHIFT` to a block number in `STAGE2`.",
        "STAGE1",
        &format!("[{}; {}]", d.stage1_type, d.stage1.len()),
        vec![wrap(
            &d.stage1.iter().map(usize::to_string).collect::<Vec<_>>(),
        )],
    );
    stage1_facts(&mut out, d);
    table(
        &mut out,
        "Stage 2: blocks of record indices into `RECORDS`.",
        "STAGE2",
        &format!("[u16; {}]", d.stage2.len()),
        vec![wrap(
            &d.stage2.iter().map(usize::to_string).collect::<Vec<_>>(),
        )],
    );
    out.push("} // verus!".into());
    out.join("\n") + "\n"
}

/// A table: an `exec static` for the code to read, equal to an opaque
/// `const` that holds the entries, so that a proof can name them.
fn table(out: &mut Vec<String>, doc: &str, name: &str, ty: &str, entries: Vec<String>) {
    out.push(format!("/// {doc}"));
    out.push(format!("pub(crate) exec static {name}: {ty}"));
    out.push("    ensures".into());
    out.push(format!("        {name} == {name}_DATA,"));
    out.push("{".into());
    out.push(format!("    {name}_DATA"));
    out.push("}".into());
    out.push(String::new());
    out.push(format!(
        "/// [`{name}`]'s entries, which only initialize it. Opaque, so that only"
    ));
    out.push("/// a proof that reveals it carries them.".into());
    out.push("#[verifier::opaque]".into());
    // The static is the one copy; the const only initializes it.
    out.push("#[allow(clippy::large_const_arrays)]".into());
    out.push("#[rustfmt::skip]".into());
    out.push(format!("pub(crate) const {name}_DATA: {ty} = ["));
    out.extend(entries);
    out.push("];".into());
    out.push(String::new());
}

/// The fact about `STAGE1` the two-stage lookup needs, proved by
/// evaluating the table: every entry names a whole block of `STAGE2`.
fn stage1_facts(out: &mut Vec<String>, d: &Data) {
    let size = 1usize << d.shift;
    let blocks = d.stage2.len() / size;
    let n = d.stage1.len();
    let lines = [
        "/// Every entry of `s[lo..hi]` is below `max`. Each step halves the range,".to_string(),
        "/// so `by (compute_only)` recurses only logarithmically deep.".into(),
        "pub(crate) open spec fn all_below(s: Seq<u16>, lo: int, hi: int, max: int) -> bool".into(),
        "    decreases hi - lo,".into(),
        "{".into(),
        "    if hi - lo <= 0 {".into(),
        "        true".into(),
        "    } else if hi - lo == 1 {".into(),
        "        (s[lo] as int) < max".into(),
        "    } else {".into(),
        "        let mid = lo + (hi - lo) / 2;".into(),
        "        all_below(s, lo, mid, max) && all_below(s, mid, hi, max)".into(),
        "    }".into(),
        "}".into(),
        String::new(),
        "/// [`all_below`] for one entry.".into(),
        "pub(crate) proof fn lemma_all_below(s: Seq<u16>, lo: int, hi: int, max: int, j: int)"
            .into(),
        "    requires".into(),
        "        all_below(s, lo, hi, max),".into(),
        "        lo <= j < hi,".into(),
        "    ensures".into(),
        "        (s[j] as int) < max,".into(),
        "    decreases hi - lo,".into(),
        "{".into(),
        "    if hi - lo > 1 {".into(),
        "        let mid = lo + (hi - lo) / 2;".into(),
        "        if j < mid {".into(),
        "            lemma_all_below(s, lo, mid, max, j);".into(),
        "        } else {".into(),
        "            lemma_all_below(s, mid, hi, max, j);".into(),
        "        }".into(),
        "    }".into(),
        "}".into(),
        String::new(),
        format!("/// Every `STAGE1` entry is below {blocks}, evaluated on the table."),
        "proof fn lemma_stage1_all_below()".into(),
        "    ensures".into(),
        format!("        all_below(STAGE1_DATA@, 0, {n}, {blocks}),"),
        "{".into(),
        "    reveal(STAGE1_DATA);".into(),
        format!("    assert(all_below(STAGE1_DATA@, 0, {n}, {blocks})) by (compute_only);"),
        "}".into(),
        String::new(),
        format!("/// Every `STAGE1` entry names a whole {size}-entry block of `STAGE2`."),
        "pub(crate) proof fn lemma_stage1_blocks()".into(),
        "    ensures".into(),
        format!(
            "        forall|j: int| 0 <= j < {n} ==> (#[trigger] STAGE1_DATA@[j] as int + 1) * {size} <= {},",
            d.stage2.len()
        ),
        "{".into(),
        "    lemma_stage1_all_below();".into(),
        format!(
            "    assert forall|j: int| 0 <= j < {n} implies (#[trigger] STAGE1_DATA@[j] as int + 1) * {size} <= {} by {{",
            d.stage2.len()
        ),
        format!("        lemma_all_below(STAGE1_DATA@, 0, {n}, {blocks}, j);"),
        "    }".into(),
        "}".into(),
        String::new(),
    ];
    out.extend(lines);
}

fn property_expr(pt: &str, ucp: Option<&str>) -> String {
    let ucp = ucp.unwrap_or("");
    match pt {
        "PT_SC" => format!("Property::Script(Script::{})", camel(ucp)),
        "PT_SCX" => format!("Property::ScriptExtensions(Script::{})", camel(ucp)),
        "PT_PC" => format!("Property::Category(GeneralCategory::{ucp})"),
        "PT_GC" => format!("Property::Group(CategoryGroup::{ucp})"),
        "PT_BIDICL" => {
            let short = &ucp[4..];
            let long = BIDI_CLASSES
                .iter()
                .find(|b| b.0 == short)
                .map_or("", |b| b.1);
            format!("Property::Bidi(BidiClass::{})", camel(long))
        }
        "PT_BOOL" => format!("Property::Bool(BoolProp::{})", camel(ucp)),
        "PT_ANY" => "Property::Any".into(),
        "PT_LAMP" => "Property::LAmp".into(),
        "PT_ALNUM" => "Property::Xan".into(),
        "PT_PXSPACE" => "Property::Xps".into(),
        "PT_SPACE" => "Property::Xsp".into(),
        "PT_UCNC" => "Property::Xuc".into(),
        "PT_WORD" => "Property::Xwd".into(),
        _ => unreachable!("{pt}"),
    }
}

fn gen_names(names: &[NameEntry]) -> String {
    let mut out = vec![header(), String::new()];
    out.push("use crate::props::Property;".into());
    out.push(
        "use crate::props_tables::{BidiClass, BoolProp, CategoryGroup, GeneralCategory, Script};"
            .into(),
    );
    out.push(String::new());
    // Inside verus! so that verified code can read the table (verus/README.md).
    out.push("use vstd::prelude::*;".into());
    out.push(String::new());
    out.push("verus! {".into());
    out.push(String::new());
    out.push(
        "/// The property names `\\p{...}` accepts, in PCRE2's `utt` order: lowercased,".into(),
    );
    out.push("/// underscores removed, sorted by byte value (binary search).".into());
    out.push("// verus! needs the lifetime written out.".into());
    out.push("#[allow(clippy::redundant_static_lifetimes)]".into());
    out.push("#[rustfmt::skip]".into());
    out.push(format!(
        "pub(crate) exec static NAMES: [(&'static str, Property); {}] = [",
        names.len()
    ));
    for (n, pt, ucp) in names {
        let mut line = String::new();
        let _ = write!(
            line,
            "    (\"{n}\", {}),",
            property_expr(pt, ucp.as_deref())
        );
        out.push(line);
    }
    out.push("];".into());
    out.push(String::new());
    out.push("} // verus!".into());
    out.join("\n") + "\n"
}

/// The arms of `GeneralCategory::group`'s match.
fn group_arms(out: &mut Vec<String>) {
    for (g, _) in GROUPS {
        let members: Vec<String> = CATEGORIES
            .iter()
            .filter(|c| c.0.starts_with(g))
            .map(|c| format!("Self::{}", c.0))
            .collect();
        let arm = format!("            {} => ", members.join(" | "));
        if arm.len() + format!("CategoryGroup::{g},").len() <= 100 {
            out.push(format!("{arm}CategoryGroup::{g},"));
        } else {
            // rustfmt's layout for a long arm
            out.push(format!(
                "{arm}{{\n                CategoryGroup::{g}\n            }}"
            ));
        }
    }
}

// The parsers are hand-written equivalents of the Python regular
// expressions the derivation was first written with. These tests run them
// on lines from the pinned UCD 17.0.0 files and on the edge cases where a
// regex backtracks. Each expected value is what the Python pattern gives.
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splitlines_is_pythons() {
        let got: Vec<&str> = splitlines("a\nb\r\nc\rd\u{2028}e\x0bf\n").collect();
        assert_eq!(got, ["a", "b", "c", "d", "e", "f"]);
        let got: Vec<&str> = splitlines("a\n\nb").collect();
        assert_eq!(got, ["a", "", "b"]);
        assert_eq!(splitlines("").count(), 0);
        assert_eq!(splitlines("a").collect::<Vec<_>>(), ["a"]);
    }

    #[test]
    fn fields_and_comments() {
        assert_eq!(
            fields(strip_comment("0041..005A    ; Uppercase # L&  [26]")),
            ["0041..005A", "Uppercase"]
        );
        assert_eq!(fields(strip_comment("# a comment only")), [""]);
    }

    #[test]
    fn code_range_forms() {
        assert_eq!(code_range("0041").unwrap(), 0x41..=0x41);
        assert_eq!(code_range("0000..001F").unwrap(), 0..=0x1f);
        assert_eq!(code_range("1F600..1F64F").unwrap(), 0x1f600..=0x1f64f);
        assert!(code_range("").is_err());
        assert!(code_range("00G0").is_err());
        assert!(code_range("0041..").is_err());
    }

    #[test]
    fn range_prefix_forms() {
        // `^[0-9A-F]{4,6}(?:\.\.[0-9A-F]{4,6})? +; `
        assert_eq!(
            range_prefix("0000..001F    ; Common # Cc  [32] <control-0000>..<control-001F>"),
            Some("Common # Cc  [32] <control-0000>..<control-001F>")
        );
        assert_eq!(
            range_prefix("0020          ; Common # Zs       SPACE"),
            Some("Common # Zs       SPACE")
        );
        assert_eq!(range_prefix("1F600..1F64F ; Common"), Some("Common"));
        assert_eq!(range_prefix("0000..001F; Common"), None);
        assert_eq!(range_prefix("00B7 ;Zyyy"), None);
        assert_eq!(range_prefix("041 ; Latin"), None);
        assert_eq!(range_prefix("1234567 ; Latin"), None);
        assert_eq!(range_prefix("00b7 ; Latin"), None);
        assert_eq!(range_prefix("0041..5A ; Latin"), None);
    }

    #[test]
    fn script_line_forms() {
        // `^... +; ([A-Za-z_]+) #`
        assert_eq!(
            script_line("0000..001F    ; Common # Cc  [32] <control-0000>..<control-001F>"),
            Some("Common")
        );
        assert_eq!(
            script_line(
                "10300..1031F  ; Old_Italic # Lo  [32] OLD ITALIC LETTER A..OLD ITALIC LETTER UU"
            ),
            Some("Old_Italic")
        );
        assert_eq!(script_line("0000..001F    ; Common"), None);
        assert_eq!(script_line("0000..001F    ; Common#Cc"), None);
        assert_eq!(script_line("0000..001F    ; Common  # Cc"), None);
    }

    #[test]
    fn scx_line_forms() {
        // `^... +; ([A-Za-z_ ]+[A-Za-z]) +#`
        assert_eq!(
            scx_line(
                "00B7          ; Avst Cari Copt Dupl Elba Geor Glag Gong Goth Grek Hani Latn Lydi Mahj Perm Shaw #Po MIDDLE DOT"
            ),
            Some("Avst Cari Copt Dupl Elba Geor Glag Gong Goth Grek Hani Latn Lydi Mahj Perm Shaw")
        );
        assert_eq!(
            scx_line("02C7          ; Bopo Latn                      # Lm      CARON"),
            Some("Bopo Latn")
        );
        // No space before `#`: ` +#` fails.
        assert_eq!(scx_line("0951 ; Beng#"), None);
        // The group needs two characters, the last a letter.
        assert_eq!(scx_line("0951 ; A #"), None);
        assert_eq!(scx_line("0951 ; Beng_ #"), None);
        assert_eq!(scx_line("0951 ; Beng Deva"), None);
    }

    #[test]
    fn value_alias_line_forms() {
        // ` *([A-Za-z_]+) *; *([A-Za-z_]+) *; *([A-Za-z_]+)(?: *; *([A-Za-z_ ]+))?`
        assert_eq!(
            value_alias_line("sc ; Adlm                             ; Adlam"),
            Some(("sc", "Adlm", "Adlam", None))
        );
        assert_eq!(
            value_alias_line(
                "gc ; Cc                               ; Control                          ; cntrl"
            ),
            Some(("gc", "Cc", "Control", Some("cntrl")))
        );
        assert_eq!(
            value_alias_line(
                "gc ; C                                ; Other                            # Cc | Cf | Cn | Co | Cs"
            ),
            Some(("gc", "C", "Other", None))
        );
        // ` *` gives one space back to the fourth group when no word follows.
        assert_eq!(
            value_alias_line("x ; y ; z ;  # c"),
            Some(("x", "y", "z", Some(" ")))
        );
        assert_eq!(
            value_alias_line("x ; y ; z ;# c"),
            Some(("x", "y", "z", None))
        );
        assert_eq!(value_alias_line("x ; y ; z ;"), Some(("x", "y", "z", None)));
        assert_eq!(
            value_alias_line("x ; y ; z ; a b  # c"),
            Some(("x", "y", "z", Some("a b  ")))
        );
        assert_eq!(value_alias_line("  x;y;z"), Some(("x", "y", "z", None)));
        assert_eq!(value_alias_line("x ; y"), None);
        assert_eq!(value_alias_line("# x ; y ; z"), None);
    }

    #[test]
    fn alias_line_forms() {
        // ` *([A-Za-z_]+) *; *([A-Za-z_]+)(?: *; *([A-Za-z_]+))?`
        assert_eq!(
            alias_line("cjkAccountingNumeric     ; kAccountingNumeric"),
            Some(("cjkAccountingNumeric", "kAccountingNumeric", None))
        );
        assert_eq!(alias_line("a ; b ; c"), Some(("a", "b", Some("c"))));
        assert_eq!(alias_line("a ; b ; 3"), Some(("a", "b", None)));
        assert_eq!(alias_line("a ; 3"), None);
        assert_eq!(alias_line("# a ; b"), None);
    }
}
