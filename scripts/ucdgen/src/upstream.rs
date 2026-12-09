//! `--check-upstream DIR`: decodes src/pcre2_ucd.c, src/pcre2_ucp.h and
//! src/pcre2_ucptables_inc.h of a PCRE2 10.49 source tree and fails unless
//! every code point's properties and every property name agree with ours.

use crate::{Data, MAX_UNICODE, NameEntry, Result, UCD_VERSION};
use std::path::Path;

fn read(tree: &Path, name: &str) -> Result<String> {
    let path = tree.join("src").join(name);
    std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))
}

/// The body of `PRIV(name)[] = { ...\n};` after its first line, with the
/// C comments removed.
fn c_array(src: &str, name: &str) -> Result<String> {
    let head = format!("PRIV({name})[] = {{");
    let start = src
        .find(&head)
        .ok_or_else(|| format!("no {name} in pcre2_ucd.c"))?;
    let rest = &src[start..];
    let body = &rest[rest.find('\n').ok_or("truncated array")? + 1..];
    let body = &body[..body.find("\n};").ok_or("unterminated array")?];
    let mut out = String::new();
    let mut s = body;
    while let Some(i) = s.find("/*") {
        out.push_str(&s[..i]);
        let end = s[i + 2..].find("*/").ok_or("unterminated comment")?;
        s = &s[i + 2 + end + 2..];
    }
    out.push_str(s);
    Ok(out)
}

/// Every run of ASCII digits in `s`.
fn decimals(s: &str) -> Vec<usize> {
    s.split(|c: char| !c.is_ascii_digit())
        .filter(|t| !t.is_empty())
        .filter_map(|t| t.parse().ok())
        .collect()
}

/// Every `0x...u` literal in `s`.
fn hex_words(s: &str) -> Result<Vec<u32>> {
    let mut out = Vec::new();
    let mut rest = s;
    while let Some(i) = rest.find("0x") {
        let digits = &rest[i + 2..];
        let n = digits
            .bytes()
            .take_while(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(b))
            .count();
        if digits[n..].starts_with('u') {
            out.push(u32::from_str_radix(&digits[..n], 16).map_err(|e| e.to_string())?);
        }
        rest = &digits[n..];
    }
    Ok(out)
}

fn is_word(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// The length of the `\w+` run (ASCII) at the start of `s`.
fn word_run(s: &str) -> usize {
    s.bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count()
}

/// `re.findall(r"^  ucp_(\w+),", s, re.M)`.
fn ucp_names(s: &str) -> Vec<String> {
    s.lines()
        .filter_map(|l| {
            let rest = l.strip_prefix("  ucp_")?;
            let n = word_run(rest);
            (n > 0 && rest[n..].starts_with(',')).then(|| rest[..n].to_string())
        })
        .collect()
}

/// `re.findall(r"ucp_(\w+),", s)`: anywhere in `s`, not only at a line's
/// start.
fn ucp_words(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = s;
    while let Some(i) = rest.find("ucp_") {
        let after = &rest[i + 4..];
        let n = word_run(after);
        if n > 0 && after[n..].starts_with(',') {
            out.push(after[..n].to_string());
            rest = &after[n + 1..];
        } else {
            rest = after;
        }
    }
    out
}

pub(crate) fn check(d: &Data, names: &[NameEntry], tree: &Path) -> Result<()> {
    let ucd = read(tree, "pcre2_ucd.c")?;
    // Skip the dummy !SUPPORT_UNICODE tables.
    let src = &ucd[ucd.find("#else").ok_or("no #else in pcre2_ucd.c")?..];
    if !src.contains(&format!("unicode_version) = \"{UCD_VERSION}\"")) {
        return Err(format!("pcre2_ucd.c is not UCD {UCD_VERSION}"));
    }
    let block: usize = {
        let i = src.find("block size: ").ok_or("no block size")? + "block size: ".len();
        let n = src[i..].bytes().take_while(u8::is_ascii_digit).count();
        if !src[i + n..].starts_with('.') {
            return Err("bad block size".into());
        }
        src[i..i + n].parse().map_err(|_| "bad block size")?
    };
    let records: Vec<Vec<i64>> = {
        let body = c_array(src, "ucd_records")?;
        let mut out = Vec::new();
        let mut rest = body.as_str();
        while let Some(i) = rest.find('{') {
            let end = rest[i..].find('}').ok_or("unterminated record")?;
            let fields = rest[i + 1..i + end]
                .split(',')
                .filter(|x| !x.trim().is_empty())
                .map(|x| {
                    x.trim()
                        .parse()
                        .map_err(|_| format!("bad record field {x:?}"))
                })
                .collect::<Result<Vec<i64>>>()?;
            out.push(fields);
            rest = &rest[i + end + 1..];
        }
        out
    };
    let stage1 = decimals(&c_array(src, "ucd_stage1")?);
    let stage2 = decimals(&c_array(src, "ucd_stage2")?);
    let scx_words = hex_words(&c_array(src, "ucd_script_sets")?)?;
    let bool_words = hex_words(&c_array(src, "ucd_boolprop_sets")?)?;

    let bits = |words: &[u32], off: usize, n: usize| -> Vec<usize> {
        (0..n * 32)
            .filter(|&i| {
                words
                    .get(off + i / 32)
                    .is_some_and(|w| w >> (i % 32) & 1 != 0)
            })
            .collect()
    };
    let [script, category, gcb, bidi, scx, bool_of] = &d.per_cp;
    for c in 0..MAX_UNICODE {
        let r = stage1
            .get(c / block)
            .and_then(|b| stage2.get(b * block + c % block))
            .and_then(|&i| records.get(i))
            .filter(|r| r.len() >= 7)
            .ok_or_else(|| format!("U+{c:04X}: no upstream record"))?;
        // The fields compared are never negative; one that is cannot match.
        let u = |k: usize| usize::try_from(r[k]).unwrap_or(usize::MAX);
        let up = (
            u(0),
            u(1),
            u(2),
            u(5) >> 11,
            bits(&scx_words, u(5) & 0x3FF, d.scx_words),
            bits(&bool_words, u(6), d.bool_words),
        );
        let ours = (
            script[c],
            category[c],
            gcb[c],
            bidi[c],
            d.scx_sets[scx[c]].clone(),
            d.bool_sets[bool_of[c]].clone(),
        );
        if up != ours {
            return Err(format!("U+{c:04X}: upstream {up:?}, ours {ours:?}"));
        }
    }

    let hdr = read(tree, "pcre2_ucp.h")?;
    let scripts_at = hdr.find("script identifications").ok_or("no script list")?;
    let want_scripts: Vec<String> = ucp_names(&hdr[scripts_at..])
        .into_iter()
        .filter(|s| s != "Script_Count")
        .collect();
    if want_scripts != d.scripts {
        return Err("script order differs from pcre2_ucp.h".into());
    }
    let b0 = hdr
        .find("These are Boolean properties")
        .ok_or("no Boolean list")?;
    let b1 = hdr.find("ucp_Bprop_Count").ok_or("no ucp_Bprop_Count")?;
    if ucp_words(&hdr[b0..b1]) != d.bool_props {
        return Err("Boolean property list differs from pcre2_ucp.h".into());
    }

    let tab = read(tree, "pcre2_ucptables_inc.h")?;
    let up = name_table(&tab)?;
    let ours: Vec<(String, String, Option<String>)> = names
        .iter()
        .map(|(n, pt, v)| (n.clone(), pt.to_string(), v.clone()))
        .collect();
    if up != ours {
        return Err("property name table differs from pcre2_ucptables_inc.h".into());
    }
    eprintln!(
        "upstream check: {MAX_UNICODE} code points, {} names agree",
        names.len()
    );
    Ok(())
}

/// pcre2_ucptables_inc.h's name table: each name's spelling, property
/// type and value, in the table's order.
fn name_table(tab: &str) -> Result<Vec<(String, String, Option<String>)>> {
    let mut strings = std::collections::HashMap::new();
    let mut order = Vec::new();
    let mut entries = Vec::new();
    for line in tab.lines() {
        if let Some((name, value)) = string_define(line) {
            strings.insert(name, value);
        } else if let Some(name) = string_order(line) {
            order.push(name);
        } else if let Some(entry) = table_entry(line) {
            entries.push(entry);
        }
    }
    if order.len() != entries.len() {
        return Err("property name table differs from pcre2_ucptables_inc.h".into());
    }
    order
        .iter()
        .zip(&entries)
        .map(|(o, (pt, v))| {
            let s = strings.get(o).ok_or_else(|| format!("no STRING_{o}0"))?;
            Ok((s.clone(), pt.clone(), v.clone()))
        })
        .collect()
}

/// `^#define STRING_(\w+)0 (.*) "\\0"$`: the name and its spelling, each
/// `STR_x` token as `x` and `STR_AMPERSAND` as `&`.
fn string_define(line: &str) -> Option<(String, String)> {
    let rest = line.strip_prefix("#define STRING_")?;
    let (token, value) = rest.split_once(' ')?;
    let name = token.strip_suffix('0').filter(|n| is_word(n))?;
    let value = value.strip_suffix(" \"\\0\"")?;
    let s = value
        .split_whitespace()
        .map(|t| {
            if t == "STR_AMPERSAND" {
                "&"
            } else {
                t.get(4..).unwrap_or("")
            }
        })
        .collect();
    Some((name.to_string(), s))
}

/// `^  STRING_(\w+)0;?$`: a name in the table's order.
fn string_order(line: &str) -> Option<String> {
    let rest = line.strip_prefix("  STRING_")?;
    let rest = rest.strip_suffix(';').unwrap_or(rest);
    let name = rest.strip_suffix('0').filter(|n| is_word(n))?;
    Some(name.to_string())
}

/// `^  \{ *\d+, (PT_\w+), (?:ucp_(\w+)|0) \},?$`: a table entry's
/// property type and value.
fn table_entry(line: &str) -> Option<(String, Option<String>)> {
    let rest = line.strip_prefix("  {")?;
    let rest = rest.strip_suffix(',').unwrap_or(rest);
    let rest = rest.strip_suffix(" }")?.trim_start_matches(' ');
    let n = rest.bytes().take_while(u8::is_ascii_digit).count();
    let rest = rest[n..].strip_prefix(", ").filter(|_| n > 0)?;
    let (pt, value) = rest.split_once(", ")?;
    if !pt.starts_with("PT_") || !is_word(&pt[3..]) {
        return None;
    }
    let value = match value.strip_prefix("ucp_") {
        Some(v) if is_word(v) => Some(v.to_string()),
        None if value == "0" => None,
        _ => return None,
    };
    Some((pt.to_string(), value))
}

// The --check-upstream parsers are hand-written equivalents of the
// regular expressions the derivation was first written with (some shown
// in the tests' comments). These tests run them on lines from PCRE2
// 10.49's sources and on their edge cases.
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn c_array_body_without_comments() {
        let src = "x\nconst uint8_t PRIV(foo)[] = { /* head */\n 1, /* a */ 2,\n 3\n};\nrest";
        assert_eq!(c_array(src, "foo").unwrap(), " 1,  2,\n 3");
        assert_eq!(decimals(&c_array(src, "foo").unwrap()), [1, 2, 3]);
        assert!(c_array(src, "bar").is_err());
        assert!(c_array("PRIV(foo)[] = {\n 1, /* open\n};", "foo").is_err());
    }

    #[test]
    fn hex_words_need_the_suffix() {
        assert_eq!(
            hex_words("0x1fu, 0x2u 0x3 0xabu").unwrap(),
            [0x1f, 0x2, 0xab]
        );
        assert_eq!(hex_words("").unwrap(), [] as [u32; 0]);
    }

    #[test]
    fn ucp_names_at_line_start() {
        // `re.findall(r"^  ucp_(\w+),", s, re.M)`
        let s = "/* These are the script identifications. */\n  ucp_Unknown,\n  ucp_Cc,    /* Control */\n  ucp_Script_Count\n ucp_X,\nx  ucp_Y,\n";
        assert_eq!(ucp_names(s), ["Unknown", "Cc"]);
    }

    #[test]
    fn ucp_words_anywhere() {
        // `re.findall(r"ucp_(\w+),", s)`
        let s = "/* These are Boolean properties. */\n  ucp_ASCII,\n  ucp_ASCII_Hex_Digit, ucp_Alphabetic,\n  ucp_Bidi_Control\n";
        assert_eq!(ucp_words(s), ["ASCII", "ASCII_Hex_Digit", "Alphabetic"]);
    }

    #[test]
    fn string_lines() {
        assert_eq!(
            string_define(r#"#define STRING_adlam0 STR_a STR_d STR_l STR_a STR_m "\0""#),
            Some(("adlam".to_string(), "adlam".to_string()))
        );
        assert_eq!(
            string_define(r#"#define STRING_lamp0 STR_l STR_AMPERSAND "\0""#),
            Some(("lamp".to_string(), "l&".to_string()))
        );
        assert_eq!(string_define(r#"#define STRING_adlam STR_a "\0""#), None);
        assert_eq!(string_define("#define STRING_adlam0 STR_a"), None);
        assert_eq!(string_order("  STRING_adlam0"), Some("adlam".to_string()));
        assert_eq!(string_order("  STRING_zzzz0;"), Some("zzzz".to_string()));
        assert_eq!(string_order("  STRING_adlam"), None);
        assert_eq!(string_order(" STRING_adlam0"), None);
    }

    #[test]
    fn table_entry_lines() {
        assert_eq!(
            table_entry("  {   0, PT_SCX, ucp_Adlam },"),
            Some(("PT_SCX".to_string(), Some("Adlam".to_string())))
        );
        assert_eq!(
            table_entry("  {  11, PT_ANY, 0 }"),
            Some(("PT_ANY".to_string(), None))
        );
        assert_eq!(table_entry("  { x, PT_SCX, ucp_Adlam },"), None);
        assert_eq!(table_entry("  {   0, SCX, ucp_Adlam },"), None);
        assert_eq!(table_entry("  {   0, PT_SCX, 1 },"), None);
        assert_eq!(table_entry("  {   0, PT_SCX, ucp_Adlam}"), None);
    }
}

// The decoders on the PCRE2 10.49 sources checked in under tests/upstream
// (the tree --check-upstream reads), against the checked-in tables: a
// decoder that drops or misreads an entry fails here, without the UCD
// downloads.
#[cfg(test)]
mod checked_in {
    use super::*;

    fn repo(path: &str) -> String {
        let p = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(path);
        std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
    }

    #[test]
    fn boolean_list_has_every_property() {
        let hdr = repo("tests/upstream/src/pcre2_ucp.h");
        let b0 = hdr.find("These are Boolean properties").unwrap();
        let b1 = hdr.find("ucp_Bprop_Count").unwrap();
        let tables = repo("crates/cg-pcre2-unicode/src/props_tables.rs");
        let want: usize = tables
            .lines()
            .find_map(|l| l.strip_prefix("pub(crate) const BOOL_PROPS: usize = "))
            .and_then(|v| v.strip_suffix(';')?.parse().ok())
            .unwrap();
        assert_eq!(ucp_words(&hdr[b0..b1]).len(), want);
    }

    #[test]
    fn name_table_matches_names_rs() {
        let up = name_table(&repo("tests/upstream/src/pcre2_ucptables_inc.h")).unwrap();
        let ours: Vec<String> = repo("crates/cg-pcre2-unicode/src/names.rs")
            .lines()
            .filter_map(|l| l.strip_prefix("    (\"")?.split_once('"'))
            .map(|(n, _)| n.to_string())
            .collect();
        assert_eq!(ours.len(), 518);
        let spellings: Vec<&str> = up.iter().map(|(s, _, _)| s.as_str()).collect();
        assert_eq!(spellings, ours);
    }
}
