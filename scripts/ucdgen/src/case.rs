//! The case tables (`crates/cg-pcre2-unicode/src/case_tables.rs`) from
//! CaseFolding.txt and UnicodeData.txt.
//!
//! The "other case" and caseless-set data follow upstream PCRE2 10.49's
//! maint/GenerateUcd.py exactly (design 4.6):
//!
//! - other_case comes from the C and S lines of CaseFolding.txt, plus the
//!   reverse mapping for fold targets that have none of their own;
//! - characters whose other cases form a set of three or more are united
//!   into caseless sets (upstream's ucd_caseless_sets, same order, each
//!   sorted);
//! - a non-ASCII member of a caseless set whose other case is ASCII loses
//!   its other case (U+017F, U+212A), which is what CASELESS_RESTRICT
//!   relies on.
//!
//! The simple upper, lower and title mappings are UnicodeData.txt fields
//! 12, 13 and 14 (an empty title field means the upper mapping). The letter
//! kind (Lu, Ll, other L) is kept only for characters with an other case:
//! upstream's pcre2_substitute case forcing needs nothing more.
//!
//! Layout: a two-stage table of 128-code-point blocks over 0..=0x10FFFF,
//! each entry an index into a list of distinct records.

use super::{MAX_UNICODE, Result, Ucd, fields, header, intern, strip_comment, table, wrap};
use std::collections::HashMap;

const BLOCK_SHIFT: u32 = 7;
const BLOCK_SIZE: usize = 1 << BLOCK_SHIFT;

const KIND_NONE: u8 = 0;
const KIND_LU: u8 = 1;
const KIND_LL: u8 = 2;
const KIND_L: u8 = 3;

/// other_case, upper, lower and title deltas, caseless set index plus one,
/// letter kind.
type CaseKey = (i64, i64, i64, i64, usize, u8);

pub struct CaseData {
    /// Upstream's `ucd_caseless_sets` without the Turkish sets, each sorted.
    sets: Vec<Vec<usize>>,
    /// The distinct records, the all-zero one first.
    records: Vec<CaseKey>,
    stage1: Vec<usize>,
    stage2: Vec<usize>,
}

/// Per code point: other_case delta; the caseless sets (sorted); per code
/// point: set index plus one.
type OtherCase = (Vec<i64>, Vec<Vec<usize>>, Vec<usize>);

/// Upstream's other_case after the caseless-set pass, the sets and each code
/// point's set index plus one.
fn other_case_table(ucd: &Ucd) -> Result<OtherCase> {
    let mut lines = ucd.lines("CaseFolding.txt").peekable();
    let want = format!("# CaseFolding-{}.txt", super::UCD_VERSION);
    let first = lines.peek().copied().unwrap_or("");
    if first != want {
        return Err(format!("CaseFolding.txt: unexpected header {first:?}"));
    }
    let hex = |s: &str| i64::from_str_radix(s, 16).map_err(|e| format!("{s:?}: {e}"));
    let mut other_case = vec![0i64; MAX_UNICODE];
    for line in lines {
        let f = fields(strip_comment(line));
        if f.len() <= 1 || !matches!(f[1], "C" | "S") {
            continue;
        }
        let c = hex(f[0])?;
        let slot = &mut other_case[c as usize];
        if *slot != 0 {
            return Err(format!("multiple rules for other_case[0x{c:X}]"));
        }
        *slot = hex(f[2])? - c;
    }

    let at = |c: usize, d: i64| (c as i64 + d) as usize;
    for c in 0..MAX_UNICODE {
        let d = other_case[c];
        if d != 0 && other_case[at(c, d)] == 0 {
            other_case[at(c, d)] = -d;
        }
    }

    let mut sets: Vec<Vec<usize>> = Vec::new();
    for c in 0..MAX_UNICODE {
        let o = at(c, other_case[c]);
        if other_case[o] != -other_case[c] {
            let t = at(o, other_case[o]);
            let mut appended = false;
            for s in &mut sets {
                if s.contains(&c) || s.contains(&o) || s.contains(&t) {
                    for y in [c, o, t] {
                        if !s.contains(&y) {
                            s.push(y);
                        }
                    }
                    appended = true;
                }
            }
            if !appended {
                sets.push(vec![c, o, t]);
            }
        }
    }

    let mut set_index = vec![0usize; MAX_UNICODE];
    for (i, s) in sets.iter().enumerate() {
        for &x in s {
            set_index[x] = i + 1;
        }
    }

    for s in &sets {
        for &x in s {
            if x > 127 && (x as i64 + other_case[x]) < 128 {
                other_case[x] = 0;
            }
        }
    }

    for s in &mut sets {
        s.sort_unstable();
    }
    Ok((other_case, sets, set_index))
}

/// Per code point: general category, simple upper, lower and title
/// mappings.
type Mappings = (Vec<String>, Vec<usize>, Vec<usize>, Vec<usize>);

fn unicode_data(ucd: &Ucd) -> Result<Mappings> {
    let mut gc = vec![String::from("Cn"); MAX_UNICODE];
    let mut upper: Vec<usize> = (0..MAX_UNICODE).collect();
    let mut lower = upper.clone();
    let mut title = upper.clone();
    let hex = |s: &str| usize::from_str_radix(s, 16).map_err(|e| format!("{s:?}: {e}"));
    let mut range_start = None;
    for line in ucd.lines("UnicodeData.txt") {
        if line.is_empty() {
            continue;
        }
        let f: Vec<&str> = line.split(';').collect();
        if f.len() < 15 {
            return Err(format!("UnicodeData.txt: short line {line:?}"));
        }
        let c = hex(f[0])?;
        if f[1].ends_with(", First>") {
            range_start = Some(c);
            continue;
        }
        if f[1].ends_with(", Last>") {
            let start = range_start
                .take()
                .ok_or_else(|| format!("UnicodeData.txt: {line:?} has no First"))?;
            for g in &mut gc[start..=c] {
                *g = f[2].to_string();
            }
            continue;
        }
        gc[c] = f[2].to_string();
        if !f[12].is_empty() {
            upper[c] = hex(f[12])?;
        }
        if !f[13].is_empty() {
            lower[c] = hex(f[13])?;
        }
        title[c] = if f[14].is_empty() {
            upper[c]
        } else {
            hex(f[14])?
        };
    }
    Ok((gc, upper, lower, title))
}

pub fn build(ucd: &Ucd) -> Result<CaseData> {
    let (other_case, sets, set_index) = other_case_table(ucd)?;
    let (gc, upper, lower, title) = unicode_data(ucd)?;
    let delta = |m: usize, c: usize| m as i64 - c as i64;

    let mut records: Vec<CaseKey> = Vec::new();
    let mut rec_index: HashMap<CaseKey, usize> = HashMap::new();
    intern(&mut rec_index, &mut records, (0, 0, 0, 0, 0, KIND_NONE));
    let entries: Vec<usize> = (0..MAX_UNICODE)
        .map(|c| {
            let kind = if other_case[c] != 0 && gc[c].starts_with('L') {
                match gc[c].as_str() {
                    "Lu" => KIND_LU,
                    "Ll" => KIND_LL,
                    _ => KIND_L,
                }
            } else {
                KIND_NONE
            };
            let rec = (
                other_case[c],
                delta(upper[c], c),
                delta(lower[c], c),
                delta(title[c], c),
                set_index[c],
                kind,
            );
            intern(&mut rec_index, &mut records, rec)
        })
        .collect();

    let mut block_ids: HashMap<&[usize], usize> = HashMap::new();
    let mut stage1 = Vec::new();
    let mut stage2 = Vec::new();
    for block in entries.chunks(BLOCK_SIZE) {
        let n = block_ids.len();
        let b = *block_ids.entry(block).or_insert_with(|| {
            stage2.extend_from_slice(block);
            n
        });
        stage1.push(b);
    }
    if records.len() > 0x100 || stage2.len() / BLOCK_SIZE > 0x100 || sets.len() > 0xFF {
        return Err("a case table no longer fits in u8".into());
    }
    Ok(CaseData {
        sets,
        records,
        stage1,
        stage2,
    })
}

/// `case_tables.rs`: each table an `exec static` equal to an opaque `const`
/// holding its entries (as `gen_tables` emits the property tables), so that
/// `case.rs` can state its lookups' results over the entries.
pub fn gen_tables(d: &CaseData) -> String {
    let mut out = vec![header(), String::new()];
    out.push("use crate::case::CaseRecord;".into());
    // Inside verus! so that verified code can read the tables
    // (verus/README.md).
    out.push("use vstd::prelude::*;".into());
    out.push(String::new());
    out.push("verus! {".into());
    out.push(String::new());
    out.push("/// log2 of the number of code points per stage-2 block.".into());
    out.push(format!(
        "pub(crate) const BLOCK_SHIFT: u32 = {BLOCK_SHIFT};"
    ));
    out.push(String::new());
    caseless_sets(&mut out, &d.sets);
    table(
        &mut out,
        "The distinct records; `STAGE2` entries index this.",
        "RECORDS",
        &format!("[CaseRecord; {}]", d.records.len()),
        d.records
            .iter()
            .map(|&(other, upper, lower, title, set, kind)| {
                format!(
                    "    CaseRecord {{ other: {other}, upper: {upper}, lower: {lower}, \
                     title: {title}, set: {set}, kind: {kind} }},"
                )
            })
            .collect(),
    );
    let numbers = |v: &[usize]| vec![wrap(&v.iter().map(usize::to_string).collect::<Vec<_>>())];
    table(
        &mut out,
        "Block number of each `1 << BLOCK_SHIFT` code points, 0..=0x10FFFF.",
        "STAGE1",
        &format!("[u8; {}]", d.stage1.len()),
        numbers(&d.stage1),
    );
    table(
        &mut out,
        "Record index of each code point within its block.",
        "STAGE2",
        &format!("[u8; {}]", d.stage2.len()),
        numbers(&d.stage2),
    );
    out.push("} // verus!".into());
    out.join("\n") + "\n"
}

/// `CASELESS_SETS`. A `const` cannot hold it for Verus (a slice of an
/// array literal is exec code), so the static's `ensures` ties each set to
/// an opaque `spec fn` holding the members, proved set by set on the
/// literal.
fn caseless_sets(out: &mut Vec<String>, sets: &[Vec<usize>]) {
    let members = |s: &[usize]| -> String {
        let m: Vec<String> = s.iter().map(|x| format!("0x{x:04x}")).collect();
        m.join(", ")
    };
    let n = sets.len();
    out.push("/// Upstream's `ucd_caseless_sets` without the Turkish sets, in upstream's".into());
    out.push("/// order. `CaseRecord::set` is an index into this, plus one.".into());
    out.push("// verus! needs the lifetime written out.".into());
    out.push("#[allow(clippy::redundant_static_lifetimes)]".into());
    out.push(format!(
        "pub(crate) exec static CASELESS_SETS: [&'static [u32]; {n}]"
    ));
    out.push("    ensures".into());
    out.push(format!("        caseless_sets_data().len() == {n},"));
    out.push(format!(
        "        forall|i: int| 0 <= i < {n} ==> (#[trigger] CASELESS_SETS@[i])@ == caseless_sets_data()[i],"
    ));
    out.push("{".into());
    out.push("    let sets: [&'static [u32]; N] = [".replace('N', &n.to_string()));
    out.extend(sets.iter().map(|s| format!("        &[{}],", members(s))));
    out.push("    ];".into());
    out.push("    proof {".into());
    out.push("        reveal(caseless_sets_data);".into());
    for (i, s) in sets.iter().enumerate() {
        out.push(format!(
            "        assert(sets@[{i}]@ =~= seq![{}]);",
            members(s).replace(", ", "u32, ") + "u32"
        ));
    }
    out.push("    }".into());
    out.push("    sets".into());
    out.push("}".into());
    out.push(String::new());
    out.push("/// [`CASELESS_SETS`]'s members, in specifications. Opaque, so that only a".into());
    out.push("/// proof that reveals it carries them.".into());
    out.push("#[verifier::opaque]".into());
    out.push("#[rustfmt::skip]".into());
    out.push("pub(crate) open spec fn caseless_sets_data() -> Seq<Seq<u32>> {".into());
    out.push("    seq![".into());
    out.extend(sets.iter().map(|s| {
        format!(
            "        seq![{}],",
            members(s).replace(", ", "u32, ") + "u32"
        )
    }));
    out.push("    ]".into());
    out.push("}".into());
    out.push(String::new());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ucd(case_folding: &str) -> Ucd {
        Ucd {
            files: HashMap::from([("CaseFolding.txt", case_folding.to_string())]),
        }
    }

    #[test]
    fn kelvin_sign_joins_k_and_loses_its_other_case() {
        let text = "# CaseFolding-17.0.0.txt\n\
                    004B; C; 006B; # LATIN CAPITAL LETTER K\n\
                    212A; C; 006B; # KELVIN SIGN\n\
                    1E9E; F; 0073 0073; # LATIN CAPITAL LETTER SHARP S\n";
        let (other, sets, index) = other_case_table(&ucd(text)).unwrap();
        assert_eq!(sets, [vec![0x4b, 0x6b, 0x212a]]);
        assert_eq!((other[0x4b], other[0x6b], other[0x212a]), (0x20, -0x20, 0));
        assert_eq!((index[0x4b], index[0x6b], index[0x212a]), (1, 1, 1));
        // Full (F) foldings are not simple ones.
        assert_eq!(other[0x1e9e], 0);
    }

    #[test]
    fn case_folding_header_and_duplicates() {
        assert!(other_case_table(&ucd("# CaseFolding-16.0.0.txt\n")).is_err());
        let twice = "# CaseFolding-17.0.0.txt\n0041; C; 0061;\n0041; S; 0062;\n";
        assert!(other_case_table(&ucd(twice)).is_err());
    }
}
