// The checks of what `build_table` proves, as oracles: every table it
// makes, from the corpus's NFAs and from mutants of them, passes them.

use super::*;
use crate::options::{CASELESS, CompileOptions, DOTALL, EXTENDED, MULTILINE, UTF};
use crate::regex::Regex;

/// Patterns with one-pass tables, as the PHP corpus shapes them.
const SHAPES: &[(&[u8], u32)] = &[
    (
        br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
        MULTILINE,
    ),
    (br"^(?:item|entry)-7-(\d+)(?:-[a-z]+)?$", 0),
    (br"\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}", 0),
    (br"(\s+|[{}()\[\];,=>.$-])", 0),
    (br"\[([^\]]+)\]\(([^)]+)\)", 0),
    (br"^## (.*)$", MULTILINE),
    (
        br"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$",
        0,
    ),
    (
        br"^([0-9a-f]{8})-([0-9a-f]{4})-([0-9a-f]{4})-([0-9a-f]{4})-([0-9a-f]{12})$",
        CASELESS,
    ),
    (br"\b(\w+)\B(x)", 0),
    (br"^([a-f]{0,12})-(\d+)$", 0),
];

/// Each compiled pattern of the shapes and of upstream's testinput 1, 2,
/// 4 and 5 (with the options modelled).
fn corpus(mut each: impl FnMut(&Regex, &str)) {
    for &(p, o) in SHAPES {
        let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
        each(&re, &String::from_utf8_lossy(p));
    }
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            let mut modelled = true;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "utf" => UTF,
                    _ => {
                        modelled = false;
                        0
                    }
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            if !modelled {
                continue;
            }
            if let Ok(re) = Regex::new_tiered_up(pattern, &CompileOptions::with_options(options)) {
                each(&re, &format!("testinput{file}:{}", block.line));
            }
        }
    }
}

/// The NFAs the tables are built from: the VM program's read and the meta
/// engine's.
fn reads(mut each: impl FnMut(&Read, u8, &str)) {
    corpus(|re, name| {
        let Some(lin) = re.program().linear() else {
            return;
        };
        let newline = lin.facts.newline;
        if let Some(read) = lin.vm_nfa().as_ref() {
            each(read, newline, &format!("{name} (vm)"));
        }
        if let Some(built) = lin.regex() {
            if built.hir.properties().explicit_captures_len() > 0 {
                if let Some(read) = nfa_of(&built.hir, newline) {
                    each(&read, newline, &format!("{name} (meta)"));
                }
            }
        }
    });
}

/// What `build_table` proves of `op`, built from `nodes` at `start` with
/// `ids`, checked.
fn oracle(op: &OnePass, nodes: &[Node], ids: &[usize], start: usize, name: &str) {
    assert!(op.check(), "{name}: check: got = false, wanted = true");
    assert!(
        crate::linear::onepass_walk::validate(op, nodes, ids, start),
        "{name}: validate: got = false, wanted = true"
    );
}

fn clone_node(n: &Node) -> Node {
    match n {
        Node::Ranges(v) => Node::Ranges(v.clone()),
        Node::Look(r, x) => Node::Look(*r, *x),
        Node::Union(v) => Node::Union(v.clone()),
        Node::Capture(s, x) => Node::Capture(*s, *x),
        Node::Fail => Node::Fail,
        Node::Match => Node::Match,
    }
}

/// A deterministic generator (xorshift).
fn next(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

/// `read` with one random change: a range's end or target, an
/// overlapping range, a unit's class, a union's order, a capture's slot
/// or a look.
fn mutant(read: &Read, seed: &mut u64) -> Read {
    let (nodes, start, classes, slots) = read;
    let mut nodes: Vec<Node> = nodes.iter().map(clone_node).collect();
    let mut classes = *classes;
    let n = nodes.len();
    let r = next(seed);
    let i = (r as usize >> 8) % n;
    let b = (r >> 32) as u8;
    let to = ((r >> 44) as usize) % n;
    match r % 6 {
        0 => {
            classes[b as usize] =
                ((r >> 48) as u8) % (classes.iter().max().unwrap().saturating_add(2));
        }
        1 => {
            let a = ((r >> 52) as u8) as usize;
            classes[a] = classes[b as usize];
        }
        _ => match &mut nodes[i] {
            Node::Ranges(v) if !v.is_empty() => {
                let j = (r as usize >> 20) % v.len();
                match r % 4 {
                    0 => {
                        if r & 64 == 0 {
                            v[j].0 = b.min(v[j].1)
                        } else {
                            v[j].1 = b.max(v[j].0)
                        }
                    }
                    1 => v[j].2 = to,
                    _ => {
                        let (lo, hi) = if b <= v[j].1 {
                            (b, v[j].1)
                        } else {
                            (v[j].1, b)
                        };
                        if r & 128 == 0 {
                            v.insert(j, (lo, hi, to))
                        } else {
                            v.push((lo, hi, to))
                        }
                    }
                }
            }
            Node::Union(v) if v.len() > 1 => {
                if r & 64 == 0 {
                    let last = v.len() - 1;
                    v.swap(0, last)
                } else {
                    v[0] = to
                }
            }
            Node::Capture(s, x) => {
                if r & 64 == 0 {
                    *s = 2 + ((r >> 50) as usize) % 8
                } else {
                    *x = to
                }
            }
            Node::Look(l, x) => {
                if r & 64 == 0 {
                    *l = 1 << ((r >> 50) % 8)
                } else {
                    *x = to
                }
            }
            _ => {}
        },
    }
    (nodes, *start, classes, *slots)
}

#[test]
fn corpus_tables_pass_the_checks() {
    let mut tables = 0;
    reads(|(nodes, start, classes, slots), newline, name| {
        if let Some((op, ids)) = build_table(nodes, *start, *classes, *slots, newline) {
            oracle(&op, nodes, &ids, *start, name);
            tables += 1;
        }
    });
    assert!(tables > 100, "tables: got = {tables}, wanted = over 100");
}

#[test]
fn mutant_tables_pass_the_checks() {
    let muts: usize = std::env::var("ONEPASS_MUTANTS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(40);
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let (mut tried, mut built) = (0, 0);
    reads(|read, newline, name| {
        for m in 0..muts {
            let (nodes, start, classes, slots) = mutant(read, &mut seed);
            tried += 1;
            if let Some((op, ids)) = build_table(&nodes, start, classes, slots, newline) {
                oracle(&op, &nodes, &ids, start, &format!("{name}: mutant {m}"));
                built += 1;
            }
        }
    });
    eprintln!("mutant tables: {built} built of {tried}");
    assert!(
        built > 1000,
        "mutant tables built: got = {built}, wanted = over 1000"
    );
}

/// A table whose start closure is longer than `validate`'s
/// `CLOSURE_ROUNDS`, which `validate` refuses and `build_table` proves:
/// a pattern written as thousands of looks before its group (a repeat of
/// them would not do, as `Hir::repetition` caps a zero-width repeat at
/// one). The pattern's anchored capture searches build the table and run
/// it, and every search answers as the VM.
#[test]
fn tables_past_validate_s_closure_rounds_answer_as_the_vm() {
    use crate::options::{ANCHORED, CG_PCRE2_EXTRA_NO_LINEAR};
    use crate::{MatchOptions, MatchState, MatchStatus};
    // The searches are to run the one-pass table, which CAP's group-0
    // searches skip on these patterns.
    crate::linear::cap_off_for_tests();
    let patterns = [
        (format!("{}(a)", r"\b".repeat(17_000)), 0),
        (format!("{}(a)", r"\b^".repeat(9_000)), MULTILINE),
    ];
    let subjects: [&[u8]; 6] = [b"a", b"ba", b"x a", b"b\na", b"\naa", b"a-a"];
    for (p, o) in &patterns {
        let name = &p[p.len() - 12..];
        let re = Regex::new_tiered_up(p.as_bytes(), &CompileOptions::with_options(*o)).unwrap();
        let vm = Regex::new_tiered_up(
            p.as_bytes(),
            &CompileOptions {
                extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
                ..CompileOptions::with_options(*o)
            },
        )
        .unwrap();
        let lin = re.program().linear().unwrap();
        let built = lin.regex().unwrap();
        let (nodes, start, classes, slots) = nfa_of(&built.hir, lin.facts.newline).unwrap();
        let (op, ids) = build_table(&nodes, start, classes, slots, lin.facts.newline)
            .unwrap_or_else(|| panic!("...{name}: build_table: got = None, wanted = a table"));
        assert!(
            !crate::linear::onepass_walk::validate(&op, &nodes, &ids, start),
            "...{name}: validate: got = true, wanted = false (past CLOSURE_ROUNDS)"
        );
        let mut matched = 0;
        for s in subjects {
            for at in 0..=s.len() {
                for options in [0, ANCHORED] {
                    let mo = MatchOptions {
                        options,
                        ..MatchOptions::default()
                    };
                    let (mut got_ov, mut want_ov) = ([usize::MAX; 4], [usize::MAX; 4]);
                    let got = re
                        .match_at(s, at, &mo, &mut MatchState::new(), &mut got_ov)
                        .map(|m| m.status)
                        .map_err(|e| e.code);
                    let want = vm
                        .match_at(s, at, &mo, &mut MatchState::new(), &mut want_ov)
                        .map(|m| m.status)
                        .map_err(|e| e.code);
                    assert_eq!(
                        (got, got_ov),
                        (want, want_ov),
                        "...{name} on {s:?} at {at}, options {options:#x}: (status, ovector): linear, VM"
                    );
                    if matches!(got, Ok(st) if st != MatchStatus::NoMatch) {
                        matched += 1;
                    }
                }
            }
        }
        assert!(
            matched > 8,
            "...{name}: matches: got = {matched}, wanted = over 8"
        );
        assert_eq!(
            built.onepass.get().map(Option::is_some),
            Some(true),
            "...{name}: the searches' one-pass table: got = none, wanted = built"
        );
    }
}
