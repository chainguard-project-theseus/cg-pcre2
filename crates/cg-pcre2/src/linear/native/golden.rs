//! The emitted code's bytes, held to committed digests (`golden.txt`, one
//! line per program and kind): a change that moves any word the emitters
//! make for the corpus fails here. The neutral layer's refactors keep the aarch64 bytes (docs/jit.md
//! section 2.5), and this is how each one shows it.
//!
//! For every corpus pattern (`tests::corpus`) and every bench pattern
//! (bench/consumers, and the [`BENCH`] rows), it emits the anchored
//! one-pass code (`emit::encode`), the find code (`emit::encode_find`),
//! each dense program's code (`lower_dense`, every start kind), the
//! backtracking code with its class map and data (`btemit::emit`) and the
//! find code the mapper gets (`find_code`, over the program or its
//! `scan_ordered` renaming, with that program's class map), and
//! hashes each program's output of each kind (a dense program's twelve
//! start kinds into one digest). It also reads every word
//! back through the decoder and the neutral layer (`op::lift`, then
//! `op::a64`), and checks it is the same word, that the words group into
//! operations with each vector operation of more than one word whole and
//! every branch to an operation's first word (`op::land`), and that the
//! operations keep the flags rule (`op::nflags_ok`).
//!
//! `CG_PCRE2_JIT_BYTES=FILE` writes each program's digest and words to FILE,
//! so two trees' code can be compared word for word with `diff`. After a
//! change that is meant to move the bytes, the failure prints the lines
//! of `golden.txt` that moved, and `CG_PCRE2_GOLDEN=FILE` writes the
//! whole file to paste. A line per program means two changes that move
//! different programs' code change different lines (docs/jit.md section
//! 2.5).

// The 64-bit legs of both architectures hold the digests; a 32-bit
// build is not shown to compile the corpus alike.
#![cfg(target_pointer_width = "64")]

use super::super::onepass::OnePass;
use super::btemit;
use super::check::{self, Insn};
use super::emit;
use super::op;
use super::{Program, find_code, lower, lower_dense, scan_ordered};
use crate::options::{CASELESS, CompileOptions, MULTILINE, UTF};
use crate::regex::Regex;

/// Bench rows (the BTK rows, the registry's two shapes, the PHP router,
/// validate and markdown shapes, cg-pcre2-bench's) with their options.
const BENCH: &[(&str, u32)] = &[
    ("(foo)\\Kbar", 0),
    ("(foo)(\\Kbar|baz)", 0),
    ("(\\d++)(\\w)", 0),
    ("(a++)b", 0),
    ("(a\\Kb)", 0),
    ("(\\w+) \\1", 0),
    ("(a+)b\\1", 0),
    ("\\b(\\w+) \\1\\b", 0),
    ("(?<=status=)5\\d\\d\\b", 0),
    ("([0-9a-f]++)(\\w)", 0),
    ("([A-Za-z]++)(\\d)", 0),
    ("(\\w+) \\1", UTF),
    ("(a+)b\\1", UTF),
    (
        "(?i)(?:select|select_[a-z]+)\\s*[(=]\\s*['\"]?[0-9a-z_]{2,}\\s*(?:--|;|\\|)",
        0,
    ),
    ("^/api/v1/users/[0-9]+$", 0),
    ("^/api/v1/([a-z]+)/(\\d+)$", 0),
    ("^/api/v1/([a-z]+)/(\\d+)/comments$", 0),
    ("^/([a-z]+)/([a-z-]+)\\.json$", 0),
    ("^[\\w.+-]+@[\\w-]+(?:\\.[\\w-]+)+$", 0),
    ("^(\\d{4})-(0[1-9]|1[0-2])-(\\d{2})$", 0),
    ("^[a-z_][a-z0-9_]{2,31}$", CASELESS),
    ("\\s*[,;]\\s*|\\s+", 0),
    ("^(?:item|entry)-7-(\\d+)(?:-[a-z]+)?$", 0),
    ("^(#{1,6}) (.*)$", MULTILINE),
    ("^\\s*[-*+] (.+?)$", MULTILINE),
    ("\\*\\*(.+?)\\*\\*", 0),
    ("`([^`]+)`", 0),
    ("(\\w+)@(\\w+)\\.(com|org)", 0),
    ("^(\\d+)-(\\d+)$", 0),
    ("(\\w+\\s?)*\\d$", 0),
    ("[0-9]{4}-[0-9]{2}-[0-9]{2}", 0),
    ("(?i)sherlock|watson", 0),
    ("(?<y>\\d{4})-(?<m>\\d\\d)-(?<d>\\d\\d)", 0),
    ("(\\w+)@(\\w+)", 0),
    ("^[a-z0-9_-]+$", 0),
    ("^(?:[a-z]+ )*[a-z]+$", 0),
    ("^[a-z]+(?:-[a-z]+)*-[0-9]+$", 0),
    ("^(?:[a-z0-9]+\\.)+[a-z]{2,}$", 0),
];

/// FNV-1a, 64 bits: a digest, not a defence.
#[derive(Clone, Copy)]
struct Fnv(u64);

impl Fnv {
    fn new() -> Self {
        Fnv(0xcbf2_9ce4_8422_2325)
    }

    fn bytes(&mut self, b: &[u8]) {
        for &x in b {
            self.0 ^= u64::from(x);
            self.0 = self.0.wrapping_mul(0x0100_0000_01b3);
        }
    }

    fn word(&mut self, w: u32) {
        self.bytes(&w.to_le_bytes());
    }

    fn words(&mut self, ws: &[u32]) {
        self.word(ws.len() as u32);
        for &w in ws {
            self.word(w);
        }
    }
}

/// The kinds of code, in `golden.txt`'s order.
const KINDS: [&str; 5] = ["anchored", "find", "dense", "bt", "mapped"];

/// Each kind's `golden.txt` lines, and the per-program listing when asked
/// for.
struct Golden {
    lines: [String; 5],
    listing: Option<String>,
    words: usize,
}

impl Golden {
    /// One program's `golden.txt` line: its kind, its name and `digest`.
    fn line(&mut self, kind: usize, name: &str, digest: u64) {
        assert!(!name.contains(['\t', '\n']), "{name:?}: a tab or newline");
        self.lines[kind].push_str(&format!("{}\t{name}\t{digest:016x}\n", KINDS[kind]));
    }

    /// The digest of one program's code of kind `kind`, put in the listing.
    fn hash(&mut self, kind: usize, name: &str, parts: &[&[u32]]) -> u64 {
        let mut one = Fnv::new();
        for p in parts {
            one.words(p);
        }
        self.words += parts.iter().map(|p| p.len()).sum::<usize>();
        if let Some(l) = &mut self.listing {
            l.push_str(&format!("{}\t{name}\t{:016x}", KINDS[kind], one.0));
            for p in parts {
                l.push('\t');
                for w in *p {
                    l.push_str(&format!("{w:08x}"));
                }
            }
            l.push('\n');
        }
        one.0
    }

    /// One program's code of kind `kind`: its digest, in the listing and
    /// as its `golden.txt` line.
    fn add(&mut self, kind: usize, name: &str, parts: &[&[u32]]) {
        let d = self.hash(kind, name, parts);
        self.line(kind, name, d);
    }
}

/// Each word of `ws` decodes (`decode` for the linear profile,
/// `decode_bt` for the backtracking one), and the neutral layer's lift of
/// it lowers to the same word.
fn round_trip(ws: &[u32], bt: bool, name: &str) {
    let is: Vec<Insn> = ws
        .iter()
        .enumerate()
        .map(|(q, &w)| {
            let d = if bt {
                check::decode_bt(w)
            } else {
                check::decode(w)
            };
            d.unwrap_or_else(|| panic!("{name}: word {q} ({w:08x}) does not decode"))
        })
        .collect();
    let os: Vec<op::Op> = is.iter().map(|&i| op::lift_exec(i)).collect();
    for (q, (&i, &o)) in is.iter().zip(&os).enumerate() {
        assert_eq!(op::a64_exec(o), i, "{name}: op {q}");
    }
    assert_eq!(op::words(&os), ws, "{name}: words");
    let first = group(&is).unwrap_or_else(|q| {
        panic!("{name}: word {q} is a vector operation's later word outside one")
    });
    if let Some(q) = flags_broken(&os, &first) {
        panic!("{name}: op {q} breaks the flags rule (`op::nflags_ok`)");
    }
}

/// The words of a vector operation of more than one word (`op::a64s`).
fn vwords(o: op::Op) -> Vec<Insn> {
    use op::Op;
    match o {
        Op::VRange { k, exit } => {
            let into = if k == 0 { 4 } else { 1 };
            let n = 17 + 2 * k;
            let mut v = vec![
                Insn::VSub { m: 16 + 2 * k },
                if exit {
                    Insn::VCmhs { i: into, n }
                } else {
                    Insn::VCmhi { i: into, m: n }
                },
            ];
            if k > 0 {
                v.push(if exit { Insn::VOrr } else { Insn::VAnd });
            }
            v
        }
        Op::VMaskNarrow => vec![Insn::Shrn, Insn::FmovX10],
        Op::VFirst => vec![Insn::Rbit, Insn::Clz, Insn::AddX2Lsr],
        _ => vec![op::a64_exec(o)],
    }
}

/// Groups `is` into operations, each vector operation of more than one
/// word whose words are there one, and marks each operation's first word.
/// A vector operation's later word (`op::a64_inner`) outside one is an
/// error, at its index.
fn group(is: &[Insn]) -> Result<Vec<bool>, usize> {
    use op::Op;
    let inner = |i: Insn| {
        matches!(
            i,
            Insn::VCmhs { .. }
                | Insn::VCmhi { .. }
                | Insn::VOrr
                | Insn::VAnd
                | Insn::FmovX10
                | Insn::Clz
                | Insn::AddX2Lsr
        )
    };
    let mut first = vec![false; is.len()];
    let mut q = 0;
    while q < is.len() {
        let cands: Vec<Op> = match is[q] {
            Insn::VSub { m } if (16..=22).contains(&m) && m % 2 == 0 => [true, false]
                .iter()
                .map(|&exit| Op::VRange {
                    k: (m - 16) / 2,
                    exit,
                })
                .collect(),
            Insn::Shrn => vec![Op::VMaskNarrow],
            Insn::Rbit => vec![Op::VFirst],
            _ => vec![],
        };
        let n = cands
            .into_iter()
            .map(vwords)
            .find(|w| is[q..].starts_with(w))
            .map_or(1, |w| w.len());
        if n == 1 && inner(is[q]) {
            return Err(q);
        }
        first[q] = true;
        q += n;
    }
    Ok(first)
}

/// The first operation of `os` that breaks the flags rule
/// (`op::nflags_ok`): a `Br` not after a writer of the flags through
/// `Br`s alone, or a branch to a `Br` or to a word `first` does not mark.
fn flags_broken(os: &[op::Op], first: &[bool]) -> Option<usize> {
    use op::Op;
    let sets = |o: Op| {
        matches!(
            o,
            Op::CmpPosLen
                | Op::CmpWImm { .. }
                | Op::CmpTemps
                | Op::CmpReg { .. }
                | Op::CmpLeft16
                | Op::CmpEndNone
                | Op::ChargeHeap { .. }
                | Op::ChargeCalls { .. }
        )
    };
    let field = |imm: u32, bits: u32| {
        let v = i64::from(imm);
        if v >= 1 << (bits - 1) {
            v - (1 << bits)
        } else {
            v
        }
    };
    let is_br = |q: usize, d: i64| {
        isize::try_from(d)
            .ok()
            .and_then(|d| q.checked_add_signed(d))
            .is_some_and(|t| {
                matches!(os.get(t), Some(Op::Br { .. })) || first.get(t).is_some_and(|f| !f)
            })
    };
    for (q, &o) in os.iter().enumerate() {
        if matches!(o, Op::Br { .. })
            && (q == 0 || !(sets(os[q - 1]) || matches!(os[q - 1], Op::Br { .. })))
        {
            return Some(q);
        }
        let target = match o {
            Op::Jump { imm } => Some(field(imm, 26)),
            Op::Br { imm, .. }
            | Op::BrPos { imm, .. }
            | Op::BrW { imm, .. }
            | Op::BrX { imm, .. } => Some(field(imm, 19)),
            _ => None,
        };
        if target.is_some_and(|d| is_br(q, d)) {
            return Some(q);
        }
    }
    None
}

/// The find code the mapper gets for `t` ([`find_code`]), added to `g`
/// with its program's class map: the code over `p`, `t` lowered, or over
/// its [`scan_ordered`] renaming when there is one and its code is no
/// larger ([`super::smaller_find`]). On aarch64 it is also `find_code`'s
/// own, word for word, so this choice cannot drift from the mapper's;
/// elsewhere `find_code` has no encoder, and the choice made here holds
/// the digest alike.
fn emit_mapped(g: &mut Golden, t: &OnePass, p: &Program, name: &str) {
    let find = |x: &Program| {
        emit::encode_find(x, emit::plan_find(x)?)
            .map(|(ws, heads, ret, tried, _)| (ws, heads, ret, tried))
    };
    let fp = find(p);
    let chosen = match scan_ordered(p) {
        Some(q) => match (find(&q), fp) {
            (Some(b), Some(a)) if b.0.len() > a.0.len() => Some((p.clone(), a)),
            (Some(b), _) => Some((q, b)),
            (None, a) => a.map(|a| (p.clone(), a)),
        },
        None => fp.map(|a| (p.clone(), a)),
    };
    if cfg!(target_arch = "aarch64") {
        let made = find_code(t, None).map(|e| {
            let ws: Vec<u32> = e
                .bytes()
                .chunks(4)
                .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
                .collect();
            (
                e.prog().clone(),
                (ws, e.heads().to_vec(), e.ret(), e.tried()),
            )
        });
        assert_eq!(made, chosen, "{name}: the mapper's find code");
    }
    let Some((prog, (ws, heads, ret, tried))) = chosen else {
        return;
    };
    round_trip(&ws, false, name);
    let classes: Vec<u32> = prog.classes.iter().map(|&c| u32::from(c)).collect();
    g.add(
        4,
        name,
        &[&ws, &heads, &[ret as u32, tried as u32], &classes],
    );
}

/// Every program the emitters make for `re`, added to `g`.
fn emit_all(g: &mut Golden, re: &Regex, name: &str) {
    if let Some(lin) = re.program().linear() {
        if let Some(t) = lin.onepass_table() {
            let p = lower(t).unwrap_or_else(|| panic!("{name}: lowering refused"));
            if let Some((ws, heads, _)) = emit::encode(&p) {
                round_trip(&ws, false, name);
                g.add(0, name, &[&ws, &heads]);
            }
            if let Some(x) = emit::plan_find(&p)
                && let Some((ws, heads, ret, tried, _)) = emit::encode_find(&p, x)
            {
                round_trip(&ws, false, name);
                g.add(1, name, &[&ws, &heads, &[ret as u32, tried as u32]]);
            }
            emit_mapped(g, t, &p, name);
        }
        if let Some(built) = lin.regex()
            && let Some(d) =
                super::super::dense::build(&built.hir, lin.facts.newline, lin.facts.synthetic)
        {
            // One line for the program: each start kind's digest, after
            // the kind, hashed in turn.
            let mut all = Fnv::new();
            let mut any = false;
            for k in 0..12 {
                if let Some(p) = lower_dense(&d.fwd, k, d.newline)
                    && let Some((ws, heads, _)) = emit::encode(&p)
                {
                    round_trip(&ws, false, name);
                    let one = g.hash(2, &format!("{name} dense {k}"), &[&ws, &heads]);
                    all.word(k as u32);
                    all.bytes(&one.to_le_bytes());
                    any = true;
                }
            }
            if any {
                g.line(2, name, all.0);
            }
        }
    }
    if let Some(vm) = re.program().vm()
        && vm.memo_plan().points() == 0
        && super::btvalidate::utf_looks_x(vm.as_program())
        && let Some((c, ..)) =
            btemit::emit(vm.as_program(), super::btscope::ctx_of(vm.as_program()))
    {
        round_trip(&c.words, true, name);
        let classes: Vec<u32> = c.classes.iter().map(|&u| u32::from(u)).collect();
        let data: Vec<u32> = c
            .data
            .iter()
            .flat_map(|&d| [d as u32, (d >> 32) as u32])
            .collect();
        g.add(
            3,
            name,
            &[
                &c.words,
                &classes,
                &data,
                &[c.nclasses, c.nsites, c.slots, c.regs, u32::from(c.bail)],
            ],
        );
    }
}

/// The emitted code for the corpus and the bench patterns is the code
/// `golden.txt` records, word for word, and every word round-trips through
/// the neutral layer.
#[test]
fn the_emitted_code_is_the_golden_code() {
    let mut g = Golden {
        lines: Default::default(),
        listing: std::env::var_os("CG_PCRE2_JIT_BYTES").map(|_| String::new()),
        words: 0,
    };
    super::tests::corpus(|re, _, name| emit_all(&mut g, re, name));
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../bench/consumers/");
    for file in [
        "grep/patterns.txt",
        "git-grep/patterns.txt",
        "nginx/routes.txt",
    ] {
        let text = std::fs::read_to_string(format!("{root}{file}")).unwrap();
        for line in text
            .lines()
            .filter(|l| !l.starts_with('#') && !l.is_empty())
        {
            let fields: Vec<&str> = line.splitn(2, '\t').collect();
            let Some(pat) = fields.get(1) else { continue };
            let opts = if fields[0] == "~*" { CASELESS } else { 0 };
            let Ok(re) = Regex::new_tiered_up(pat.as_bytes(), &CompileOptions::with_options(opts))
            else {
                continue;
            };
            emit_all(&mut g, &re, &format!("{file}: {pat}"));
        }
    }
    for &(pat, opts) in BENCH {
        let re = Regex::new_tiered_up(pat.as_bytes(), &CompileOptions::with_options(opts))
            .unwrap_or_else(|e| panic!("{pat}: {e:?}"));
        emit_all(&mut g, &re, &format!("bench: {pat}"));
    }
    if let (Some(path), Some(l)) = (std::env::var_os("CG_PCRE2_JIT_BYTES"), &g.listing) {
        std::fs::write(path, l).unwrap();
    }
    let got: String = g.lines.concat();
    let file = include_str!("golden.txt");
    let (header, wanted): (Vec<&str>, Vec<&str>) = file
        .lines()
        .filter(|l| !l.is_empty())
        .partition(|l| l.starts_with('#'));
    if let Some(path) = std::env::var_os("CG_PCRE2_GOLDEN") {
        let head: String = header.iter().map(|l| format!("{l}\n")).collect();
        std::fs::write(path, head + &got).unwrap();
    }
    eprintln!("{} words emitted", g.words);
    let got: Vec<&str> = got.lines().collect();
    if got != wanted {
        // The lines each side has more of, in order.
        let mut counts = std::collections::BTreeMap::<&str, isize>::new();
        for l in &got {
            *counts.entry(l).or_default() += 1;
        }
        for l in &wanted {
            *counts.entry(l).or_default() -= 1;
        }
        let only = |side: &[&str], sign: isize| -> Vec<String> {
            let mut left = counts.clone();
            side.iter()
                .filter(|l| {
                    let c = left.get_mut(*l).unwrap();
                    let more = *c * sign > 0;
                    if more {
                        *c -= sign;
                    }
                    more
                })
                .map(|l| format!("{l}\n"))
                .collect()
        };
        let (add, drop) = (only(&got, 1), only(&wanted, -1));
        let shown = |ls: &[String]| -> String {
            let mut s: String = ls.iter().take(200).cloned().collect();
            if ls.len() > 200 {
                s.push_str(&format!("... and {} more\n", ls.len() - 200));
            }
            s
        };
        panic!(
            "emitted code differs from golden.txt: {} lines to add, {} to drop{}; \
             CG_PCRE2_GOLDEN=FILE writes the whole file to paste\n\
             lines to add:\n{}lines to drop:\n{}",
            add.len(),
            drop.len(),
            if add.is_empty() && drop.is_empty() {
                " (the order moved)"
            } else {
                ""
            },
            shown(&add),
            shown(&drop),
        );
    }
}
