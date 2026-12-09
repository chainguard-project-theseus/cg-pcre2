// Generated subject lengths and indexes are small.
#![allow(clippy::cast_possible_truncation)]

use super::*;
use crate::options::{CASELESS, CompileOptions, DOTALL, EXTENDED, MULTILINE, UTF};
use crate::regex::Regex;

/// [`interpret`] at the program's width ([`Program::width`]), its slots in
/// a [`WIDE`] array (the narrow search's past [`SLOTS`] unset).
fn interp(p: &Program, s: &[u8], at: usize) -> (Option<usize>, [usize; WIDE]) {
    let mut out = [UNSET; WIDE];
    if p.width() == SLOTS {
        let mut o = [UNSET; SLOTS];
        let e = interpret(p, s, at, &mut o);
        out[..SLOTS].copy_from_slice(&o);
        (e, out)
    } else {
        let e = interpret(p, s, at, &mut out);
        (e, out)
    }
}

/// `op.search` at the table's width, its slots in a [`WIDE`] array.
fn op_search(op: &OnePass, s: &[u8], at: usize) -> (Option<usize>, [usize; WIDE]) {
    let mut out = [UNSET; WIDE];
    if op.slots <= SLOTS {
        let mut o = [UNSET; SLOTS];
        let e = op.search(s, at, &mut o);
        out[..SLOTS].copy_from_slice(&o);
        (e, out)
    } else {
        let e = op.search(s, at, &mut out);
        (e, out)
    }
}

/// The PHP corpus shapes (php.md) with a subject each.
pub(super) const PHP: [(&[u8], u32, &[u8]); 8] = [
    (br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#, MULTILINE, b"1.2.3.4 - - [01/Oct/2026:01:02:03 +0000] \"GET /a HTTP/1.1\" 200 512 \"-\"\nx\n5.6.7.8 - - [x] \"P /b c\" 404 1\n"),
    (br"\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}", 0, b"a {{ user|upper }} b {{x}} {{ y| }} {{z }}"),
    (br"(\s+|[{}()\[\];,=>.$-])", 0, b"function f($a, $b) {\n  $a = $b->c[1] + 2;\n}"),
    (br"\[([^\]]+)\]\(([^)]+)\)", 0, b"see [a link](http://x/y) and [b](c d) [e]f"),
    (br"^## (.*)$", MULTILINE, b"# t\n## head one\n\n## two\nx ## no\n"),
    (br"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$", 0, b"https://www.example.org:8080/p/q?x=1"),
    (br"^([0-9a-f]{8})-([0-9a-f]{4})-([0-9a-f]{4})-([0-9a-f]{4})-([0-9a-f]{12})$", CASELESS, b"123e4567-e89b-12d3-a456-426614174000"),
    (br"\b(\w+)\B(x)", 0, b"a bx boxx b_x y"),
];

/// Each one-pass table in the corpus (the PHP shapes and upstream's
/// testinput 1, 2, 4 and 5 with the options modelled), lowered, with its
/// subjects.
pub(super) fn corpus(mut each: impl FnMut(&Regex, &[Vec<u8>], &str)) {
    for (p, o, s) in PHP {
        let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
        each(&re, &[s.to_vec()], &String::from_utf8_lossy(p));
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
            let Ok(re) = Regex::new_tiered_up(pattern, &CompileOptions::with_options(options))
            else {
                continue;
            };
            let utf = options & UTF != 0;
            let subjects: Vec<Vec<u8>> = block
                .subjects
                .iter()
                .filter_map(|s| s.parsed.as_ref().ok()?.encode(utf).ok())
                .filter(|s| s.len() <= 200)
                .collect();
            each(&re, &subjects, &format!("testinput{file}:{}", block.line));
        }
    }
}

/// A deterministic generator (xorshift), for subjects.
fn next(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

/// Subjects made from the corpus subject's own units and the class
/// representatives, so that most classes are reached: `count` of them, up
/// to `max` units.
pub(super) fn mutants(
    op: &OnePass,
    base: &[u8],
    count: usize,
    max: usize,
    seed: &mut u64,
) -> Vec<Vec<u8>> {
    let mut reps: Vec<u8> = Vec::new();
    for c in 0..op.stride {
        if let Some(b) = (0..=255u8).find(|&b| usize::from(op.classes[b as usize]) == c) {
            reps.push(b);
        }
    }
    reps.extend_from_slice(base);
    reps.push(op.newline);
    (0..count)
        .map(|_| {
            let n = (next(seed) as usize) % (max + 1);
            (0..n)
                .map(|_| reps[(next(seed) as usize) % reps.len()])
                .collect()
        })
        .collect()
}

/// S-jit-1's first half: the lowered program answers as the table, at
/// every start of every corpus subject and of mutants of it: the end and
/// every slot.
#[test]
fn program_answers_as_the_table() {
    let mut checked = (0usize, 0usize);
    // The code's words, the blocks with no code, and all blocks.
    let mut sizes = (0usize, 0usize, 0usize);
    let mut seed = 0x9E37_79B9_7F4A_7C15;
    corpus(|re, subjects, name| {
        let Some(lin) = re.program().linear() else {
            return;
        };
        let Some(op) = lin.onepass_table() else {
            return;
        };
        let p = lower(op).unwrap_or_else(|| panic!("{name}: lowering refused"));
        let (words, heads) = a64::encode(&p).unwrap_or_else(|| panic!("{name}: encoding refused"));
        // One head per block; those with code in block order, each inside
        // the code, the start's among them.
        assert_eq!(heads.len(), p.blocks.len(), "{name}: heads");
        let live: Vec<u32> = heads.iter().copied().filter(|&h| h != u32::MAX).collect();
        assert!(
            live.windows(2).all(|h| h[0] < h[1]),
            "{name}: heads in order"
        );
        assert!(
            live.iter().all(|&h| (h as usize) < words.len()),
            "{name}: heads inside the code"
        );
        assert_ne!(
            heads[p.start as usize],
            u32::MAX,
            "{name}: the start has code"
        );
        sizes.0 += words.len();
        sizes.1 += heads.len() - live.len();
        sizes.2 += heads.len();
        checked.0 += 1;
        let mut all: Vec<Vec<u8>> = subjects.to_vec();
        for s in subjects {
            all.extend(mutants(op, s, 40, 24, &mut seed));
        }
        for s in &all {
            for at in 0..=s.len() {
                let (e_want, want) = op_search(op, s, at);
                let (e_got, got) = interp(&p, s, at);
                assert_eq!(
                    e_got,
                    e_want,
                    "{name} on {:?} at {at}",
                    String::from_utf8_lossy(s)
                );
                if e_want.is_some() {
                    assert_eq!(
                        got[..op.slots],
                        want[..op.slots],
                        "{name} slots on {:?} at {at}",
                        String::from_utf8_lossy(s)
                    );
                }
                checked.1 += 1;
            }
        }
    });
    assert!(
        checked.0 > 100 && checked.1 > 100_000,
        "programs and searches: {checked:?}"
    );
    println!(
        "words {}, blocks without code {} of {}",
        sizes.0, sizes.1, sizes.2
    );
}

/// The encoder's instruction forms, against the GNU assembler's encodings
/// (`clang -c -march=armv8.5-a`, 2026-10-28).
#[test]
fn encodings_are_the_assembler_s() {
    let mut classes = [0; 256];
    classes[usize::from(b'a')] = 1;
    let p = Program {
        classes,
        blocks: vec![
            Block {
                run: Vec::new(),
                record: None,
                arms: Vec::new(),
                default: Edge::Stop,
                end: None,
            },
            Block {
                run: vec![0],
                record: Some(Record {
                    looks: LOOK_WORD,
                    saves: 1,
                }),
                arms: vec![(
                    vec![1],
                    Edge::Go {
                        looks: LOOK_START_LINE,
                        saves: 2,
                        wins: true,
                        to: 1,
                    },
                )],
                default: Edge::Stop,
                end: Some(Record {
                    looks: LOOK_END_LINE,
                    saves: 0,
                }),
            },
        ],
        start: 1,
        slots: 2,
        newline: b'\n',
    };
    let (w, heads) = a64::encode(&p).unwrap();
    // Block 0 (the dead state's) is not entered, so it has no code.
    assert_eq!(heads, [u32::MAX, 4]);
    let want: &[u32] = &[
        0xD503245F, // bti c
        0x14000003, // b block 1 (word 4)
        0xAA0603E0, // ret: mov x0, x6
        0xD65F03C0, // ret
        0xEB01005F, // block 1's gate: cmp x2, x1
    ];
    assert_eq!(w[..5], want[..5]);
    // The gate: the first unit's class, to the step for `a` and on to the
    // scan for the run's class.
    assert_eq!(w[5] & 0xFF00_001F, 0x5400_0002, "b.hs end");
    assert_eq!(w[6..9], [0x38626809, 0x386968A9, 0x7100053F]);
    assert_eq!(w[9] & 0xFF00_001F, 0x5400_0000, "b.eq step");
    assert_eq!(
        w[10..13],
        [
            0x14000001, // b scan (the next word)
            0x91000442, // scan: add x2, x2, #1
            0x3DC1C4F0, // ldr q16, [x7, #1808]
        ]
    );
    // Block 1's run: the vector scan (its exit set is `a`, one range).
    for (word, what) in [
        (0x3DC1C4F0, "ldr q16, [x7, #1808]"),
        (0x3DC040F1, "ldr q17, [x7, #256]"),
        (0xCB02002A, "sub x10, x1, x2"),
        (0xF100415F, "cmp x10, #16"),
        (0x3CE26800, "ldr q0, [x0, x2]"),
        (0x6E308401, "sub v1.16b, v0.16b, v16.16b"),
        (0x6E213E24, "cmhs v4.16b, v17.16b, v1.16b"),
        (0x91004042, "add x2, x2, #16"),
        (0x0F0C8485, "shrn v5.8b, v4.8h, #4"),
        (0x9E6600AA, "fmov x10, d5"),
        (0xDAC0014A, "rbit x10, x10"),
        (0xDAC0114A, "clz x10, x10"),
        (0x8B4A0842, "add x2, x2, x10, lsr #2"),
        (0xEB01005F, "cmp x2, x1"),
        (0x38626809, "ldrb w9, [x0, x2]"),
        (0x386968A9, "ldrb w9, [x5, x9]"),
        (0x7100053F, "cmp w9, #1"),
    ] {
        assert!(w.contains(&word), "{what}");
    }
    assert!(w.iter().any(|&x| x & 0xFF00_001F == 0x5400_0003), "b.lo");
    assert!(
        w.iter().any(|&x| x & 0xFF00_001F == 0xB500_000A),
        "cbnz x10"
    );
    // The vector scan's any test is `cbnz x10` on the packed mask; the
    // encoder emits no `umaxv`, `fmov w10` or `cbnz w10`, and the checker
    // reads each as the assembler encodes it (`cbnz w10, .-4` and `cbnz
    // x10, .-4`: the offset field all ones, -1).
    for (word, what, insn) in [
        (0x6E30A885, "umaxv b5, v4.16b", check::Insn::Umaxv),
        (0x1E2600AA, "fmov w10, s5", check::Insn::FmovW10),
        (
            0x35FFFFEA,
            "cbnz w10, .-4",
            check::Insn::CbW {
                r: 10,
                nz: true,
                imm: 0x7_FFFF,
            },
        ),
        (
            0xB5FFFFEA,
            "cbnz x10, .-4",
            check::Insn::CbX {
                r: 10,
                nz: true,
                imm: 0x7_FFFF,
            },
        ),
        (
            0xB400000A,
            "cbz x10, .",
            check::Insn::CbX {
                r: 10,
                nz: false,
                imm: 0,
            },
        ),
    ] {
        assert_eq!(check::decode(word), Some(insn), "{what}");
    }
    assert!(w.contains(&0x91000442), "add x2, x2, #1");
    assert!(w.contains(&0x52800008), "movz w8, #0");
    assert!(w.contains(&0xD100044A), "sub x10, x2, #1");
    assert!(w.contains(&0x386A680A), "ldrb w10, [x0, x10]");
    assert!(w.contains(&0x386A68EA), "ldrb w10, [x7, x10]");
    assert!(w.contains(&0x6B0B015F), "cmp w10, w11");
    assert!(w.contains(&0xF9000062), "str x2, [x3]");
    assert!(w.contains(&0xF940048B), "ldr x11, [x4, #8]");
    assert!(w.contains(&0xF900046B), "str x11, [x3, #8]");
    assert!(w.contains(&0xAA0203E6), "mov x6, x2");
    assert!(w.contains(&0x52800028), "movz w8, #1");
    assert!(w.contains(&0xF9000482), "str x2, [x4, #8]");
    assert!(w.contains(&0x7100295F), "cmp w10, #10");
    // The find program's forms (JF1), in the same program's find code, and
    // each word read back as its form: `decode` ensures the form's `enc` is
    // the word.
    let (fw, _) = a64::encode_find(&p, &find_of(&p), FIND_TRIES).unwrap();
    for (word, what, insn) in [
        (0xB10004DF, "cmn x6, #1", check::Insn::CmnX6),
        (0xAA0203EC, "mov x12, x2", check::Insn::MovX12X2),
        (0xAA0C03E2, "mov x2, x12", check::Insn::MovX2X12),
        (
            0x528001ED,
            "movz w13, #15",
            check::Insn::MovzW13 { imm: 15 },
        ),
        (0x510005AD, "sub w13, w13, #1", check::Insn::SubW13),
        (
            0xF9000086,
            "str x6, [x4]",
            check::Insn::StrPath { t: 6, k: 0 },
        ),
        (
            0xF9000486,
            "str x6, [x4, #8]",
            check::Insn::StrPath { t: 6, k: 1 },
        ),
        (
            0xF900008C,
            "str x12, [x4]",
            check::Insn::StrPath { t: 12, k: 0 },
        ),
    ] {
        assert!(fw.contains(&word), "{what}");
        assert_eq!(check::decode(word), Some(insn), "{what}");
    }
    assert!(
        fw.iter().any(|&x| x & 0xFF00_001F == 0x3400_000D),
        "cbz w13"
    );
    // The encoder emits no `cbnz w13`; the checker's form is the
    // assembler's `cbnz w13, .-4` (the offset field all ones, -1), and
    // `cbz w13, .` its offset 0.
    assert_eq!(
        check::decode(0x35FFFFED),
        Some(check::Insn::CbW {
            r: 13,
            nz: true,
            imm: 0x7_FFFF
        }),
        "cbnz w13"
    );
    assert_eq!(
        check::decode(0x3400000D),
        Some(check::Insn::CbW {
            r: 13,
            nz: false,
            imm: 0
        }),
        "cbz w13"
    );
}

/// A table the lowering refuses: a transition leaves the table.
#[test]
fn lowering_refuses_a_transition_out_of_the_table() {
    let re = Regex::new_tiered_up(b"(a)b", &CompileOptions::with_options(0)).unwrap();
    let op = re.program().linear().unwrap().onepass_table().unwrap();
    let mut bad = OnePass {
        classes: op.classes,
        stride: op.stride,
        start: op.start,
        trans: op.trans.clone(),
        accept: op.accept.clone(),
        runs: op.runs.clone(),
        slots: op.slots,
        newline: op.newline,
        ids: op.ids,
        nfa: op.nfa,
        nfa_start: op.nfa_start,
    };
    assert!(lower(&bad).is_some());
    let t = bad.trans.iter().position(|t| t.state != DEAD).unwrap();
    bad.trans[t].state = u32::try_from(bad.accept.len()).unwrap();
    assert!(lower(&bad).is_none());
}

/// The encoder's words run on S-jit-2's model, as the checker decodes them
/// (`check::decode`): the scalar forms through `scalar::step_x` (proved
/// equal to `check::step`), the vector run's through `lanes`, the loads and
/// stores against the subject, the class table, the word table and the two
/// slot arrays, from the `Entry` ABI's state. The end it returns and the
/// explicit slots it writes.
fn run_words(words: &[u32], p: &Program, s: &[u8], at: usize) -> (Option<usize>, [usize; WIDE]) {
    let (e, out, _) = run_words_path(words, p, s, at);
    (e, out)
}

/// [`run_words`], with the path slots on return.
fn run_words_path(
    words: &[u32],
    p: &Program,
    s: &[u8],
    at: usize,
) -> (Option<usize>, [usize; WIDE], [usize; WIDE]) {
    use super::check::{Insn, decode};
    use super::{lanes, scalar};
    let is: Vec<Insn> = words
        .iter()
        .map(|&w| decode(w).unwrap_or_else(|| panic!("{w:#010x} does not decode")))
        .collect();
    let (mut out, mut path) = ([UNSET; WIDE], [UNSET; WIDE]);
    let mut x = vec![0u64; 32];
    x[1] = s.len() as u64;
    x[2] = at as u64;
    x[6] = u64::MAX;
    let (mut fa, mut fb, mut pc) = (0u64, 0u64, 0i64);
    let mut v: Vec<Vec<u8>> = vec![vec![0u8; 16]; 32];
    let table = &CODE_DATA.0;
    // Each loop passes `at += 1` or `at += 16`, so this bounds a run.
    for _ in 0..64 * (s.len() + 2) * words.len().max(1) {
        let i = is[usize::try_from(pc).expect("the code branches inside itself")];
        let reg = |k: u32| x[k as usize] as usize;
        let ld = match i {
            Insn::LdrbSubject { m, .. } => u64::from(s[reg(m)]),
            Insn::LdrbTable { t, b } => {
                if b == 5 {
                    u64::from(p.classes[reg(t)])
                } else {
                    u64::from(table[reg(t)])
                }
            }
            Insn::LdrSlot { k, .. } => path[k as usize] as u64,
            Insn::FmovW10 => u64::from(lanes::lew16(&v[5])),
            Insn::FmovX10 => lanes::le64_16(&v[5]),
            Insn::Rbit => lanes::rbit(x[10]),
            Insn::Clz => u64::from(lanes::clz(x[10])),
            _ => 0,
        };
        match i {
            Insn::StrX2 { b: 3, k } => out[k as usize] = reg(2),
            Insn::StrX2 { k, .. } => path[k as usize] = reg(2),
            Insn::StrSlot { t, k } => out[k as usize] = reg(t),
            Insn::StrPath { t, k } => path[k as usize] = reg(t),
            Insn::LdrQ => v[0] = s[reg(2)..reg(2) + 16].to_vec(),
            Insn::LdrQTable { d, imm } => {
                v[d as usize] = table[16 * imm as usize..16 * imm as usize + 16].to_vec()
            }
            Insn::VSub { m } => v[1] = lanes::sub16(&v[0], &v[m as usize]),
            Insn::VCmhs { i: d, n } => v[d as usize] = lanes::cmh16(&v[n as usize], &v[1], false),
            Insn::VCmhi { i: d, m } => v[d as usize] = lanes::cmh16(&v[1], &v[m as usize], true),
            Insn::VOrr => v[4] = lanes::logic16(&v[4], &v[1], false),
            Insn::VAnd => v[4] = lanes::logic16(&v[4], &v[1], true),
            Insn::Umaxv => v[5] = lanes::umaxv16(&v[4]),
            Insn::Shrn => v[5] = lanes::shrn16(&v[4]),
            _ => {}
        }
        match scalar::step_x(i, &x, fa, fb, pc, ld) {
            None => {
                let e = x[0];
                return (
                    if e == u64::MAX {
                        None
                    } else {
                        Some(e as usize)
                    },
                    out,
                    path,
                );
            }
            Some((y, a, b, q)) => {
                x = y;
                (fa, fb, pc) = (a, b, q);
            }
        }
    }
    panic!("the code did not return within its step bound");
}

/// S-jit-1 in this layer: the encoder's words, run on the model the
/// checker reads them with ([`run_words`]), answer as [`interpret`] does,
/// at every start of every corpus subject and of mutants of it: the end
/// and every explicit slot.
#[test]
fn words_answer_as_the_program() {
    let mut checked = (0usize, 0usize);
    let mut seed = 0x2545_F491_4F6C_DD1D;
    corpus(|re, subjects, name| {
        let Some(lin) = re.program().linear() else {
            return;
        };
        let Some(op) = lin.onepass_table() else {
            return;
        };
        let p = lower(op).unwrap_or_else(|| panic!("{name}: lowering refused"));
        let (words, _) = a64::encode(&p).unwrap_or_else(|| panic!("{name}: encoding refused"));
        checked.0 += 1;
        let mut all: Vec<Vec<u8>> = subjects.to_vec();
        for s in subjects {
            all.extend(mutants(op, s, 10, 24, &mut seed));
        }
        for s in &all {
            for at in 0..=s.len() {
                let (e_want, want) = interp(&p, s, at);
                let (e_got, got) = run_words(&words, &p, s, at);
                assert_eq!(
                    e_got,
                    e_want,
                    "{name} on {:?} at {at}",
                    String::from_utf8_lossy(s)
                );
                if e_want.is_some() {
                    let n = p.slots as usize;
                    assert_eq!(
                        got[..n],
                        want[..n],
                        "{name} slots on {:?} at {at}",
                        String::from_utf8_lossy(s)
                    );
                }
                checked.1 += 1;
            }
        }
    });
    assert!(
        checked.0 > 100 && checked.1 > 40_000,
        "programs and searches: {checked:?}"
    );
}

/// The leftmost match an unanchored search of `p` from `at` finds by
/// trying each position in turn (`interpret` at each): its start, end and
/// slots. The find code's oracle, independent of [`Find`].
fn leftmost_by_tries(p: &Program, s: &[u8], at: usize) -> Option<(usize, usize, [usize; WIDE])> {
    (at..=s.len()).find_map(|q| {
        let (e, out) = interp(p, s, q);
        e.map(|e| (q, e, out))
    })
}

/// JF1: the find program's words pass the checker and, run on the model
/// ([`run_words_path`]), find the leftmost match by tries at every start
/// of every corpus subject and of mutants of it, or report no match, or
/// hand back a position before which no position matches.
#[test]
fn find_words_answer_as_the_tries() {
    let (mut programs, mut searches, mut resumed, mut lined) = (0usize, 0usize, 0usize, 0usize);
    let mut seed = 0x2545_F491_4F6C_DD1D;
    corpus(|re, subjects, name| {
        let Some(lin) = re.program().linear() else {
            return;
        };
        let Some(op) = lin.onepass_table() else {
            return;
        };
        let p = lower(op).unwrap();
        let f = find_of(&p);
        let (words, heads) =
            a64::encode_find(&p, &f, FIND_TRIES).unwrap_or_else(|| panic!("{name}: refused"));
        assert!(
            check::check(&words, p.width() as u32),
            "{name}: the checker refuses the find code at {:?}: {:?}",
            check::refused_at(&words),
            words.iter().map(|&w| check::decode(w)).collect::<Vec<_>>()
        );
        assert_eq!(heads.len(), p.blocks.len() + 2);
        programs += 1;
        lined += usize::from(f.line);
        let mut all: Vec<Vec<u8>> = subjects.to_vec();
        for s in subjects {
            all.extend(mutants(op, s, 10, 24, &mut seed));
        }
        for s in &all {
            for at in 0..=s.len() {
                let (e, out, path) = run_words_path(&words, &p, s, at);
                let want = leftmost_by_tries(&p, s, at);
                let what = || format!("{name} on {:?} at {at}", String::from_utf8_lossy(s));
                match e {
                    Some(e) => {
                        let (q, we, wo) =
                            want.unwrap_or_else(|| panic!("{}: a match where none is", what()));
                        assert_eq!((path[0], e), (q, we), "{}", what());
                        let n = p.slots as usize;
                        assert_eq!(out[..n], wo[..n], "{} slots", what());
                    }
                    None if path[0] == UNSET => {
                        assert!(want.is_none(), "{}: no match reported", what())
                    }
                    None => {
                        let q = path[0];
                        assert!(at < q && q <= s.len(), "{}: resume at {q}", what());
                        assert!(
                            want.is_none_or(|w| w.0 >= q),
                            "{}: a match before {q}",
                            what()
                        );
                        assert!(out.iter().all(|&o| o == UNSET), "{}: out written", what());
                        resumed += 1;
                    }
                }
                searches += 1;
            }
        }
    });
    eprintln!("{programs} programs ({lined} line-gated), {searches} searches, {resumed} resumed");
    assert!(
        programs > 100 && searches > 40_000 && resumed > 0,
        "{programs} {searches} {resumed}"
    );
}

/// `pcre2_jit_compile` builds nothing: not the automaton, not the one-pass
/// table, not its native code. A pattern matched a few times (PHP's compile
/// row) makes no code: the first capture search builds the table (the
/// table route), and the table's `ENTRY_WINDOW`th run makes the code, once.
#[test]
fn jit_compile_leaves_the_table_and_its_code_to_the_searches() {
    // What the linear engine builds on the first calls, before TIER's window.
    crate::linear::tier_off_for_tests();
    use crate::options::{MatchOptions, UNSET};
    use crate::regex::MatchState;
    use std::sync::atomic::{AtomicUsize, Ordering};
    /// Counts the programs it is asked to map, and maps none.
    static ASKED: AtomicUsize = AtomicUsize::new(0);
    struct Count;
    impl Mapper for Count {
        fn map(&self, _: &Encoded) -> Option<NativeCode> {
            ASKED.fetch_add(1, Ordering::Relaxed);
            None
        }
        fn map_find(&self, _: &EncodedFind) -> Option<NativeFindCode> {
            ASKED.fetch_add(1, Ordering::Relaxed);
            None
        }
    }
    let search = |re: &Regex| {
        let mut ov = [UNSET; 4];
        re.match_at(
            b"/api/v1/users/42",
            0,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
        )
        .unwrap();
        ov
    };
    let re = Regex::new_tiered_up(br"^/api/v1/users/(\d+)$", &CompileOptions::default()).unwrap();
    assert!(re.jit_compile(&Count));
    let lin = re.program().linear().unwrap();
    assert!(
        lin.regex.get().is_none(),
        "automaton after jit_compile: got = built, wanted = none"
    );
    assert_eq!(search(&re), [0, 16, 14, 16]);
    let built = lin.regex.get().unwrap().as_ref().unwrap();
    assert!(
        built.onepass.get().is_some_and(Option::is_some),
        "table after one search: got = none, wanted = built"
    );
    let window = crate::linear::ENTRY_WINDOW;
    // The table's first runs answer without code.
    for _ in 1..window {
        assert!(
            built.code.native.get().is_none(),
            "code before the table's last run in the window: got = made, wanted = none"
        );
        assert_eq!(search(&re), [0, 16, 14, 16]);
    }
    // Asked once, and refused (`Count` maps nothing); where nothing
    // encodes (off aarch64, and off x86-64 without the `x86-jit` feature),
    // the encoder refused it before the mapper.
    assert_eq!(built.code.native.get().map(Option::is_some), Some(false));
    let asked = usize::from(cfg!(any(
        target_arch = "aarch64",
        all(target_arch = "x86_64", feature = "x86-jit")
    )));
    assert_eq!(ASKED.load(Ordering::Relaxed), asked);
    assert_eq!(search(&re), [0, 16, 14, 16]);
    assert_eq!(ASKED.load(Ordering::Relaxed), asked);

    // An automaton built before `jit_compile` takes the mapper from it
    // (`Linear::jit`): the first capture search builds the table, and the
    // table's window-th run makes the code.
    let re = Regex::new_tiered_up(br"^/api/v1/users/(\d+)$", &CompileOptions::default()).unwrap();
    assert_eq!(search(&re), [0, 16, 14, 16]);
    let built = re.program().linear().unwrap().regex().unwrap();
    assert!(re.jit_compile(&Count));
    assert!(
        built.code.native.get().is_none(),
        "code after jit_compile: got = made, wanted = none"
    );
    // The search before `jit_compile` built the table; the asks after it
    // count to the window.
    for _ in 0..window - 1 {
        assert_eq!(search(&re), [0, 16, 14, 16]);
    }
    assert!(
        built.code.native.get().is_none(),
        "code before the table's last run in the window: got = made, wanted = none"
    );
    assert_eq!(search(&re), [0, 16, 14, 16]);
    assert_eq!(built.code.native.get().map(Option::is_some), Some(false));
    assert_eq!(ASKED.load(Ordering::Relaxed), 2 * asked);
}

/// `unit_saving` takes each block's sequence from the encoder's own
/// choices (`a64::common_target`, `a64::target_runs`, `a64::vector_ranges`,
/// `a64::run_targets`, `a64::arm_targets`), so for these programs it is
/// DN1.md's table ("When the code is made"), in tenths, and `weigh` the
/// needs that section names (and a run whose vector scan tests
/// `emit::VECTOR_RANGES` ranges); the e-mail check's code saves nothing.
#[test]
fn unit_saving_is_the_encoders_sequences() {
    let email: &[u8] = br"^[a-zA-Z0-9.!#$%&'*+\/=?^_`{|}~-]+@[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?(?:\.[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?)*$";
    let rows: [(&[u8], u64, u64); 5] = [
        (br"^(?:[a-z]+ )*[a-z]+$", 56, 104_429),
        (br"^[a-z]+(?:-[a-z]+)*-[0-9]+$", 72, 164_334),
        (br"^(?:[a-z0-9]+\.)+[a-z]{2,}$", 48, 240_834),
        // A run with `emit::VECTOR_RANGES` ranges: the vector scan.
        (br"^[a-z0-9_-]+$", 63, 92_826),
        (email, 0, u64::MAX),
    ];
    for (pattern, saving, need) in rows {
        let name = String::from_utf8_lossy(pattern);
        let re = Regex::new_tiered_up(pattern, &CompileOptions::default()).unwrap();
        let lin = re.program().linear().unwrap();
        let built = lin.regex().unwrap();
        let d = dense::build(&built.hir, lin.facts.newline, lin.facts.synthetic).unwrap();
        let p = d.lowered(false).unwrap();
        assert_eq!(
            unit_saving(&p, &a64::reachable(&p)),
            saving,
            "{name}: unit_saving"
        );
        if cfg!(target_arch = "aarch64") {
            assert_eq!(weigh(&d, false), need, "{name}: need");
        }
    }
}

/// `counted` leaves out each search's first `CALL_UNITS` and holds a
/// search to 2^32 - 1; `total` holds the count at `u64::MAX`; `tier` waits below `FIRST_LOOK` without weighing,
/// then weighs once, refuses code that never pays and makes it at its
/// need; eager (a fuzzing build), it makes the code at once.
#[test]
fn dense_tiers_follow_the_count() {
    assert_eq!(counted(0), 0);
    assert_eq!(counted(CALL_UNITS), 0);
    assert_eq!(counted(CALL_UNITS + 1), 1);
    // The hold at 2^32 - 1 is reached only where usize is wider than 32
    // bits; on a 32-bit target `usize::MAX` itself counts as it is.
    assert_eq!(
        counted(usize::MAX),
        ((usize::MAX - CALL_UNITS) as u64).min(u64::from(u32::MAX))
    );
    if let Ok(read) = usize::try_from(u64::from(u32::MAX) + CALL_UNITS as u64 + 1) {
        assert_eq!(counted(read), u64::from(u32::MAX));
    }
    assert_eq!(total(5, 7), 12);
    assert_eq!(total(u64::MAX - 1, 7), u64::MAX);
    let need = FIRST_LOOK + 1000;
    for (units, weighed, want) in [
        (0, None, "wait"),
        (FIRST_LOOK - 1, None, "wait"),
        (FIRST_LOOK - 1, Some(0), "wait"),
        (FIRST_LOOK, None, "weigh"),
        (FIRST_LOOK, Some(u64::MAX), "refuse"),
        (u64::MAX, Some(u64::MAX), "refuse"),
        (FIRST_LOOK, Some(need), "wait"),
        (need - 1, Some(need), "wait"),
        (need, Some(need), "make"),
        (FIRST_LOOK, Some(0), "make"),
    ] {
        let got = match tier(units, weighed, false) {
            Tier::Wait => "wait",
            Tier::Weigh => "weigh",
            Tier::Refuse => "refuse",
            Tier::Make => "make",
        };
        assert_eq!(got, want, "tier({units}, {weighed:?})");
    }
    // A fuzzing build makes the code on the first walk, whatever it saves.
    for weighed in [None, Some(u64::MAX), Some(u64::MAX - 1)] {
        assert!(
            matches!(tier(0, weighed, true), Tier::Make),
            "tier(0, {weighed:?}, eager): got = not make, wanted = make"
        );
    }
}

/// Patterns of 9 to 16 groups whose one-pass tables search with
/// [`WIDE`] slots, with their options and a subject each: rebar's
/// UnicodeData fields, single-unit groups, a dot per group under
/// `PCRE2_DOTALL`, and digit groups with literal separators, caseless.
fn wide_patterns() -> Vec<(Vec<u8>, u32, Vec<u8>)> {
    let mut v = Vec::new();
    for k in 9..=16usize {
        let mut fields = String::from("^([0-9A-F]+)");
        for _ in 1..k {
            fields.push_str(";([^;]*)");
        }
        fields.push('$');
        let line: String = (0..k)
            .map(|i| {
                if i == 0 {
                    "00C5".to_string()
                } else {
                    format!("f{i}")
                }
            })
            .collect::<Vec<_>>()
            .join(";");
        v.push((
            fields.into_bytes(),
            MULTILINE,
            format!("{line}\n{line};x\n;\n").into_bytes(),
        ));
        let units: String = (0..k)
            .map(|i| format!("([{}x])", char::from(b'a' + i as u8)))
            .collect();
        let s: String = (0..k).map(|i| char::from(b'a' + i as u8)).collect();
        v.push((
            format!("^{units}").into_bytes(),
            CASELESS,
            format!("{s} {} x{s}", s.to_uppercase()).into_bytes(),
        ));
        v.push((
            "(.)".repeat(k).into_bytes(),
            DOTALL,
            b"ab\ncd\nefghijklmnopq\n".to_vec(),
        ));
        let digits = vec![r"(\d+)"; k].join("-");
        v.push((
            format!("^{digits}").into_bytes(),
            CASELESS,
            format!("{}-x", vec!["12"; k].join("-")).into_bytes(),
        ));
    }
    v
}

/// The [`WIDE`] programs (9 to 16 groups): the table, the program and the
/// encoder's code run on the machine model answer alike, with every
/// group's slots, at every start of each subject and of mutants of it;
/// the proved encoder's code passes the checker at the program's width
/// (32 slots), and is refused at 16.
#[test]
fn wide_programs_answer_as_the_table() {
    let (mut programs, mut searches, mut matched) = (0usize, 0usize, 0usize);
    let mut seed = 0x9E37_79B9_7F4A_7C15;
    for (p, o, s) in wide_patterns() {
        let name = String::from_utf8_lossy(&p).into_owned();
        let re = Regex::new_tiered_up(&p, &CompileOptions::with_options(o)).unwrap();
        let lin = re
            .program()
            .linear()
            .unwrap_or_else(|| panic!("{name}: no linear program"));
        let op = lin
            .onepass_table()
            .unwrap_or_else(|| panic!("{name}: no one-pass table"));
        assert!(
            op.slots > SLOTS,
            "{name}: slots: got = {}, wanted = more than {SLOTS}",
            op.slots
        );
        let prog = lower(op).unwrap_or_else(|| panic!("{name}: lowering refused"));
        assert_eq!(prog.width(), WIDE, "{name}: width");
        // The proved encoder's code (`emit::encode`), which the machine
        // model runs on any host; on aarch64 it is the code `encode` hands
        // the C API to map.
        let (words, heads, _) =
            emit::encode(&prog).unwrap_or_else(|| panic!("{name}: encoding refused"));
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        assert!(
            validate::check_program(&bytes, &prog, &heads),
            "{name}: the checker refuses the code at its width"
        );
        if cfg!(target_arch = "aarch64") {
            let e = encode(prog.clone()).unwrap_or_else(|| panic!("{name}: encoding refused"));
            assert_eq!(e.bytes(), &bytes[..], "{name}: encode's code");
        }
        assert!(
            check::check(&words, WIDE as u32),
            "{name}: refused at {WIDE} slots"
        );
        assert!(
            !check::check(&words, SLOTS as u32),
            "{name}: accepted at {SLOTS} slots"
        );
        programs += 1;
        let mut all = vec![s.clone()];
        all.extend(mutants(op, &s, 40, 48, &mut seed));
        for s in &all {
            for at in 0..=s.len() {
                let (e_want, want) = op_search(op, s, at);
                let (e_mid, mid) = interp(&prog, s, at);
                let (e_got, got) = run_words(&words, &prog, s, at);
                let n = op.slots;
                assert_eq!(
                    e_mid,
                    e_want,
                    "{name}: program on {:?} at {at}",
                    String::from_utf8_lossy(s)
                );
                assert_eq!(
                    e_got,
                    e_want,
                    "{name}: code on {:?} at {at}",
                    String::from_utf8_lossy(s)
                );
                if e_want.is_some() {
                    assert_eq!(
                        mid[..n],
                        want[..n],
                        "{name}: program's slots on {:?} at {at}",
                        String::from_utf8_lossy(s)
                    );
                    assert_eq!(
                        got[..n],
                        want[..n],
                        "{name}: code's slots on {:?} at {at}",
                        String::from_utf8_lossy(s)
                    );
                    matched += 1;
                }
                searches += 1;
            }
        }
    }
    assert!(
        programs == 32 && matched > 100 && searches > 10_000,
        "programs, matches and searches: {programs}, {matched}, {searches}"
    );
}
