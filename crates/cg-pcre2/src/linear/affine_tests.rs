//! CAP ([`super::affine`]) against the capture path it replaces.
//!
//! - The analysis: what it places for the benchmarks' patterns and for
//!   hand-written ones, and the mutants of accepted patterns it must
//!   refuse (a group made optional, repeated, put in a branch, or given a
//!   neighbour of variable width).
//! - Differential: every pattern of upstream's testinput1, 2, 4 and 5 the
//!   analysis accepts is matched with CAP on, both before its window (the
//!   meta engine's match-only search) and past it (the dense DFA where it
//!   takes the search), and with CAP off (the capture search), on the
//!   corpus subjects at every offset of a short subject, and on generated
//!   subjects. The return, the capture count, the ovector at every number
//!   of pairs, `startchar` and the inspected bounds must be identical.
//! - The differential has teeth: an edge moved by one unit is caught on
//!   the corpus's matches.

use std::cell::Cell;

use super::affine::{Edge, Mark, fill, marks_at};
use super::*;
use crate::options::{
    ANCHORED, CASELESS, CompileOptions, DOLLAR_ENDONLY, DOTALL, EXTENDED, MULTILINE,
    NO_AUTO_POSSESS, NOTBOL, NOTEMPTY, NOTEMPTY_ATSTART, NOTEOL, UCP, UNGREEDY, UTF,
};
use crate::regex::MatchState;
use cg_pcre2_testdata::{CompileExpect, load};

thread_local! {
    static CAP_OFF: Cell<bool> = const { Cell::new(false) };
    static WINDOW: Cell<Option<u32>> = const { Cell::new(None) };
}

/// Whether this thread's searches take the capture path even where the
/// analysis places every group.
pub(super) fn cap_off() -> bool {
    CAP_OFF.with(Cell::get)
}

/// Sends this thread's searches down the capture path (`true`) or lets
/// CAP take them.
pub(super) fn set_cap_off(off: bool) {
    CAP_OFF.with(|c| c.set(off));
}

/// Whether this thread's CAP searches have paid for the dense DFA, when a
/// test says: `Some(0)` yes, `Some(u32::MAX)` never (`cap_paid`).
pub(super) fn window() -> Option<u32> {
    WINDOW.with(Cell::get)
}

/// The CAP modes a test compares: off, within the window, past it.
#[derive(Clone, Copy, Debug)]
enum Mode {
    Off,
    Before,
    Past,
}

fn set_mode(m: Mode) {
    CAP_OFF.with(|c| c.set(matches!(m, Mode::Off)));
    WINDOW.with(|w| {
        w.set(match m {
            Mode::Off => None,
            Mode::Before => Some(u32::MAX),
            Mode::Past => Some(0),
        })
    });
}

fn edges_of(re: &Regex) -> Option<Vec<[Edge; 2]>> {
    let built = re.program().linear()?.regex()?;
    built.alive.as_ref().as_ref().map(|c| c.edges.to_vec())
}

fn marks_of(re: &Regex) -> Vec<Mark> {
    let built = re.program().linear().and_then(Linear::regex);
    built
        .and_then(|b| b.alive.as_ref().as_ref().map(|c| c.marks.to_vec()))
        .unwrap_or_default()
}

/// `fill` on `ov` with the offsets of `marks` in `subject`.
fn fill_on(edges: &[[Edge; 2]], marks: &[Mark], subject: &[u8], ov: &mut [usize]) {
    let mut mk = Vec::new();
    marks_at(marks, subject, ov[0], ov[1], &mut mk);
    fill(edges, &mk, ov);
}

/// One match: the error code, or the status, the capture count, the
/// ovector, `startchar`, `leftchar` and `rightchar`.
type Res = Result<(MatchStatus, u32, Vec<usize>, usize, usize, usize), i32>;

fn run(re: &Regex, subject: &[u8], start: usize, mo: &MatchOptions, pairs: usize) -> Res {
    let mut ov = vec![0xdead_beef; 2 * pairs];
    let mut st = MatchState::new();
    match re.match_at(subject, start, mo, &mut st, &mut ov) {
        Ok(o) if o.status == MatchStatus::NoMatch => Ok((o.status, o.captures, ov, 0, 0, 0)),
        Ok(o) => Ok((
            o.status,
            o.captures,
            ov,
            o.startchar,
            o.leftchar,
            o.rightchar,
        )),
        Err(e) => Err(e.code),
    }
}

fn compile(pattern: &[u8], options: u32) -> Regex {
    Regex::new_tiered_up(pattern, &CompileOptions::with_options(options)).unwrap()
}

#[derive(Default, Debug)]
struct Counts {
    linear: usize,
    accepted: usize,
    searches: usize,
    group_matches: usize,
}

/// Compares the modes on `subjects` at their offsets (every offset of a
/// subject up to 64 units), each mode on a regex of its own so that one
/// mode's routing state does not reach another's. Returns the failures.
fn compare(
    pattern: &[u8],
    co: &CompileOptions,
    subjects: &[(Vec<u8>, MatchOptions, usize)],
    counts: &mut Counts,
    what: &str,
) -> Vec<String> {
    // The modes are compared on the linear engine. With TIER's windows on,
    // a regex's first calls run on the VM, or skip to the linear engine
    // when the thread's reuse score says so; the score moves between the
    // regexes' first calls, so one could answer on the VM and another on
    // the linear engine, whose inspected bounds differ (ABI-013).
    crate::linear::tier_off_for_tests();
    let mut failures = Vec::new();
    let regexes: Vec<(Mode, Regex)> = [Mode::Off, Mode::Before, Mode::Past]
        .into_iter()
        .map(|m| (m, Regex::new_tiered_up(pattern, co).unwrap()))
        .collect();
    let pairs = regexes[0].1.capture_count() as usize + 1;
    for (subject, mo, offset) in subjects {
        let mut starts = vec![*offset];
        if subject.len() <= 64 {
            starts.extend((0..=subject.len()).filter(|o| o != offset));
        }
        for start in starts {
            if start > subject.len() {
                continue;
            }
            for p in (0..=pairs + 1).rev() {
                set_mode(Mode::Off);
                let want = run(&regexes[0].1, subject, start, mo, p);
                counts.searches += 1;
                if p >= 2 && matches!(want, Ok((MatchStatus::Matched, ..))) {
                    counts.group_matches += 1;
                }
                for (m, re) in &regexes[1..] {
                    set_mode(*m);
                    let got = run(re, subject, start, mo, p);
                    if got != want {
                        failures.push(format!(
                            "{what} /{}/ {:?} offset {start} options {:#x} pairs {p} {m:?}: CAP {got:?}, captures {want:?}",
                            String::from_utf8_lossy(pattern),
                            String::from_utf8_lossy(subject),
                            mo.options,
                        ));
                    }
                }
            }
        }
    }
    set_mode(Mode::Off);
    failures
}

/// The accepted patterns of upstream's testinput1, 2, 4 and 5, with
/// their compile options and subjects (match options and offset).
type Accepted = Vec<(
    String,
    Vec<u8>,
    CompileOptions,
    Vec<(Vec<u8>, MatchOptions, usize)>,
)>;

fn accepted_corpus(counts: &mut Counts) -> Accepted {
    const BITS: &[(&str, u32)] = &[
        ("caseless", CASELESS),
        ("dollar_endonly", DOLLAR_ENDONLY),
        ("dotall", DOTALL),
        ("extended", EXTENDED),
        ("multiline", MULTILINE),
        ("no_auto_possess", NO_AUTO_POSSESS),
        ("ucp", UCP),
        ("ungreedy", UNGREEDY),
        ("utf", UTF),
    ];
    let mut out = Vec::new();
    for file in [1, 2, 4, 5] {
        let tf = load(file).unwrap();
        for block in &tf.blocks {
            if block.compile != CompileExpect::Compiled {
                continue;
            }
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let options =
                mods.iter()
                    .fold(0, |acc, m| match BITS.iter().find(|(n, _)| *n == m.name) {
                        Some(&(_, b)) if m.off => acc & !b,
                        Some(&(_, b)) => acc | b,
                        None => acc,
                    });
            let co = CompileOptions::with_options(options);
            let Ok(re) = Regex::new_tiered_up(pattern, &co) else {
                continue;
            };
            if !is_linear(&re) {
                continue;
            }
            counts.linear += 1;
            if edges_of(&re).is_none() {
                continue;
            }
            counts.accepted += 1;
            let mut subjects = Vec::new();
            for s in &block.subjects {
                let Some(subject) = s
                    .parsed
                    .as_ref()
                    .ok()
                    .and_then(|l| l.encode(options & UTF != 0).ok())
                else {
                    continue;
                };
                for mo in [0, ANCHORED, NOTBOL, NOTEOL, NOTEMPTY, NOTEMPTY_ATSTART] {
                    subjects.push((subject.clone(), MatchOptions::with_options(mo), 0));
                }
            }
            out.push((
                format!("testinput{file}:{}", block.line),
                pattern.clone(),
                co,
                subjects,
            ));
        }
    }
    out
}

/// A small deterministic generator (xorshift).
struct Gen(u64);

impl Gen {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(n).unwrap()).unwrap()
    }
}

/// Subjects for `pattern`: random strings over the units of the pattern
/// and of its corpus subjects, and the corpus subjects with a unit
/// inserted, deleted or changed.
fn generated(
    pattern: &[u8],
    corpus: &[(Vec<u8>, MatchOptions, usize)],
    g: &mut Gen,
    utf: bool,
) -> Vec<Vec<u8>> {
    let mut alphabet: Vec<u8> = pattern.to_vec();
    for (s, ..) in corpus {
        alphabet.extend_from_slice(s);
    }
    alphabet.extend_from_slice(b"\n a0*`#-");
    if utf {
        alphabet.retain(u8::is_ascii);
    }
    alphabet.sort_unstable();
    alphabet.dedup();
    let mut out = Vec::new();
    for _ in 0..60 {
        let n = g.below(24);
        out.push((0..n).map(|_| alphabet[g.below(alphabet.len())]).collect());
    }
    for (s, ..) in corpus {
        if s.len() > 64 || (utf && !s.is_ascii()) {
            continue;
        }
        for _ in 0..4 {
            let mut t = s.clone();
            let at = g.below(t.len() + 1);
            match g.below(3) {
                0 => t.insert(at, alphabet[g.below(alphabet.len())]),
                1 if at < t.len() => {
                    t.remove(at);
                }
                _ if at < t.len() => t[at] = alphabet[g.below(alphabet.len())],
                _ => {}
            }
            out.push(t);
        }
    }
    out
}

#[test]
fn cap_matches_the_capture_path_on_upstream_tests() {
    let mut counts = Counts::default();
    let corpus = accepted_corpus(&mut counts);
    // Every comparison, in corpus order: each pattern on its corpus
    // subjects, then on its generated ones, in runs of up to CHUNK
    // subjects. The generated subjects are drawn here, on one thread and
    // in this order, so the generator's stream is the same however the
    // comparisons are spread. Each run compiles its own regexes, so a
    // regex's state carries from subject to subject within a run, as it
    // did over the whole list; CHUNK is fixed so the runs do not depend on
    // the machine. The runs let one pattern's subjects go to several
    // threads: testinput2's 1,024 groups of `()` alone took 488 s of this
    // test's 490 s on one thread (#1516).
    const CHUNK: usize = 8;
    let mut g = Gen(0x9e37_79b9_7f4a_7c15);
    let mut work = Vec::new();
    for (what, pattern, co, subjects) in &corpus {
        for c in subjects.chunks(CHUNK) {
            work.push((what.clone(), pattern, co, c.to_vec()));
        }
        let utf = co.options & UTF != 0;
        let generated: Vec<_> = generated(pattern, subjects, &mut g, utf)
            .into_iter()
            .map(|s| (s, MatchOptions::default(), 0))
            .collect();
        for c in generated.chunks(CHUNK) {
            work.push((format!("{what} (generated)"), pattern, co, c.to_vec()));
        }
    }
    // The comparisons are independent (each compiles its own regexes, and
    // the modes are thread-locals that `compare` sets on the thread it runs
    // on), so the threads take them one at a time; the failures are put
    // back in corpus order.
    let next = std::sync::atomic::AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let mut results: Vec<(usize, Vec<String>)> = Vec::new();
    std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut counts = Counts::default();
                    let mut out = Vec::new();
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some((what, pattern, co, subjects)) = work.get(i) else {
                            break;
                        };
                        out.push((i, compare(pattern, co, subjects, &mut counts, what)));
                    }
                    (counts, out)
                })
            })
            .collect();
        for h in handles {
            let (c, out) = h.join().unwrap();
            counts.searches += c.searches;
            counts.group_matches += c.group_matches;
            results.extend(out);
        }
    });
    results.sort_by_key(|(i, _)| *i);
    let failures: Vec<String> = results.into_iter().flat_map(|(_, f)| f).collect();
    println!("{counts:?}");
    for f in failures.iter().take(40) {
        println!("{f}");
    }
    assert!(failures.is_empty(), "{} differences", failures.len());
    assert!(counts.accepted > 100, "{counts:?}");
    assert!(counts.group_matches > 10_000, "{counts:?}");
}

/// The benchmark rows' patterns and some hand-written ones: what the
/// analysis places, `None` for a refusal.
#[test]
fn places_groups_at_fixed_distances() {
    use Edge::{End, Mark, Start};
    type Case<'a> = (&'a [u8], u32, Option<&'a [[Edge; 2]]>);
    let cases: &[Case<'_>] = &[
        // bench.php's markdown chain.
        (br"^## (.*)$", MULTILINE, Some(&[[Start(3), End(0)]])),
        (br"^# (.*)$", MULTILINE, Some(&[[Start(2), End(0)]])),
        (br"\*\*(.+?)\*\*", 0, Some(&[[Start(2), End(2)]])),
        (br"\*(.+?)\*", 0, Some(&[[Start(1), End(1)]])),
        (
            br"\[([^\]]+)\]\(([^)]+)\)",
            0,
            Some(&[[Start(1), Mark(0, 0)], [Mark(0, 2), End(1)]]),
        ),
        (br"`([^`]+)`", 0, Some(&[[Start(1), End(1)]])),
        (br"^- (.*)$", MULTILINE, Some(&[[Start(2), End(0)]])),
        // tokenize: the group is the match.
        (br"(\s+|[{}()\[\];,=>.$-])", 0, Some(&[[Start(0), End(0)]])),
        // template, logparse: variable widths on both sides.
        (br"\{\{\s*(\w+)\s*\}\}", 0, None),
        (
            br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
            MULTILINE,
            None,
        ),
        // Without MULTILINE its matches need not start a line, so its
        // separators place every group.
        (
            br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
            0,
            Some(&[
                [Start(0), Mark(0, 0)],
                [Mark(2, 2), Mark(3, 0)],
                [Mark(3, 3), Mark(4, 0)],
                [Mark(4, 1), Mark(5, 0)],
                [Mark(6, 2), Mark(6, 5)],
                [Mark(6, 6), End(0)],
            ]),
        ),
        // A tail `$` is a synthetic group.
        (br"^/api/v1/users/(?<id>\d+)$", 0, None),
        (
            br"^/api/v1/users/(?<id>\d+)$",
            MULTILINE,
            Some(&[[Start(14), End(0)]]),
        ),
        // Every group fixed.
        (
            br"^(\d{4})-(0[1-9]|1[0-2])-(\d{2})$",
            MULTILINE,
            Some(&[
                [Start(0), Start(4)],
                [Start(5), Start(7)],
                [Start(8), Start(10)],
            ]),
        ),
        // An alternation of one width places what follows it.
        (
            br"^/users/(?<slug>[\w-]+)\.(?<fmt>html|json)",
            0,
            Some(&[[Start(7), End(5)], [End(4), End(0)]]),
        ),
        // Nested groups.
        (
            br"<((a+)b)>",
            0,
            Some(&[[Start(1), End(1)], [Start(1), End(2)]]),
        ),
        (
            br"x((y)z+)",
            0,
            Some(&[[Start(1), End(0)], [Start(1), Start(2)]]),
        ),
        // A group of variable width between groups of one width.
        (
            br"(a)(b+)(c)",
            0,
            Some(&[[Start(0), Start(1)], [Start(1), End(1)], [End(1), End(0)]]),
        ),
        (
            br"(a|bc)(d)",
            0,
            Some(&[[Start(0), End(1)], [End(1), End(0)]]),
        ),
        (br"()x", 0, Some(&[[Start(0), Start(0)]])),
        (br"(?:ab){2}(c+)", 0, Some(&[[Start(4), End(0)]])),
        // No groups: nothing to place.
        (br"abc", 0, None),
        (br"(?:a+)b", 0, None),
        // UTF: a character class is one to four units.
        ("é(.)é".as_bytes(), UTF, Some(&[[Start(2), End(2)]])),
        ("(é)x+".as_bytes(), UTF, Some(&[[Start(0), Start(2)]])),
        (br"(.)x+", UTF, None),
        (br"(?i)(k)x+", UTF, None),
        (br"(?i)(k)x+", 0, Some(&[[Start(0), Start(1)]])),
    ];
    let mut failures = Vec::new();
    for (p, o, want) in cases {
        let re = compile(p, *o);
        assert!(is_linear(&re), "{}", String::from_utf8_lossy(p));
        let got = edges_of(&re);
        if got.as_deref() != *want {
            failures.push(format!(
                "/{}/ {o:#x}: got = {got:?}, wanted = {want:?}",
                String::from_utf8_lossy(p)
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Mutants of accepted patterns that make some group's place depend on
/// the match: each is refused, though the engine still takes it.
#[test]
fn refuses_mutants_of_accepted_patterns() {
    let mutants: &[(&[u8], u32)] = &[
        // The group made optional, repeated, or put in a branch.
        (br"\*\*(.+?)?\*\*", 0),
        (br"\*\*(.+?)*\*\*", 0),
        (br"\*\*(?:(.+?))+\*\*", 0),
        (br"\*\*(.+?){2}\*\*", 0),
        (br"\*\*(.+?)\*\*|x", 0),
        (br"(?:\*\*(.+?)\*\*)+", 0),
        (br"(?:\*\*(.+?)\*\*){2}", 0),
        (br"(?|\*\*(.+?)\*\*|_(.+?)_)", 0),
        (br"(a)|b", 0),
        (br"(a){0}b+", 0),
        // A neighbour of variable width on each side.
        (br"\*+(.+?)\*\*", 0),
        (br"\*\*(.+?)\*+", 0),
        (br"\*?\*(.+?)\*\*", 0),
        (br"\*\*(.+?)\*\*?", 0),
        // A separator would place these, but their matches start at line
        // starts (`cap_new`).
        (br"^#+ (.*)$", MULTILINE),
        (br"^##? (.*)$", MULTILINE),
        (br"(a+)(b+)", 0),
        (br"(a|bc)(d+)", 0),
        (br"(a|bc)x+(d)", 0),
        // A tail `$` (the synthetic group).
        (br"^## (.*)$", 0),
        (br"`([^`]+)`$", 0),
        // An alternation of two widths before a group.
        (br"(?:html|js)(x+)", 0),
        // A separator that what comes before it can match.
        (br"(\S+)=(\S+)", 0),
        (br"([\w=]+)=(\S+)", UTF | UCP),
        (br"(\w+)(?:=|a)(\S+)", 0),
        (br"(\w+)\W*=(\S+)", 0),
        // A part with width between the group and the separator.
        (br"(\w+)a+=(\S+)", 0),
        // Case folding to a three-unit character under UTF.
        (br"(?i)(k)x+", UTF),
    ];
    let mut failures = Vec::new();
    for (p, o) in mutants {
        let re = compile(p, *o);
        if !is_linear(&re) {
            failures.push(format!(
                "/{}/: not a linear pattern",
                String::from_utf8_lossy(p)
            ));
            continue;
        }
        if let Some(e) = edges_of(&re) {
            failures.push(format!(
                "/{}/: got = {e:?}, wanted = refused",
                String::from_utf8_lossy(p)
            ));
        }
    }
    // Lookaround, backreferences and `\K` never reach the linear engine,
    // so never the analysis.
    for p in [&br"(?=a)(a+)b"[..], br"(a)\1", br"a\K(b+)", br"(?<=a)(b+)"] {
        let re = compile(p, 0);
        if is_linear(&re) || edges_of(&re).is_some() {
            failures.push(format!(
                "/{}/: got = analysed, wanted = on the VM",
                String::from_utf8_lossy(p)
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The differential catches an edge moved by one unit: for every accepted
/// pattern of the corpus with a match where the edge can move, the moved
/// edge gives another group than the capture search.
#[test]
fn a_moved_edge_is_caught() {
    let mut counts = Counts::default();
    let corpus = accepted_corpus(&mut counts);
    let (mut mutants, mut caught) = (0usize, 0usize);
    let mut missed = Vec::new();
    for (what, pattern, co, subjects) in &corpus {
        let re = Regex::new_tiered_up(pattern, co).unwrap();
        let edges = edges_of(&re).unwrap();
        let marks = marks_of(&re);
        let pairs = edges.len() + 1;
        set_mode(Mode::Off);
        let matches: Vec<(&[u8], Vec<usize>)> = subjects
            .iter()
            .filter_map(|(s, mo, off)| match run(&re, s, *off, mo, pairs) {
                Ok((MatchStatus::Matched, _, ov, ..)) => Some((&s[..], ov)),
                _ => None,
            })
            .collect();
        for g in 0..edges.len() {
            for side in 0..2 {
                for delta in [1isize, -1] {
                    let mut moved = edges.clone();
                    moved[g][side] = match moved[g][side] {
                        Edge::Start(k) => Edge::Start(k.saturating_add_signed(delta)),
                        Edge::End(k) => Edge::End(k.saturating_add_signed(delta)),
                        Edge::Mark(j, k) => Edge::Mark(j, k.saturating_add_signed(delta)),
                    };
                    if moved[g][side] == edges[g][side] {
                        continue;
                    }
                    // Only matches where the moved edge stays inside the match
                    // can tell; `fill` keeps any other inside it.
                    let mut told = false;
                    let mut tried = false;
                    for (subject, want) in &matches {
                        if !inside(&moved, &marks, subject, want[0], want[1]) {
                            continue;
                        }
                        let mut ov = want.clone();
                        fill_on(&moved, &marks, subject, &mut ov);
                        tried = true;
                        told |= ov != *want;
                    }
                    if tried {
                        mutants += 1;
                        if told {
                            caught += 1;
                        } else {
                            missed.push(format!(
                                "{what} /{}/ group {} side {side} {delta:+}",
                                String::from_utf8_lossy(pattern),
                                g + 1
                            ));
                        }
                    }
                }
            }
        }
    }
    println!("moved edges: {mutants}, caught: {caught}");
    assert!(mutants > 100, "{mutants}");
    assert!(missed.is_empty(), "{}", missed.join("\n"));
}

/// The analysis keeps to its own stack on a deep `Hir`: 10000 nested
/// groups, each a unit inside the one around it.
#[test]
fn deep_nesting_does_not_recurse() {
    use regex_syntax::hir::{Capture, Repetition};
    let n: u32 = 10_000;
    let mut h = Hir::capture(Capture {
        index: n,
        name: None,
        sub: Box::new(Hir::repetition(Repetition {
            min: 1,
            max: None,
            greedy: true,
            sub: Box::new(Hir::literal(*b"b")),
        })),
    });
    for i in (1..n).rev() {
        h = Hir::capture(Capture {
            index: i,
            name: None,
            sub: Box::new(Hir::concat(vec![
                Hir::literal(*b"a"),
                h,
                Hir::literal(*b"c"),
            ])),
        });
    }
    let (got, marks) = super::affine::analyse(&h, n, true).unwrap();
    assert!(marks.is_empty());
    let k = |i: u32| usize::try_from(i).unwrap();
    for i in 1..=n {
        let want = [Edge::Start(k(i) - 1), Edge::End(k(i) - 1)];
        assert_eq!(got[k(i) - 1], want, "group {i}");
    }
}

/// The dense DFA comes when the searches' rent reaches its price
/// (`cap_paid`): each search before it pays `META_CALL` and `META_UNIT`
/// for each unit of the rest of the subject, and the price is
/// `BUILD_STATE` for each state of the forward NFA. Before it no search
/// settles the route; the first search after it does.
#[test]
fn the_dense_dfa_comes_when_the_rent_reaches_its_price() {
    set_mode(Mode::Off);
    CAP_OFF.with(|c| c.set(false));
    let mo = MatchOptions::default();
    let subject = b"Some **bold** text";
    let re = compile(br"\*\*(.+?)\*\*", 0);
    // The first search builds the automaton.
    assert!(run(&re, subject, 0, &mo, 2).is_ok());
    let built = re.program().linear().unwrap().regex().unwrap();
    let price = built.shape.states as u64 * BUILD_STATE;
    let per = META_CALL + subject.len() as u64 * META_UNIT;
    let calls = price.div_ceil(per);
    for k in 1..calls {
        assert!(run(&re, subject, 0, &mo, 2).is_ok());
        assert!(
            built
                .alive
                .as_ref()
                .as_ref()
                .unwrap()
                .route
                .load(Ordering::Relaxed)
                == 0,
            "settled after {k} of {calls} searches: got = settled, wanted = not"
        );
    }
    assert!(run(&re, subject, 0, &mo, 2).is_ok());
    assert!(run(&re, subject, 0, &mo, 2).is_ok());
    assert!(
        built
            .alive
            .as_ref()
            .as_ref()
            .unwrap()
            .route
            .load(Ordering::Relaxed)
            != 0,
        "settled after {calls} searches: got = not, wanted = settled"
    );
}

/// A line-start pattern whose groups come from the span never opens the
/// native entry: its searches are match-only, which the entry turns away.
#[test]
fn line_start_cap_patterns_keep_the_entry_closed() {
    for (p, o) in [(&br"^- (.*)$"[..], MULTILINE), (br"^## (.*)$", MULTILINE)] {
        let re = compile(p, o);
        let lin = re.program().linear().unwrap();
        let built = lin.regex().unwrap();
        assert!(
            built.alive.is_some(),
            "{}: placed",
            String::from_utf8_lossy(p)
        );
        assert_eq!(
            lin.entry_kind(built, true),
            0,
            "{}: entry kind",
            String::from_utf8_lossy(p)
        );
    }
}

/// Whether every edge of `edges` names an offset inside the match
/// `begin..end` without `Edge::at`'s bound.
fn inside(edges: &[[Edge; 2]], marks: &[Mark], subject: &[u8], begin: usize, end: usize) -> bool {
    let mut mk = Vec::new();
    marks_at(marks, subject, begin, end, &mut mk);
    edges.iter().flatten().all(|e| match *e {
        Edge::Start(k) => begin.checked_add(k).is_some_and(|p| p <= end),
        Edge::End(k) => end.checked_sub(k).is_some_and(|p| p >= begin),
        Edge::Mark(j, k) => mk[j].checked_add(k).is_some_and(|p| p <= end),
    })
}

/// Past the window, a pattern with a one-pass table whose matches need
/// not start at a line start keeps the table (bench.php's tokenize): CAP
/// declines it and clears its flag, so the engine stops asking. A
/// line-start pattern with a table keeps CAP, which runs its dense DFA.
#[test]
fn a_tabled_pattern_off_line_starts_is_declined() {
    set_mode(Mode::Past);
    // CAP's routing on the linear engine's searches, which TIER's window
    // would leave to the VM on a pattern's first calls.
    crate::linear::tier_off_for_tests();
    let mo = MatchOptions::default();
    let cases: [(&[u8], u32, &[u8], bool); 2] = [
        (br"(\s+|[{}()\[\];,=>.$-])", 0, b"if (a) { b = c; }", false),
        (br"^## (.*)$", MULTILINE, b"x\n## Sub\ny", true),
    ];
    for (p, o, subject, kept) in cases {
        let re = compile(p, o);
        assert!(run(&re, subject, 0, &mo, 2).is_ok());
        assert!(run(&re, subject, 0, &mo, 2).is_ok());
        let lin = re.program().linear().unwrap();
        let built = lin.regex().unwrap();
        let route = built
            .alive
            .as_ref()
            .as_ref()
            .unwrap()
            .route
            .load(Ordering::Relaxed);
        assert_eq!(
            lin.cap.on.load(Ordering::Relaxed) != 0,
            kept,
            "{}: flag (route {route:#x})",
            String::from_utf8_lossy(p)
        );
        assert_eq!(
            route == CAP_DECLINED,
            !kept,
            "{}: route {route:#x}",
            String::from_utf8_lossy(p)
        );
    }
    set_mode(Mode::Off);
}

/// A search that wants only group 0 on a pattern CAP serves builds the
/// dense DFA once the rent is paid ([`dense_first`]): each such search
/// pays [`META_CALL`], so the DFA comes after the price over it, not on
/// the first search, and not never.
#[test]
fn group_zero_searches_pay_toward_the_dense_dfa() {
    set_mode(Mode::Off);
    // As above: the rent counts the linear engine's searches.
    crate::linear::tier_off_for_tests();
    CAP_OFF.with(|c| c.set(false));
    let mo = MatchOptions::default();
    let subject = b"Some **bold** text";
    let re = compile(br"\*\*(.+?)\*\*", 0);
    assert!(run(&re, subject, 0, &mo, 1).is_ok());
    let built = re.program().linear().unwrap().regex().unwrap();
    assert!(built.dense.get().is_none(), "built on the first search");
    let calls = (built.shape.states as u64 * BUILD_STATE).div_ceil(META_CALL);
    for _ in 0..calls {
        assert!(run(&re, subject, 0, &mo, 1).is_ok());
    }
    assert!(
        matches!(built.dense.get(), Some(Some(_))),
        "dense DFA after {calls} group-0 searches: got = none, wanted = built"
    );
}

/// Past the window, a line-start pattern with a one-pass table and a
/// dense DFA runs an unanchored search as a group-0 search only when the
/// dense DFA takes it, the test `exec` makes ([`walks_prefiltered`]): a
/// prefilter that cannot skip (no prefix, `.com` at an unbounded distance)
/// leaves it to the table. An anchored first search builds the DFA.
#[test]
fn a_prefilter_that_cannot_skip_keeps_the_table() {
    set_mode(Mode::Past);
    let re = compile(br"^\w+@\w+\.(com)$", MULTILINE);
    let lin = re.program().linear().unwrap();
    let built = lin.regex().unwrap();
    assert!(built.alive.is_some(), "placed");
    let pf = crate::engine::linear_prefilter(re.program(), re.info());
    assert!(!pf.get().unwrap().skips(false));
    let mut cache = Cache::default();
    let mut route = |options: u32| {
        let span = cap_pre(
            lin,
            &pf,
            &MatchOptions::with_options(options),
            &mut cache,
            4,
            16,
        );
        cache.cap_pending = false;
        span
    };
    assert!(route(ANCHORED), "anchored");
    assert!(matches!(built.dense.get(), Some(Some(_))), "dense DFA");
    let settled = built
        .alive
        .as_ref()
        .as_ref()
        .unwrap()
        .route
        .load(Ordering::Relaxed);
    assert_eq!(settled, CAP_SETTLED | CAP_DENSE | CAP_TABLE);
    assert!(!route(0), "unanchored");
    set_mode(Mode::Off);
}

/// Past the window, [`cap_settle`] keeps [`walks_prefiltered`]'s answer
/// for a checked and an unchecked subject in the route, and `cap_route`
/// reads the one the search's own options name. A required literal at a
/// bounded but not fixed distance (`@abcx`, no prefix, as `\w` and `\d`
/// have too many first units) skips on a checked subject. On an
/// unchecked one it skips only when the pattern has no UTF dot, before
/// the literal or after it (`literals::walk` sees the whole pattern), as a
/// dot is the only item with no bound there (#1255): `.` makes the two walk
/// bits differ.
#[test]
fn the_settled_route_keeps_each_walk() {
    for (p, walks_unchecked) in [
        (&br"^\w{1,3}@abc(x)$"[..], true),
        (br"^\d{1,3}:.@abc(x)$", false),
    ] {
        let name = String::from_utf8_lossy(p);
        set_mode(Mode::Past);
        let re = compile(p, MULTILINE | UTF);
        let lin = re.program().linear().unwrap();
        let built = lin.regex().unwrap();
        assert!(built.alive.is_some(), "{name}: placed");
        let pf = crate::engine::linear_prefilter(re.program(), re.info());
        let (checked, unchecked) = (
            walks_prefiltered(&pf, &lin.facts, false),
            walks_prefiltered(&pf, &lin.facts, true),
        );
        assert!(
            checked && unchecked == walks_unchecked,
            "{name}: walks: got = ({checked}, {unchecked}), wanted = (true, {walks_unchecked})"
        );
        let mut cache = Cache::default();
        let mut route = |options: u32| {
            let span = cap_pre(
                lin,
                &pf,
                &MatchOptions::with_options(options),
                &mut cache,
                4,
                16,
            );
            cache.cap_pending = false;
            span
        };
        assert!(route(ANCHORED), "{name}: anchored");
        let settled = built
            .alive
            .as_ref()
            .as_ref()
            .unwrap()
            .route
            .load(Ordering::Relaxed);
        let want = CAP_SETTLED
            | CAP_DENSE
            | CAP_TABLE
            | CAP_WALKS
            | if walks_unchecked {
                CAP_WALKS_UNCHECKED
            } else {
                0
            };
        assert_eq!(settled, want, "{name}: settled: got = {settled:#x}");
        assert!(route(0), "{name}: unanchored, checked");
        assert_eq!(
            route(NO_UTF_CHECK),
            walks_unchecked,
            "{name}: unanchored, unchecked"
        );
        assert!(
            route(ANCHORED | NO_UTF_CHECK),
            "{name}: anchored, unchecked"
        );
        set_mode(Mode::Off);
    }
}

/// Groups placed after separators (`Edge::Mark`): the edges and the
/// marks the analysis gives.
#[test]
fn places_groups_after_separators() {
    use Edge::{End, Mark as M, Start};
    let m = |from, unit| Mark { from, unit };
    type Case<'a> = (&'a [u8], u32, &'a [[Edge; 2]], Vec<Mark>);
    let cases: &[Case<'_>] = &[
        // GLib's key and value (bench/consumers/glib).
        (
            br#"(\w+)=("[^"]*"|\S+)"#,
            UTF | UCP,
            &[[Start(0), M(0, 0)], [M(0, 1), End(0)]],
            vec![m(Start(0), b'=')],
        ),
        (
            br"(\w+)=(\w+);(\d+)",
            0,
            &[[Start(0), M(0, 0)], [M(0, 1), M(1, 0)], [M(1, 1), End(0)]],
            vec![m(Start(0), b'='), m(M(0, 1), b';')],
        ),
        // A look before the separator has no width.
        (
            br"(\w+)\b:(\w+)",
            0,
            &[[Start(0), M(0, 0)], [M(0, 1), End(0)]],
            vec![m(Start(0), b':')],
        ),
        // The heading's variable width ends at its space.
        (
            br"^#+ (.*)",
            0,
            &[[M(0, 1), End(0)]],
            vec![m(Start(0), b' ')],
        ),
        // An empty group right before the separator.
        (
            br"(\w+)()=(\S+)",
            0,
            &[[Start(0), M(0, 0)], [M(0, 0), M(0, 0)], [M(0, 1), End(0)]],
            vec![m(Start(0), b'=')],
        ),
        // A group inside a group.
        (
            br"<((\w+)=(\w+))>",
            0,
            &[[Start(1), End(1)], [Start(1), M(0, 0)], [M(0, 1), End(1)]],
            vec![m(Start(1), b'=')],
        ),
    ];
    let mut failures = Vec::new();
    for (p, o, want, want_marks) in cases {
        let re = compile(p, *o);
        assert!(is_linear(&re), "{}", String::from_utf8_lossy(p));
        let got = edges_of(&re);
        let marks = marks_of(&re);
        if got.as_deref() != Some(*want) || marks != *want_marks {
            failures.push(format!(
                "/{}/ {o:#x}: got = {got:?} {marks:?}, wanted = {want:?} {want_marks:?}",
                String::from_utf8_lossy(p)
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Patterns with separators against the capture path, on subjects made
/// of their units: GLib's key and value among them.
#[test]
fn separators_match_the_capture_path() {
    type Case<'a> = (&'a [u8], u32, &'a [&'a [u8]]);
    let cases: &[Case<'_>] = &[
        (
            br#"(\w+)=("[^"]*"|\S+)"#,
            UTF | UCP,
            &[
                br#"2026-01-02 host=web-01 user=alice msg="a b" tags=x,y; z"#,
                "k\u{e9}y=v\u{e0}l x=\"\" y=\"".as_bytes(),
                b"==a= =b",
            ],
        ),
        (br#"(\w+)=("[^"]*"|\S+)"#, 0, &[b"a=b c=\"d e\" f="]),
        (
            br"\[([^\]]+)\]\(([^)]+)\)",
            0,
            &[b"[a](b) [[c]](d)) [e]f(g)"],
        ),
        (
            br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
            0,
            &[
                b"1.2.3.4 - - [01/Jan] \"GET /a HTTP/1.1\" 200 512",
                b"x y z [q] \"a b c\" 404 1",
            ],
        ),
        (br"(\w+)=(\w+);(\d+)", 0, &[b"a=b;1 c=d;e=f;2 ;;=1"]),
        (br"^#+ (.*)", 0, &[b"# a", b"## b c\n#x", b"### ", b"#x y"]),
        (br"<((\w+)=(\w+))>", 0, &[b"<a=b> <c=d=e> <=f>"]),
        (br"(\w+)()=(\S+)", 0, &[b"a=b c= =d e==f"]),
    ];
    let mut counts = Counts::default();
    let mut failures = Vec::new();
    let mut g = Gen(0x2545_f491_4f6c_dd1d);
    for (p, o, subjects) in cases {
        let co = CompileOptions::with_options(*o);
        let re = compile(p, *o);
        assert!(edges_of(&re).is_some(), "{}", String::from_utf8_lossy(p));
        let corpus: Vec<_> = subjects
            .iter()
            .map(|s| (s.to_vec(), MatchOptions::default(), 0))
            .collect();
        failures.extend(compare(p, &co, &corpus, &mut counts, "hand"));
        let generated: Vec<_> = generated(p, &corpus, &mut g, *o & UTF != 0)
            .into_iter()
            .map(|s| (s, MatchOptions::default(), 0))
            .collect();
        failures.extend(compare(p, &co, &generated, &mut counts, "generated"));
    }
    for f in failures.iter().take(40) {
        println!("{f}");
    }
    assert!(failures.is_empty(), "{} differences", failures.len());
    assert!(counts.group_matches > 100, "{counts:?}");
}

/// The separator scans stop when their fuel runs out, and then place
/// nothing: a literal longer than the fuel before `(\w+)=(\S+)` leaves the
/// `=` unread as a separator, so group 1's end is not placed. The same
/// pattern after a short literal is placed. Built as an `Hir`, as the
/// engine's size limit (100,000 items) keeps so long a literal from it.
#[test]
fn separators_stop_when_the_fuel_runs_out() {
    use regex_syntax::hir::{Capture, Class, ClassBytes, ClassBytesRange, Repetition};
    let class = |ranges: &[(u8, u8)]| {
        Hir::class(Class::Bytes(ClassBytes::new(
            ranges.iter().map(|&(a, b)| ClassBytesRange::new(a, b)),
        )))
    };
    let plus = |h: Hir| {
        Hir::repetition(Repetition {
            min: 1,
            max: None,
            greedy: true,
            sub: Box::new(h),
        })
    };
    let group = |index: u32, h: Hir| {
        Hir::capture(Capture {
            index,
            name: None,
            sub: Box::new(h),
        })
    };
    let pattern = |lead: usize| {
        Hir::concat(vec![
            Hir::literal(vec![b'a'; lead]),
            group(
                1,
                plus(class(&[
                    (b'0', b'9'),
                    (b'A', b'Z'),
                    (b'_', b'_'),
                    (b'a', b'z'),
                ])),
            ),
            Hir::literal(*b"="),
            group(2, plus(class(&[(0x21, 0xff)]))),
        ])
    };
    let fuel = usize::try_from(super::affine::FUEL).unwrap();
    let (edges, marks) = super::affine::analyse(&pattern(8), 2, true).unwrap();
    assert_eq!(
        edges,
        [
            [Edge::Start(8), Edge::Mark(0, 0)],
            [Edge::Mark(0, 1), Edge::End(0)]
        ]
    );
    assert_eq!(
        marks,
        [Mark {
            from: Edge::Start(0),
            unit: b'='
        }]
    );
    assert_eq!(super::affine::analyse(&pattern(fuel), 2, true), None);
}
