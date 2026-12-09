//! BD1: after any search, a search state's memory is within its pattern's
//! bound ([`memory_bound`]), which `check_cache_heap` skips its
//! measurement on. That the bound's terms add up to it is verified
//! (`lemma_engines_within_bound`); what is trusted is the per-engine
//! premises (S-bd1-1 to S-bd1-6, `engines_within`): regex-automata
//! 0.4.18's cache accounting, one growth rule per engine. These tests
//! guard them three ways:
//!
//! - The release is pinned: [`regex_automata_is_the_reviewed_release`]
//!   fails when `Cargo.lock` resolves another, which needs the premises
//!   reviewed again.
//! - Each engine's rule alone ([`engine_terms_hold`]): regex-automata's
//!   PikeVM, bounded backtracker, one-pass DFA and lazy DFAs, each built
//!   from the pattern's NFA as the meta engine builds it, measured after
//!   every search against that engine's own term, so a rule that breaks is
//!   caught even where another term's slack would hide it in the total.
//! - The whole cache, on the patterns of upstream's testinput1, 2, 4 and 5,
//!   patterns put together from the fuzzers' dictionary (`fuzz/pcre.dict`)
//!   and patterns that drive each engine to its most memory: many searches
//!   of one search state each, over the corpus subjects and generated
//!   ones, at random starts, anchored or not, match-only or capturing,
//!   with the memory checked after every search. No corpus pattern's
//!   PikeVM term may pass [`PIKEVM_CAP`]. The ignored
//!   [`memory_bound_holds_long`] runs it longer.

use super::*;
use crate::options::{
    CASELESS, CompileOptions, DOLLAR_ENDONLY, DOTALL, EXTENDED, MULTILINE, NO_AUTO_POSSESS, UCP,
    UNGREEDY, UTF,
};
use regex_automata::dfa::onepass as ra_onepass;
use regex_automata::hybrid;
use regex_automata::nfa::thompson::{backtrack, pikevm};

/// A small deterministic generator (xorshift), so the property needs no
/// dependency and fails the same way every run.
struct Gen(u64);

impl Gen {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(n).unwrap()).unwrap()
    }

    /// `n` bytes drawn from `alphabet`.
    fn bytes(&mut self, alphabet: &[u8], n: usize) -> Vec<u8> {
        (0..n)
            .map(|_| alphabet[self.below(alphabet.len())])
            .collect()
    }
}

/// How long the property runs.
struct Effort {
    /// Searches of each corpus or generated pattern's search state.
    searches: usize,
    /// The longest generated subject for those patterns.
    max_len: usize,
    /// Patterns tried from the fuzzers' dictionary.
    generated: usize,
    /// Searches of each engine-driving pattern's search state, on
    /// subjects of up to 200 KB.
    big: usize,
}

/// The test suite's run.
const CI: Effort = Effort {
    searches: 6,
    max_len: 2_000,
    generated: 1_500,
    big: 2,
};

/// [`memory_bound_holds_long`]'s run.
const LONG: Effort = Effort {
    searches: 60,
    max_len: 60_000,
    generated: 40_000,
    big: 30,
};

/// `p`'s linear lowering and its automaton, if it runs on the linear
/// engine.
fn built_of(re: &Regex) -> Option<(&Linear, &Built)> {
    let linear = re.program().linear()?;
    linear.regex().map(|built| (linear, built))
}

/// The memory of `slot`, which must be within `built`'s bound.
fn checked(built: &Built, slot: &Slot, name: &str) -> usize {
    let used = slot.cache.memory_usage();
    assert!(
        used <= built.shape.bound,
        "/{name}/: memory: got = {used}, wanted <= {} (memory_bound, BD1)",
        built.shape.bound
    );
    used
}

/// One search of `slot`, with its memory checked after; the match, if
/// any.
fn search_checked(
    linear: &Linear,
    slot: &mut Slot,
    name: &str,
    subject: &[u8],
    start: usize,
    anchored: bool,
    match_only: bool,
) -> (Option<(usize, usize)>, usize) {
    let built = linear.regex().unwrap();
    let (mut b, mut e) = (0, 0);
    let input = make_input(subject, start, anchored);
    let found = search_of(
        linear, built, slot, &input, subject, match_only, &mut b, &mut e,
    );
    (found.then_some((b, e)), checked(built, slot, name))
}

/// `searches` searches of one search state of `built`, each of a subject
/// from `subjects` at a random start, anchored or not, match-only or
/// capturing; the most memory measured.
fn exercise(
    linear: &Linear,
    name: &str,
    subjects: &[Vec<u8>],
    g: &mut Gen,
    searches: usize,
) -> usize {
    let built = linear.regex().unwrap();
    let mut slot = built.slot();
    let mut most = checked(built, &slot, name);
    for _ in 0..searches {
        let s = &subjects[g.below(subjects.len())];
        let start = if g.below(2) == 0 {
            0
        } else {
            g.below(s.len() + 1)
        };
        let (anchored, match_only) = (g.below(4) == 0, g.below(2) == 0);
        let (_, used) = search_checked(linear, &mut slot, name, s, start, anchored, match_only);
        most = most.max(used);
    }
    most
}

/// Subjects for a pattern: `given`, each repeated to about `max_len`
/// bytes, and random ones of up to `max_len` bytes over the pattern's own
/// bytes and the given subjects'.
fn subjects_for(pattern: &[u8], given: &[Vec<u8>], g: &mut Gen, max_len: usize) -> Vec<Vec<u8>> {
    let mut alphabet: Vec<u8> = pattern
        .iter()
        .chain(given.iter().flatten())
        .copied()
        .collect();
    alphabet.extend_from_slice(b"aZ0 \n");
    let mut out = given.to_vec();
    for s in given.iter().filter(|s| !s.is_empty()) {
        out.push(s.repeat(max_len / s.len() + 1));
    }
    for len in [1, 16, max_len / 8, max_len] {
        out.push(g.bytes(&alphabet, len));
    }
    out
}

/// The compile options the upstream modifiers this test models ask for.
/// It ignores the rest: any pattern the linear engine takes is a fair
/// input to the property, whatever its options.
fn options_of(mods: &[cg_pcre2_testdata::Modifier]) -> u32 {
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
    mods.iter()
        .fold(0, |acc, m| match BITS.iter().find(|(n, _)| *n == m.name) {
            Some(&(_, b)) if m.off => acc & !b,
            Some(&(_, b)) => acc | b,
            None => acc,
        })
}

/// The patterns of upstream's testinput1, 2, 4 and 5, with their compile
/// options and subjects.
fn corpus() -> Vec<(Vec<u8>, u32, Vec<Vec<u8>>)> {
    let mut out = Vec::new();
    for n in [1, 2, 4, 5] {
        let file = cg_pcre2_testdata::load(n).unwrap();
        for block in file.blocks {
            let (Ok(pattern), Ok(mods)) = (block.pattern, block.modifiers) else {
                continue;
            };
            let options = options_of(&mods);
            let subjects = block
                .subjects
                .iter()
                .filter_map(|s| s.parsed.as_ref().ok()?.encode(options & UTF != 0).ok())
                .filter(|s| s.len() <= 1 << 16)
                .collect();
            out.push((pattern, options, subjects));
        }
    }
    out
}

/// The tokens of the fuzzers' dictionary (libFuzzer's format: one quoted
/// token per line, with `\\`, `\"` and `\xNN` escapes).
fn dictionary() -> Vec<Vec<u8>> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../fuzz/pcre.dict");
    let text = std::fs::read_to_string(path).unwrap();
    let mut out = Vec::new();
    for line in text.lines() {
        let (Some(open), Some(close)) = (line.find('"'), line.rfind('"')) else {
            continue;
        };
        if line.trim_start().starts_with('#') || close <= open {
            continue;
        }
        let quoted = &line.as_bytes()[open + 1..close];
        let mut token = Vec::new();
        let mut i = 0;
        while i < quoted.len() {
            match (quoted[i], quoted.get(i + 1)) {
                (b'\\', Some(b'x')) => {
                    let hex = std::str::from_utf8(&quoted[i + 2..i + 4]).unwrap();
                    token.push(u8::from_str_radix(hex, 16).unwrap());
                    i += 4;
                }
                (b'\\', Some(&c)) => {
                    token.push(c);
                    i += 2;
                }
                (c, _) => {
                    token.push(c);
                    i += 1;
                }
            }
        }
        out.push(token);
    }
    out
}

/// Patterns put together from the dictionary's tokens and a few atoms,
/// each closed with as many `)` as it needs, that the linear engine takes.
fn generated(g: &mut Gen, tries: usize) -> Vec<Vec<u8>> {
    let mut tokens = dictionary();
    for atom in ["a", "b", "ab", "[a-c]", "\\d+", "x*", "(a|b)", "(a)?", "."] {
        tokens.push(atom.as_bytes().to_vec());
    }
    let mut out = Vec::new();
    for _ in 0..tries {
        let mut p = Vec::new();
        for _ in 0..1 + g.below(6) {
            p.extend_from_slice(&tokens[g.below(tokens.len())]);
        }
        let opens = p.iter().filter(|&&b| b == b'(').count();
        let closes = p.iter().filter(|&&b| b == b')').count();
        p.resize(p.len() + opens.saturating_sub(closes), b')');
        if Regex::new_tiered_up(&p, &CompileOptions::default())
            .ok()
            .is_some_and(|re| built_of(&re).is_some())
        {
            out.push(p);
        }
    }
    out
}

/// `re`'s PikeVM term ([`bound_terms`]), the figure `Linear::build`
/// checks against [`PIKEVM_CAP`], if it has a linear lowering.
fn pikevm_term_of(re: &Regex) -> Option<usize> {
    let lin = re.program().linear()?;
    let counts = nfa_counts(&lower::lower(&lin.ir, &lin.tables)?.hir)?;
    Some(bound_terms(counts.slots, counts)[1])
}

/// The property over the corpus and generated patterns.
fn corpus_property(effort: &Effort) {
    let mut g = Gen(0x5eed_5422_b0bd_0001);
    let mut linear = 0;
    for (pattern, options, given) in corpus() {
        let Ok(re) = Regex::new_tiered_up(&pattern, &CompileOptions::with_options(options)) else {
            continue;
        };
        // A corpus pattern past the cap would leave the linear engine,
        // and this property, unseen.
        if let Some(term) = pikevm_term_of(&re) {
            assert!(
                term <= PIKEVM_CAP,
                "/{}/: PikeVM term: got = {term}, wanted <= {PIKEVM_CAP} (PIKEVM_CAP)",
                String::from_utf8_lossy(&pattern)
            );
        }
        let Some((lin, _)) = built_of(&re) else {
            continue;
        };
        linear += 1;
        let name = String::from_utf8_lossy(&pattern);
        let subjects = subjects_for(&pattern, &given, &mut g, effort.max_len);
        exercise(lin, &name, &subjects, &mut g, effort.searches);
    }
    // Most of the corpus runs here: the property is not vacuous.
    assert!(
        linear > 1000,
        "linear corpus patterns: got = {linear}, wanted > 1000"
    );
    let patterns = generated(&mut g, effort.generated);
    assert!(
        patterns.len() > effort.generated / 20,
        "linear generated patterns: got = {}, wanted > {}",
        patterns.len(),
        effort.generated / 20
    );
    for pattern in patterns {
        let re = Regex::new_tiered_up(&pattern, &CompileOptions::default()).unwrap();
        let (linear, _) = built_of(&re).unwrap();
        let name = String::from_utf8_lossy(&pattern);
        let subjects = subjects_for(&pattern, &[], &mut g, effort.max_len);
        exercise(linear, &name, &subjects, &mut g, effort.searches);
    }
}

/// The forward NFA's counts for `re`, from the `Hir` its automaton is
/// built from.
fn counts_of(re: &Regex) -> NfaCounts {
    let lin = re.program().linear().unwrap();
    nfa_counts(&lower::lower(&lin.ir, &lin.tables).unwrap().hir).unwrap()
}

/// The bound's terms but the one at `term` ([`bound_terms`]: 1 the
/// PikeVM's, 4 the backtracker's frames): what a search state can hold
/// without it.
#[cfg(target_pointer_width = "64")]
fn without(re: &Regex, term: usize) -> usize {
    let (_, built) = built_of(re).unwrap();
    let counts = counts_of(re);
    let terms = bound_terms(built.shape.capture_slots, counts);
    terms.iter().sum::<usize>() - terms[term]
}

/// The positions the bounded backtracker runs on for `pattern`: the meta
/// engine runs it only on spans of fewer units.
fn backtrack_positions(pattern: &[u8]) -> usize {
    let re = Regex::new_tiered_up(pattern, &CompileOptions::default()).unwrap();
    let states = counts_of(&re).states;
    VISITED_BITS / states
}

/// The property on patterns that drive each engine to its most memory,
/// each checked to reach the engine it is for.
fn engine_property(effort: &Effort) {
    let mut g = Gen(0x5eed_5422_b0bd_0002);
    let random = |g: &mut Gen, alphabet: &[u8], tail: &[u8]| {
        let mut s = g.bytes(alphabet, 200_000);
        s.extend_from_slice(tail);
        s
    };
    let compile = |p: &[u8]| Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
    let runs = effort.big;

    // The forward lazy DFA: exponentially many states fill its cache, and
    // it clears it again and again.
    let re = compile(b"[01]*1[01]{18}2");
    let (linear, built) = built_of(&re).unwrap();
    let mut slot = built.slot();
    let mut most = 0;
    for _ in 0..runs {
        let s = random(&mut g, b"01", b"");
        let start = g.below(100);
        most = most.max(search_checked(linear, &mut slot, "fwd", &s, start, false, true).1);
    }
    assert!(
        most > HYBRID_CACHE_CAPACITY,
        "forward lazy DFA: got = {most}"
    );

    // The core engine's reverse lazy DFA: the forward search to the `2` is
    // small, the reverse one to the leftmost start is exponential.
    let re = compile(b"[01]{18}1[01]*2");
    let (linear, built) = built_of(&re).unwrap();
    let mut slot = built.slot();
    let s = random(&mut g, b"01", b"");
    let (found, used) = search_checked(linear, &mut slot, "rev", &s, 0, false, true);
    assert!(
        found.is_none() && used < HYBRID_CACHE_CAPACITY,
        "forward only: got = {used}"
    );
    let mut most = 0;
    for _ in 0..runs {
        let s = random(&mut g, b"01", b"2");
        let (found, used) = search_checked(linear, &mut slot, "rev", &s, 0, false, true);
        assert!(found.is_some());
        most = most.max(used);
    }
    assert!(
        most > HYBRID_CACHE_CAPACITY,
        "reverse lazy DFA: got = {most}"
    );

    // The reverse-inner strategy's own reverse lazy DFA, run from each
    // `@@` back over the part before it.
    let re = compile(b"[a-z0-3]{16}[12][a-z0-3]*@@[a-z]");
    let (linear, built) = built_of(&re).unwrap();
    assert!(
        format!(
            "{:?}",
            super::meta_of(&built.meta, &built.hir).unwrap().0.regex
        )
        .starts_with("Regex { imp: RegexI { strat: ReverseInner")
    );
    let mut slot = built.slot();
    let mut most = 0;
    for _ in 0..runs {
        let s = random(&mut g, b"0123ab", b"@@zz");
        let match_only = g.below(2) == 0;
        let (found, used) = search_checked(linear, &mut slot, "inner", &s, 0, false, match_only);
        assert!(found.is_some());
        most = most.max(used);
    }
    assert!(
        most > HYBRID_CACHE_CAPACITY,
        "reverse-inner lazy DFA: got = {most}"
    );

    // The bounded backtracker: on the longest span it takes, a match
    // leaves a frame for every capture and the untried alternate at every
    // position: more than a lazy DFA can take, and on a 64-bit target
    // (16-byte frames) more than every other term of the bound together.
    let p = b"(?:((((((((a))))))))|a)*x";
    let re = compile(p);
    let (linear, built) = built_of(&re).unwrap();
    let mut slot = built.slot();
    let longest = backtrack_positions(p) - 1;
    let mut most = 0;
    for len in (0..runs).map(|i| longest - 97 * i) {
        let mut s = vec![b'a'; len - 1];
        s.push(b'x');
        let (found, used) = search_checked(linear, &mut slot, "backtrack", &s, 0, false, false);
        assert_eq!(found, Some((0, len)));
        most = most.max(used);
    }
    assert!(
        most > 4 * HYBRID_CACHE_CAPACITY,
        "backtracker frames: got = {most}, wanted > {}",
        4 * HYBRID_CACHE_CAPACITY
    );
    #[cfg(target_pointer_width = "64")]
    assert!(
        most > without(&re, 4),
        "backtracker frames: got = {most}, wanted > {}",
        without(&re, 4)
    );

    // The PikeVM: a capture search of a span too long for the backtracker,
    // of a pattern the one-pass DFA refuses.
    let p = b"((a)|(ab))*x";
    let re = compile(p);
    let (linear, built) = built_of(&re).unwrap();
    let mut slot = built.slot();
    for extra in (0..runs).map(|i| 1 + 1000 * i) {
        let len = backtrack_positions(p) + extra;
        let mut s = vec![b'a'; len - 1];
        s.push(b'x');
        let (found, _) = search_checked(linear, &mut slot, "pikevm", &s, 0, false, false);
        assert_eq!(found, Some((0, len)));
    }

    // The PikeVM's slot table, which its first search makes: many groups
    // and many states, on a span too long for the backtracker and a
    // pattern with too many groups for the one-pass DFA. It takes more
    // than a lazy DFA can, and on a 64-bit target (one-word slots) more
    // than every other term of the bound together.
    let p = format!("^{}[ab]{{4000}}", "()".repeat(300));
    let re = compile(p.as_bytes());
    let (linear, built) = built_of(&re).unwrap();
    let mut slot = built.slot();
    let mut most = 0;
    for _ in 0..runs {
        let s = g.bytes(b"ab", 4000);
        let (found, used) = search_checked(linear, &mut slot, "pikevm table", &s, 0, false, false);
        assert_eq!(found, Some((0, 4000)));
        most = most.max(used);
    }
    assert!(
        most > 4 * HYBRID_CACHE_CAPACITY,
        "PikeVM slot table: got = {most}, wanted > {}",
        4 * HYBRID_CACHE_CAPACITY
    );
    #[cfg(target_pointer_width = "64")]
    assert!(
        most > without(&re, 1),
        "PikeVM slot table: got = {most}, wanted > {}",
        without(&re, 1)
    );

    // The one-pass DFA: an anchored capture search.
    let re = compile(b"^(\\d+)-(\\d+)$");
    let (linear, built) = built_of(&re).unwrap();
    let mut slot = built.slot();
    for _ in 0..runs {
        let (n, m) = (1 + g.below(100_000), 1 + g.below(100_000));
        let mut s = g.bytes(b"0123456789", n);
        s.push(b'-');
        s.extend(g.bytes(b"0123456789", m));
        let (found, _) = search_checked(linear, &mut slot, "onepass", &s, 0, true, false);
        assert_eq!(found, Some((0, s.len())));
    }
}

/// The engines of a pattern's meta engine, each built alone from the
/// pattern's NFA with the meta engine's settings, with a cache each, and
/// the most memory each cache has held. The meta cache's five caches
/// (S-bd1-1) are these engines' own.
struct Engines {
    name: String,
    /// The bound's terms ([`bound_terms`]) for the pattern.
    terms: [usize; 5],
    pikevm: (pikevm::PikeVM, pikevm::Cache, Captures),
    backtrack: Option<(backtrack::BoundedBacktracker, backtrack::Cache, Captures)>,
    onepass: Option<(ra_onepass::DFA, ra_onepass::Cache, Captures)>,
    /// The forward and reverse lazy DFAs.
    lazy: [Option<(hybrid::dfa::DFA, hybrid::dfa::Cache)>; 2],
    /// The most memory seen: PikeVM, backtracker, one-pass, forward lazy
    /// DFA, reverse lazy DFA.
    most: [usize; 5],
}

impl Engines {
    /// `built`'s engines, or `None` when its NFA has no counts.
    fn new(built: &Built, name: &str) -> Option<Engines> {
        let counts = built.shape.counts?;
        let terms = bound_terms(built.shape.capture_slots, counts);
        // As `nfa_pushes` builds it, which is the meta engine's NFA
        // (S-bd1-6), and the meta engine's reverse NFA.
        let config = thompson::Config::new()
            .utf8(false)
            .nfa_size_limit(Some(NFA_SIZE_LIMIT));
        let nfa = thompson::Compiler::new()
            .configure(config.clone())
            .build_from_hir(&built.hir)
            .ok()?;
        let nfarev = thompson::Compiler::new()
            .configure(
                config
                    .which_captures(thompson::WhichCaptures::None)
                    .reverse(true),
            )
            .build_from_hir(&built.hir)
            .ok()?;
        // The meta engine's lazy DFA settings (`meta::wrappers::Hybrid`).
        let lazy = hybrid::dfa::Config::new()
            .starts_for_each_pattern(true)
            .unicode_word_boundary(true)
            .cache_capacity(HYBRID_CACHE_CAPACITY)
            .skip_cache_capacity_check(false)
            .minimum_cache_clear_count(Some(3))
            .minimum_bytes_per_state(Some(10));
        let fwd = hybrid::dfa::Builder::new()
            .configure(lazy.clone())
            .build_from_nfa(nfa.clone())
            .ok();
        let rev = hybrid::dfa::Builder::new()
            .configure(
                lazy.match_kind(regex_automata::MatchKind::All)
                    .specialize_start_states(false),
            )
            .build_from_nfa(nfarev)
            .ok();
        let vm = pikevm::PikeVM::new_from_nfa(nfa.clone()).unwrap();
        let (vm_cache, vm_caps) = (vm.create_cache(), vm.create_captures());
        let backtrack = backtrack::BoundedBacktracker::new_from_nfa(nfa.clone())
            .ok()
            .map(|b| {
                let (c, k) = (b.create_cache(), b.create_captures());
                (b, c, k)
            });
        let onepass = ra_onepass::DFA::new_from_nfa(nfa).ok().map(|d| {
            let (c, k) = (d.create_cache(), d.create_captures());
            (d, c, k)
        });
        let mut engines = Engines {
            name: name.to_string(),
            terms,
            pikevm: (vm, vm_cache, vm_caps),
            backtrack,
            onepass,
            lazy: [
                fwd.map(|d| {
                    let c = d.create_cache();
                    (d, c)
                }),
                rev.map(|d| {
                    let c = d.create_cache();
                    (d, c)
                }),
            ],
            most: [0; 5],
        };
        // A new cache is within each term too.
        engines.check();
        Some(engines)
    }

    /// Each engine's search of `subject` from `start`, then each cache's
    /// memory checked against its term.
    fn search(&mut self, subject: &[u8], start: usize, anchored: bool) {
        let input = Input::new(subject).range(start..).anchored(if anchored {
            Anchored::Yes
        } else {
            Anchored::No
        });
        let (vm, cache, caps) = &mut self.pikevm;
        vm.search(cache, &input, caps);
        // The backtracker refuses spans past its visited capacity, as the
        // meta engine never runs it on them.
        if let Some((b, cache, caps)) = &mut self.backtrack {
            let _ = b.try_search(cache, &input, caps);
        }
        if let Some((d, cache, caps)) = &mut self.onepass {
            let _ = d.try_search(cache, &input.clone().anchored(Anchored::Yes), caps);
        }
        if let Some((d, cache)) = &mut self.lazy[0] {
            let _ = d.try_search_fwd(cache, &input);
        }
        if let Some((d, cache)) = &mut self.lazy[1] {
            let _ = d.try_search_rev(cache, &input);
        }
        self.check();
    }

    /// Each cache within its engine's term: S-bd1-3, S-bd1-5, S-bd1-2 and
    /// S-bd1-4 (one lazy DFA, a third of the lazy DFAs' term).
    fn check(&mut self) {
        let lazy_one = self.terms[2] / LAZY_DFAS;
        let used = [
            self.pikevm.1.memory_usage(),
            self.backtrack.as_ref().map_or(0, |b| b.1.memory_usage()),
            self.onepass.as_ref().map_or(0, |d| d.1.memory_usage()),
            self.lazy[0].as_ref().map_or(0, |d| d.1.memory_usage()),
            self.lazy[1].as_ref().map_or(0, |d| d.1.memory_usage()),
        ];
        let terms = [
            ("PikeVM, S-bd1-3", self.terms[1]),
            ("backtracker, S-bd1-5", self.terms[3] + self.terms[4]),
            ("one-pass DFA, S-bd1-2", self.terms[0]),
            ("forward lazy DFA, S-bd1-4", lazy_one),
            ("reverse lazy DFA, S-bd1-4", lazy_one),
        ];
        for (i, (engine, term)) in terms.into_iter().enumerate() {
            assert!(
                used[i] <= term,
                "/{}/: {engine} cache: got = {}, wanted <= {term}",
                self.name,
                used[i]
            );
            self.most[i] = self.most[i].max(used[i]);
        }
    }
}

/// Each engine's growth rule alone (S-bd1-2 to S-bd1-5), on the corpus
/// and on the patterns that drive each engine to its most memory, each
/// checked to reach a good part of its term.
fn engine_terms_hold(effort: &Effort) {
    let mut g = Gen(0x5eed_5422_b0bd_0003);
    let run = |re: &Regex, name: &str, subjects: &[Vec<u8>], g: &mut Gen, searches: usize| {
        let (_, built) = built_of(re).unwrap();
        let mut engines = Engines::new(built, name)?;
        for _ in 0..searches {
            let s = &subjects[g.below(subjects.len())];
            let start = if g.below(2) == 0 {
                0
            } else {
                g.below(s.len() + 1)
            };
            engines.search(s, start, g.below(4) == 0);
        }
        Some(engines.most)
    };
    let mut patterns = 0;
    for (pattern, options, given) in corpus() {
        let Ok(re) = Regex::new_tiered_up(&pattern, &CompileOptions::with_options(options)) else {
            continue;
        };
        if built_of(&re).is_none() {
            continue;
        }
        let name = String::from_utf8_lossy(&pattern);
        let subjects = subjects_for(&pattern, &given, &mut g, effort.max_len);
        if run(&re, &name, &subjects, &mut g, effort.searches).is_some() {
            patterns += 1;
        }
    }
    assert!(
        patterns > 1000,
        "corpus patterns with every engine checked: got = {patterns}, wanted > 1000"
    );

    let compile = |p: &[u8]| Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
    let mut random = |alphabet: &[u8], tail: &[u8]| {
        let mut s = g.bytes(alphabet, 200_000);
        s.extend_from_slice(tail);
        s
    };
    let lazy = random(b"01", b"2");
    let backtrack = {
        let p = b"(?:((((((((a))))))))|a)*x";
        let mut s = vec![b'a'; backtrack_positions(p) - 2];
        s.push(b'x');
        s
    };
    let table = random(b"ab", b"")[..4000].to_vec();
    let table_pattern = format!("^{}[ab]{{4000}}", "()".repeat(300));
    let mut g = Gen(0x5eed_5422_b0bd_0004);
    let drive: [(&[u8], usize, Vec<u8>); 5] = [
        (b"[01]*1[01]{18}2", 3, lazy.clone()),
        (b"[01]{18}1[01]*2", 4, lazy),
        (b"(?:((((((((a))))))))|a)*x", 1, backtrack),
        (table_pattern.as_bytes(), 0, table),
        (b"^(\\d+)-(\\d+)$", 2, b"123456-7890".repeat(1000)),
    ];
    for (p, engine, subject) in drive {
        let re = compile(p);
        let name = String::from_utf8_lossy(p);
        let (_, built) = built_of(&re).unwrap();
        let mut engines = Engines::new(built, &name).unwrap();
        for _ in 0..effort.big {
            engines.search(&subject, 0, false);
            engines.search(&subject, g.below(100), false);
        }
        // Each pattern drives its engine to a good part of its term: a
        // lazy DFA past half its capacity (it clears its cache when the
        // next state would not fit), the backtracker's frames past its
        // visited set, the PikeVM's table and the one-pass slots in use.
        let floor = match engine {
            3 | 4 => HYBRID_CACHE_CAPACITY / 2,
            1 => engines.terms[3],
            _ => 0,
        };
        assert!(
            engines.most[engine] > floor,
            "/{name}/: engine {engine}: got = {}, wanted > {floor}",
            engines.most[engine]
        );
    }
}

#[test]
fn memory_bound_holds() {
    corpus_property(&CI);
    engine_property(&CI);
}

#[test]
#[ignore = "long: run with --ignored"]
fn memory_bound_holds_long() {
    corpus_property(&LONG);
    engine_property(&LONG);
}

#[test]
fn each_engine_within_its_term() {
    engine_terms_hold(&CI);
}

#[test]
#[ignore = "long: run with --ignored"]
fn each_engine_within_its_term_long() {
    engine_terms_hold(&LONG);
}

/// A PikeVM search state grows with the NFA's states times its capture
/// slots. Past [`PIKEVM_CAP`] the pattern builds no automaton and runs on
/// the VM with the same answer; within it, it builds, and its search
/// state stays within the bound.
#[test]
fn pikevm_state_within_its_cap() {
    let compile = |p: &[u8]| Regex::new_tiered_up(p, &CompileOptions::default()).unwrap();
    let subject = [b"x".repeat(40), b"y".to_vec()].concat();
    for (groups, built) in [(30, true), (300, false)] {
        let pattern = format!("{}(x{{1,30000}})y", "()".repeat(groups));
        let re = compile(pattern.as_bytes());
        let linear = re.program().linear().unwrap();
        let counts = counts_of(&re);
        let term = bound_terms(counts.slots, counts)[1];
        assert_eq!(term <= PIKEVM_CAP, built, "{groups} groups: term = {term}");
        assert_eq!(linear.regex().is_some(), built, "{groups} groups");
        if let Some(built) = linear.regex() {
            let mut slot = built.slot();
            // Its memory is checked against the bound (BD1) there.
            let (found, _) = search_checked(linear, &mut slot, "cap", &subject, 0, false, false);
            assert_eq!(found, Some((0, 41)));
        }
        let mut ov = vec![usize::MAX; 2 * (groups + 2)];
        let mut st = crate::regex::MatchState::new();
        let o = re
            .match_at(&subject, 0, &MatchOptions::default(), &mut st, &mut ov)
            .unwrap();
        assert_eq!(o.status, MatchStatus::Matched, "{groups} groups");
        assert_eq!(&ov[..2], &[0, 41]);
        assert_eq!(&ov[2 * groups + 2..], &[0, 40]);
    }
}

/// BD1's per-engine premises (S-bd1-1 to S-bd1-6) hold of regex-automata
/// 0.4.18 by review of its source. A release that changes any engine's
/// cache or its accounting can break them unseen, so another release needs
/// the review again before this passes.
#[test]
fn regex_automata_is_the_reviewed_release() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../Cargo.lock");
    let lock = std::fs::read_to_string(path).unwrap();
    let resolved: Vec<&str> = lock
        .split("[[package]]")
        .filter(|p| p.lines().any(|l| l.trim() == "name = \"regex-automata\""))
        .filter_map(|p| p.lines().find_map(|l| l.trim().strip_prefix("version = ")))
        .map(|v| v.trim_matches('"'))
        .collect();
    assert_eq!(
        resolved,
        [REVIEWED_REGEX_AUTOMATA],
        "Cargo.lock resolves regex-automata {resolved:?}, but BD1's per-engine premises \
         (S-bd1-1 to S-bd1-6: each cache in a search state within its engine's term) were \
         reviewed against {REVIEWED_REGEX_AUTOMATA} only. Re-review them against the new \
         release (meta::Cache::memory_usage and each engine's cache: PikeVM, bounded \
         backtracker, one-pass DFA, every lazy DFA the meta strategies build, and the NFA \
         compiler), update REVIEWED_REGEX_AUTOMATA and the rows in verus/theorems/BD1.md, \
         and run memory_bound_holds_long and each_engine_within_its_term_long."
    );
}
