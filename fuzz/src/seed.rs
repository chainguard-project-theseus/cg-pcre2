//! The seed corpus: every pattern in upstream's vendored testinput files
//! (`tests/upstream/testdata`), with the compile options its modifiers set,
//! once per subject line (or once with an empty subject).
//!
//! Then the consumer tests' and workloads' inputs (`crate::consumers`).
//!
//! When `CG_PCRE2_CORPORA` names a directory, every `testinput-*` file in it
//! (the real-world corpora `ci/corpora.sh` writes in pcre2test input
//! format, #202) is read the same way.
//!
//! The pattern's option modifiers set the compile option words, and each
//! subject line's modifiers ([`Matching`], #1575) the match options word,
//! the ovector size, the start offset and, for the differential driver,
//! the DFA bit and a replacement with its trailer. The fuzzer mutates the
//! rest of the header. Inputs longer than [`MAX_LEN`](crate::MAX_LEN) are
//! left out.

use std::path::{Path, PathBuf};

use cg_pcre2::dfa::DFA_SHORTEST;
use cg_pcre2::options::*;
use cg_pcre2::substitute::{
    SUBSTITUTE_EXTENDED, SUBSTITUTE_GLOBAL, SUBSTITUTE_LITERAL, SUBSTITUTE_MATCHED,
    SUBSTITUTE_OVERFLOW_LENGTH, SUBSTITUTE_REPLACEMENT_ONLY, SUBSTITUTE_UNKNOWN_UNSET,
    SUBSTITUTE_UNSET_EMPTY,
};
use cg_pcre2_testdata::{
    Block, COMPILE_BITS, EXTRA_BITS, MATCH_BITS, Modifier, Subject, TestFile, bit,
};

use crate::HEADER_LEN;

/// The `PCRE2_SUBSTITUTE_*` bits pcre2test's modifiers set for
/// `pcre2_substitute` (`global` gives `SUBSTITUTE_GLOBAL` there).
const SUBSTITUTE_BITS: &[(&str, u32)] = &[
    ("global", SUBSTITUTE_GLOBAL),
    ("substitute_extended", SUBSTITUTE_EXTENDED),
    ("substitute_literal", SUBSTITUTE_LITERAL),
    ("substitute_matched", SUBSTITUTE_MATCHED),
    ("substitute_overflow_length", SUBSTITUTE_OVERFLOW_LENGTH),
    ("substitute_replacement_only", SUBSTITUTE_REPLACEMENT_ONLY),
    ("substitute_unknown_unset", SUBSTITUTE_UNKNOWN_UNSET),
    ("substitute_unset_empty", SUBSTITUTE_UNSET_EMPTY),
];

/// The most ovector pairs the header holds (bits 1-7 of byte 13).
const MAX_PAIRS: u8 = 127;

/// The differential driver's match and depth limits at the limits byte's
/// indexes 1 to 3 (`fuzz/diff/driver.c`; index 0 is the library default).
const DIFF_LIMITS: [u64; 3] = [100, 10_000, 1_000_000];

/// Its heap limits (KiB) at indexes 1 to 3.
const DIFF_HEAP_LIMITS_KIB: [u64; 3] = [16, 1_024, 65_536];

/// The index of the smallest of `table`'s limits at or above `n`; 0 (the
/// library default) above them all.
fn limit_index(table: &[u64; 3], n: u64) -> u8 {
    match table.iter().position(|&l| n <= l) {
        Some(0) => 1,
        Some(1) => 2,
        Some(_) => 3,
        None => 0,
    }
}

/// Sets the two bits at `shift` of a limits byte to `index`.
fn set_limit(limits: &mut u8, shift: u8, index: u8) {
    *limits = (*limits & !(3 << shift)) | (index << shift);
}

/// What a subject line's modifiers set in a seed's header (#1575). The
/// `regex` targets read the match options, ovector size and start offset;
/// the differential driver reads all of it (`fuzz/diff/README.md`, "Input
/// format").
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Matching {
    /// The match options word (header bytes 8 to 11): the match option
    /// modifiers' bits, `PCRE2_DFA_SHORTEST` for `dfa_shortest`, and with a
    /// replacement the `PCRE2_SUBSTITUTE_*` bits.
    pub options: u32,
    /// `ovector=`, at most 127 (0, as pcre2test's `ovector=0`, sizes the
    /// match data from the pattern).
    pub pairs: u8,
    /// `offset=`, at most 255.
    pub start: u8,
    /// Bits 0-5 of the limits byte: `match_limit=`, `depth_limit=` (or
    /// `recursion_limit=`) and `heap_limit=`, each the index of the
    /// smallest of the driver's limits at or above the value, or 0 (its
    /// library default) above them all. Without them a subject that
    /// relies on a limit to end (testinput2's `(?0)` with
    /// `disable_recurseloop_check,match_limit=100`) runs the driver out of
    /// memory under the library's defaults. The `regex` targets' tables
    /// differ, and their index 0 is already small.
    pub limits: u8,
    /// `dfa`: limits bit 6, the driver's `pcre2_dfa_match` stage.
    pub dfa: bool,
    /// `replace=`, without a leading `[n]` buffer size (pcre2test reads
    /// no escapes in it): limits bit 7 and the trailer.
    pub replacement: Option<Vec<u8>>,
}

impl Matching {
    /// The fields `mods` set, in order, so a later modifier wins. Modifiers
    /// that set none of them are ignored.
    pub fn from_modifiers<'a>(mods: impl IntoIterator<Item = &'a Modifier>) -> Matching {
        let mut m = Matching::default();
        let mut substitute = 0;
        for x in mods {
            if let Some(b) = bit(MATCH_BITS, x.name) {
                set(&mut m.options, b, x.off);
            } else if let Some(b) = bit(SUBSTITUTE_BITS, x.name) {
                set(&mut substitute, b, x.off);
            } else {
                match x.name {
                    "offset" | "startoffset" => {
                        if let Some(n) = x.number() {
                            m.start = u8::try_from(n).unwrap_or(u8::MAX);
                        }
                    }
                    "ovector" => {
                        if let Some(n) = x.number() {
                            m.pairs = u8::try_from(n).map_or(MAX_PAIRS, |n| n.min(MAX_PAIRS));
                        }
                    }
                    "match_limit" | "depth_limit" | "recursion_limit" | "heap_limit" => {
                        if let Some(n) = x.number() {
                            let (shift, table) = match x.name {
                                "match_limit" => (0, &DIFF_LIMITS),
                                "heap_limit" => (4, &DIFF_HEAP_LIMITS_KIB),
                                _ => (2, &DIFF_LIMITS),
                            };
                            set_limit(&mut m.limits, shift, limit_index(table, n));
                        }
                    }
                    "dfa" => m.dfa = !x.off,
                    "dfa_shortest" => set(&mut m.options, DFA_SHORTEST, x.off),
                    "replace" => m.replacement = x.value.as_deref().map(replacement),
                    _ => {}
                }
            }
        }
        if m.replacement.is_some() {
            m.options |= substitute;
        }
        m
    }

    /// The modifiers in force on `subject` of `block`: the `#subject`
    /// defaults, then of the pattern's only those pcre2test copies into a
    /// subject's controls (`replace=`, `global` and the `substitute_*`
    /// controls: `CTL_ALLPD`, `CTL2_ALLPD` and the replacement in
    /// pcre2test_inc.h's subject setup), then the line's own. A pattern's
    /// option modifiers set its compile options only, so `/abc/endanchored`
    /// sets `PCRE2_ENDANCHORED` at compile time and not in the match word.
    pub fn of(block: &Block, subject: &Subject) -> Matching {
        let pattern = block
            .modifiers
            .as_deref()
            .unwrap_or_default()
            .iter()
            .filter(|m| m.name == "replace" || bit(SUBSTITUTE_BITS, m.name).is_some());
        let line = subject
            .parsed
            .as_ref()
            .map_or(&[][..], |l| l.modifiers.as_slice());
        Matching::from_modifiers(subject.defaults.iter().chain(pattern).chain(line))
    }

    /// Writes the fields into `header`, an encoded seed's header (at least
    /// [`HEADER_LEN`] bytes); `trailer` says whether a trailer follows the
    /// subject (limits bit 7).
    pub(crate) fn apply(&self, header: &mut [u8], trailer: bool) {
        header[8..12].copy_from_slice(&self.options.to_le_bytes());
        header[13] |= self.pairs << 1;
        header[14] |= (self.limits & 0x3f) | u8::from(self.dfa) << 6 | u8::from(trailer) << 7;
        header[15] = self.start;
    }
}

/// pcre2test's replacement text: a leading `[n]` sets the output buffer's
/// size and is not part of it.
fn replacement(value: &str) -> Vec<u8> {
    let v = value.as_bytes();
    if let Some(rest) = v.strip_prefix(b"[") {
        let digits = rest.iter().take_while(|b| b.is_ascii_digit()).count();
        if let Some(text) = rest.get(digits..).and_then(|r| r.strip_prefix(b"]")) {
            return text.to_vec();
        }
    }
    v.to_vec()
}

/// Encodes an 8-bit seed: `crate::encode`'s, with the header fields `m`
/// sets, and where `m` has a replacement of at most 255 bytes, the trailer
/// (the replacement, then its length) after the subject.
pub fn encode(
    options: u32,
    extra_options: u32,
    pattern: &[u8],
    subject: &[u8],
    m: &Matching,
) -> Option<Vec<u8>> {
    let trailer = m
        .replacement
        .as_deref()
        .and_then(|r| Some((r, u8::try_from(r.len()).ok()?)));
    let mut s = subject.to_vec();
    if let Some((r, n)) = trailer {
        s.extend_from_slice(r);
        s.push(n);
    }
    let mut out = crate::encode(options, extra_options, pattern, &s)?;
    m.apply(&mut out[..HEADER_LEN], trailer.is_some());
    Some(out)
}

fn set(word: &mut u32, b: u32, off: bool) {
    if off {
        *word &= !b;
    } else {
        *word |= b;
    }
}

/// The compile option words `mods` set.
pub(crate) fn options(mods: &[Modifier]) -> (u32, u32) {
    let (mut options, mut extra) = (0, 0);
    for m in mods {
        if m.name == "extended" && m.short && options & EXTENDED != 0 {
            options = (options & !EXTENDED) | EXTENDED_MORE;
        } else if let Some(b) = bit(COMPILE_BITS, m.name) {
            set(&mut options, b, m.off);
        } else if let Some(b) = bit(EXTRA_BITS, m.name) {
            set(&mut extra, b, m.off);
        }
    }
    (options, extra)
}

/// The seed inputs from one parsed testinput file.
pub fn seeds(file: &TestFile) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for block in &file.blocks {
        let Ok(pattern) = &block.pattern else {
            continue;
        };
        let (options, extra) = block.modifiers.as_deref().map_or((0, 0), self::options);
        let utf = options & UTF != 0;
        let mut subjects: Vec<(Vec<u8>, Matching)> = block
            .subjects
            .iter()
            .filter_map(|s| {
                let units = s.parsed.as_ref().ok()?.encode(utf).ok()?;
                Some((units, Matching::of(block, s)))
            })
            .collect();
        if subjects.is_empty() {
            subjects.push((Vec::new(), Matching::default()));
        }
        out.extend(
            subjects
                .iter()
                .filter_map(|(s, m)| encode(options, extra, pattern, s, m)),
        );
    }
    out
}

/// The seed inputs from every `testinput-*` file in `dir`, in name order;
/// none when `dir` does not exist. The files have no testoutput, so each
/// is parsed against itself, which echoes every line.
pub fn corpora(dir: &Path) -> Vec<Vec<u8>> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut paths: Vec<PathBuf> = entries
        .filter_map(|e| Some(e.ok()?.path()))
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("testinput-"))
        })
        .collect();
    paths.sort();
    paths
        .iter()
        .filter_map(|p| {
            let input = std::fs::read(p).ok()?;
            let name = p.file_name()?.to_string_lossy().into_owned();
            Some(seeds(&cg_pcre2_testdata::parse(&name, &input, &input)))
        })
        .flatten()
        .collect()
}

/// Every testinput file that parses, in order, then the consumer tests'
/// and workloads' inputs (`crate::consumers`), then the corpora in
/// `CG_PCRE2_CORPORA` when it is set.
pub fn all() -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = (1..=29)
        .filter_map(|n| cg_pcre2_testdata::load(n).ok())
        .flat_map(|f| seeds(&f))
        .collect();
    out.extend(crate::consumers::seeds());
    if let Some(dir) = std::env::var_os("CG_PCRE2_CORPORA") {
        out.extend(corpora(Path::new(&dir)));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn testinput1_gives_seeds_that_pass() {
        let file = cg_pcre2_testdata::load(1).unwrap();
        let seeds = seeds(&file);
        assert!(seeds.len() > 1000, "{} seeds", seeds.len());
        for s in seeds.iter().take(500) {
            crate::check(s);
        }
    }

    #[test]
    fn corpora_files_give_seeds() {
        let dir =
            std::env::temp_dir().join(format!("cg-pcre2-fuzz-corpora-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("testinput-demo"),
            b"# a comment\n\n/ab+c/i\n    abbc\n    xyz\n\n/[0-9]{2}/\n    12\n",
        )
        .unwrap();
        std::fs::write(dir.join("README"), b"/not a seed/\n").unwrap();
        let got = corpora(&dir);
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!(
            got,
            [
                crate::encode(CASELESS, 0, b"ab+c", b"abbc").unwrap(),
                crate::encode(CASELESS, 0, b"ab+c", b"xyz").unwrap(),
                crate::encode(0, 0, b"[0-9]{2}", b"12").unwrap(),
            ]
        );
        // Negative: no directory, no seeds.
        assert!(corpora(&dir).is_empty());
    }

    fn mods(text: &str) -> Matching {
        Matching::from_modifiers(&cg_pcre2_testdata::parse_modifiers(text.as_bytes()).unwrap())
    }

    #[test]
    fn subject_modifiers_set_the_match_fields() {
        for (name, b) in MATCH_BITS {
            assert_eq!(mods(name).options, *b, "{name}");
        }
        assert_eq!(
            mods("notbol,ps,anchored").options,
            NOTBOL | PARTIAL_SOFT | ANCHORED
        );
        assert_eq!(mods("notbol,-notbol").options, 0);
        assert_eq!(mods("offset=2").start, 2);
        assert_eq!(mods("offset=255").start, 255);
        assert_eq!(mods("offset=70000").start, 255);
        assert_eq!(mods("ovector=1").pairs, 1);
        assert_eq!(mods("ovector=0").pairs, 0);
        assert_eq!(mods("ovector=133").pairs, 127);
        assert!(mods("dfa").dfa);
        assert_eq!(mods("dfa,dfa_shortest").options, DFA_SHORTEST);
        let r = mods("replace=[20]<$1>,global,substitute_extended,substitute_unset_empty");
        assert_eq!(r.replacement.as_deref(), Some(&b"<$1>"[..]));
        assert_eq!(
            r.options,
            SUBSTITUTE_GLOBAL | SUBSTITUTE_EXTENDED | SUBSTITUTE_UNSET_EMPTY
        );
        assert_eq!(
            mods("replace=[x]y").replacement.as_deref(),
            Some(&b"[x]y"[..])
        );
        // Negative: without a replacement the substitute controls set
        // nothing (`global` alone is pcre2test's repeated match).
        assert_eq!(mods("global,substitute_extended"), Matching::default());
        // The limits: the driver's smallest limit at or above the value.
        assert_eq!(mods("match_limit=100").limits, 1);
        assert_eq!(mods("match_limit=101").limits, 2);
        assert_eq!(mods("match_limit=1000000").limits, 3);
        assert_eq!(mods("match_limit=1000001").limits, 0);
        assert_eq!(mods("depth_limit=10").limits, 1 << 2);
        assert_eq!(mods("recursion_limit=5000").limits, 2 << 2);
        assert_eq!(mods("heap_limit=0").limits, 1 << 4);
        assert_eq!(mods("heap_limit=1025").limits, 3 << 4);
        assert_eq!(
            mods("match_limit=5,heap_limit=20,match_limit=50000").limits,
            3 | 2 << 4
        );
        // Negative: modifiers that set none of the fields are ignored.
        assert_eq!(
            mods("aftertext,mark,jitstack=10,zero_terminate,offset_limit=5,copy=1"),
            Matching::default()
        );
    }

    #[test]
    fn seeds_carry_the_subject_modifiers() {
        let input =
            b"#subject dfa\n\n/a(b)c/\n    xabc\\=notbol,offset=1,ovector=2,match_limit=100\n    \
            abc\\=-dfa,mark\n\n/b/replace=X,global\n    abc\n    abc\\=replace=[9]YZ\n\n\
            /abc/endanchored\n    abc\n\n/\\w+|^$/replace=<$&>,global\n    \\=null_subject\n";
        let file = cg_pcre2_testdata::parse("testinput-demo", input, input);
        let got = seeds(&file);
        let m = |options, pairs, start, dfa, replacement: Option<&[u8]>| Matching {
            options,
            pairs,
            start,
            limits: 0,
            dfa,
            replacement: replacement.map(<[u8]>::to_vec),
        };
        let want = [
            encode(
                0,
                0,
                b"a(b)c",
                b"xabc",
                &Matching {
                    limits: 1,
                    ..m(NOTBOL, 2, 1, true, None)
                },
            ),
            encode(0, 0, b"a(b)c", b"abc", &m(0, 0, 0, false, None)),
            encode(
                0,
                0,
                b"b",
                b"abc",
                &m(SUBSTITUTE_GLOBAL, 0, 0, true, Some(b"X")),
            ),
            encode(
                0,
                0,
                b"b",
                b"abc",
                &m(SUBSTITUTE_GLOBAL, 0, 0, true, Some(b"YZ")),
            ),
            // The pattern's `endanchored` is a compile option only.
            encode(ENDANCHORED, 0, b"abc", b"abc", &m(0, 0, 0, true, None)),
            encode(
                0,
                0,
                b"\\w+|^$",
                b"",
                &m(SUBSTITUTE_GLOBAL, 0, 0, true, Some(b"<$&>")),
            ),
        ]
        .map(Option::unwrap);
        assert_eq!(got, want);
        // The `regex` target's decoder leaves the trailer out of the
        // subject, as the differential driver does.
        let subjects: Vec<&[u8]> = got
            .iter()
            .map(|s| crate::Input::decode(s).unwrap().subject)
            .collect();
        assert_eq!(
            subjects,
            [&b"xabc"[..], b"abc", b"abc", b"abc", b"abc", b""]
        );
        assert_eq!(crate::Input::decode(&got[4]).unwrap().matching.options, 0);
        assert!(got[5].ends_with(b"<$&>\x04"), "{:?}", got[5]);
        // The header the decoders read.
        let h = &got[0][..HEADER_LEN];
        assert_eq!(h[8..12], NOTBOL.to_le_bytes());
        assert_eq!((h[13], h[14], h[15]), (2 << 1, 1 << 6 | 1, 1));
        assert_eq!(got[1][14], 0);
        // With a replacement: limits bit 7, then the trailer.
        assert_eq!(got[3][14], 1 << 6 | 1 << 7);
        assert!(got[3].ends_with(b"abcYZ\x02"), "{:?}", got[3]);
        for s in &got {
            crate::check(s);
        }
        // Negative: a replacement longer than 255 bytes gets no trailer.
        let long = m(0, 0, 0, false, Some(&[b'x'; 256]));
        let s = encode(0, 0, b"b", b"abc", &long).unwrap();
        assert_eq!((s[14], s.len()), (0, HEADER_LEN + 4));
    }

    /// The CVE reproducers #1575 names come out with their subject
    /// modifiers.
    #[test]
    fn cve_seeds_keep_their_subject_modifiers() {
        let find = |n, line| {
            let file = cg_pcre2_testdata::load(n).unwrap();
            let block = file.blocks.iter().find(|b| b.line == line).unwrap();
            Matching::of(block, &block.subjects[0])
        };
        // CVE-2026-89156: testinput17:361, `\=offset=2,ps`.
        let m = find(17, 361);
        assert_eq!((m.options, m.start), (PARTIAL_SOFT, 2));
        // CVE-2026-86145: testinput6:5270, the DFA.
        assert!(find(6, 5270).dfa);
    }

    /// testinput2:8266's `\w+|^$` with `replace=<$&>,global`: the engine
    /// targets see each subject without the trailer, `null_subject`'s
    /// empty one included, so it can still take the empty match.
    #[test]
    fn decoded_subjects_leave_out_the_trailer() {
        let file = cg_pcre2_testdata::load(2).unwrap();
        let block = file.blocks.iter().find(|b| b.line == 8266).unwrap();
        let one = TestFile {
            name: file.name.clone(),
            blocks: vec![block.clone()],
            errors: Vec::new(),
        };
        let got = seeds(&one);
        let subjects: Vec<(&[u8], usize)> = got
            .iter()
            .map(|s| {
                let input = crate::Input::decode(s).unwrap();
                (input.subject, input.start)
            })
            .collect();
        assert_eq!(
            subjects,
            [
                (&b":::"[..], 0),
                (b"", 0),
                (b"foo", 0),
                (b"", 0),
                (b"foo|bar", 1)
            ]
        );
        for s in &got {
            assert_eq!(s[crate::LIMITS_AT] & crate::TRAILER, crate::TRAILER);
            assert!(s.ends_with(b"<$&>\x04"), "{s:?}");
            crate::check(s);
        }
        // Negative: without bit 7 the same bytes are all subject.
        let mut plain = got[1].clone();
        plain[crate::LIMITS_AT] &= !crate::TRAILER;
        assert_eq!(crate::Input::decode(&plain).unwrap().subject, b"<$&>\x04");
    }

    /// The whole corpus through the check, without libFuzzer
    /// (`cargo test --release -- --ignored`).
    #[test]
    #[ignore = "slow; ci/fuzz.sh runs the corpus"]
    fn every_seed_passes() {
        for s in all() {
            crate::check(&s);
        }
    }
}
