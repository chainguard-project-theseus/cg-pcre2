// The dense DFA against the meta engine it stands in for.

use super::*;
use crate::options::{
    CASELESS, CompileOptions, DOTALL, EXTENDED, MATCH_INVALID_UTF, MULTILINE, UCP, UTF,
};
use crate::regex::Regex;
use regex_automata::{Anchored, Input};

/// The patterns of the consumers the dense DFA is for (Varnish's and
/// HAProxy's URL and header tests, GNU grep's), and shapes around them.
const SHAPES: &[(&[u8], u32, &[u8])] = &[
    (
        br"EXPORT_SYMBOL(_GPL)?\(\w+\)",
        0,
        b"x\nEXPORT_SYMBOL(foo);\nEXPORT_SYMBOL_GPL(bar_2);\nEXPORT_SYMBOL(\n",
    ),
    (
        br"(bot|crawler|spider)",
        CASELESS,
        b"Mozilla/5.0 (compatible; Googlebot/2.1) CRAWLER x spide",
    ),
    (br"^/api/v1/orders/[0-9]+", 0, b"/api/v1/orders/123/items"),
    (br"^/(static|assets)/", 0, b"/assets/app.js"),
    (br"\.(css|js|png|jpg|gif|ico)", 0, b"/a/b.cs/c.css?x=1.png"),
    (br"^/health", 0, b"/healthz"),
    (
        br"(?:^|;)\s*session=[a-f0-9]{8}",
        0,
        b"a=1; session=deadbeef; session=12345678",
    ),
    (br"\bfoo\b", 0, b"foo food afoo foo_ (foo) foo"),
    (br"\Bo\B", 0, b"foo o boo"),
    (br"^line$", MULTILINE, b"x\nline\nline2\nline"),
    (br"a$", MULTILINE, b"ba\nca\r\nda"),
    (br"\Aab|cd\z", 0, b"abxcd cdab cd"),
    (br"a+?b", 0, b"aaab ab b"),
    (br"(a|ab)(c|bcd)", 0, b"abcd abc"),
    (br"x*", 0, b"aaxxb"),
    (br"[^\n]*\n", 0, b"one\ntwo\n\nthree"),
    (
        br"caf\x{e9}+",
        UTF,
        "caf\u{e9}\u{e9} cafe caf\u{e9}".as_bytes(),
    ),
    (br".", UTF, "a\u{e9}\u{10000}".as_bytes()),
    (
        br"\w+@\w+\.com",
        0,
        b"mail me: a@b.com, x@y.org, long_name@host.com",
    ),
    // A tail `$` or `\Z`: the synthetic group takes a final newline.
    (br"^/api/v1/users/[0-9]+$", 0, b"/api/v1/users/42\n"),
    (
        br"^/api/v1/users/[0-9]+/[a-z]+/[0-9]+$",
        0,
        b"/api/v1/users/42/posts/7",
    ),
    (br"(?i)^/users/[a-z0-9-]+$", 0, b"/USERS/ab-9\n"),
    (br"^/admin/users(/[0-9]+)?$", 0, b"/admin/users/12"),
    (br"a\n?$", 0, b"xa\n"),
    (br"a\n??$", 0, b"xa\n"),
    (br"b\Z", 0, b"ab\nab\n"),
    (br"\n$", 0, b"\n\n"),
    (br"x*$", 0, b"axx\n"),
    // A start that loops on every ASCII unit (`Exit::High`), git grep's.
    (
        br"[^\x00-\x7f]+",
        0,
        b"plain \xc3\xa9t\xc3\xa9 and \xff more ascii text past 32 units \x80",
    ),
    (
        br"[^\x00-\x7f]+",
        UTF,
        "plain \u{e9}t\u{e9} and long ascii text past 32 units \u{10000}".as_bytes(),
    ),
    // git grep's in C.UTF-8 (#1266), over invalid UTF-8 too.
    (
        br"[^\x00-\x7f]+",
        UTF | UCP | MULTILINE | MATCH_INVALID_UTF,
        b"plain \xc3\xa9t\xc3\xa9 \xff\x80 cut \xe2\x82 ascii text past 32 units \xf0\x90\x80\x80",
    ),
    // An unanchored start that is no run, skipped unit by unit with its
    // row read once (#1256), PHP's preg_split.
    (
        br"\s*[,;]\s*|\s+",
        0,
        b"the of, Holmes and ;  value  timeout;user ,x",
    ),
    // Prefixes whose first units are a run (#1278), grep's.
    (
        br"timed out|refused|unreachable|reset by peer",
        0,
        b"upstream reset by peer; retry timed ou refused unreachable",
    ),
];

/// The fuel the tests that check tables build with: the budget before
/// #1325, so they check the tables of the larger corpus patterns too.
const TEST_FUEL: u64 = 1 << 22;

/// Builds `hir`'s forward and reverse tables with `build_table`, as
/// `build_with` does (with the successor memo or without it, and with
/// `slow` for the forward table's slow-start give-up), and asserts
/// `Table::check` on each table it returns; the number checked.
/// `build_with` drops a table the check refuses in a debug build, which
/// the meta engine then answers for, so only this makes a refusal fail.
fn check_built_tables(
    hir: &Hir,
    newline: u8,
    synthetic: Option<u32>,
    memo: bool,
    slow: bool,
    name: &str,
) -> usize {
    let tail = synthetic.map(|g| g as usize * 2);
    let mut tables = 0;
    for reverse in [false, true] {
        let Some((nodes, unanchored, anchored, classes)) =
            nfa_read(hir, newline, reverse, !reverse && tail.is_some())
        else {
            continue;
        };
        if !nodes_ok(&nodes) {
            continue;
        }
        let tail = if reverse { None } else { tail };
        let slow = slow && !reverse && unanchored != anchored;
        if let Some(t) = build_table(
            &nodes, tail, unanchored, anchored, classes, newline, reverse, memo, slow, TEST_FUEL,
        ) {
            assert!(
                t.check(),
                "{name}: check refused the table (reverse {reverse}, memo {memo}, slow start {slow})"
            );
            tables += 1;
        }
    }
    tables
}

/// Compares the dense DFA of `re`'s linear pattern with the meta engine's
/// match-only search, unanchored and anchored, at every start of every
/// subject: the match's start and end. `counts`: linear patterns, dense
/// DFAs, searches.
fn compare(re: &Regex, subjects: &[Vec<u8>], name: &str, counts: &mut (usize, usize, usize)) {
    let Some(lin) = re.program().linear() else {
        return;
    };
    let Some(built) = lin.regex() else { return };
    counts.0 += 1;
    check_built_tables(
        &built.hir,
        lin.facts.newline,
        lin.facts.synthetic,
        true,
        false,
        name,
    );
    let Some(d) = build(&built.hir, lin.facts.newline, lin.facts.synthetic) else {
        return;
    };
    let regex = &crate::linear::meta_of(&built.meta, &built.hir)
        .unwrap()
        .0
        .regex;
    let mut caps = regex.create_captures();
    counts.1 += 1;
    for s in subjects {
        for start in 0..=s.len() {
            for anchored in [false, true] {
                let input = Input::new(s).range(start..).anchored(if anchored {
                    Anchored::Yes
                } else {
                    Anchored::No
                });
                // The match, and the VM's end: before a final newline the
                // synthetic group took.
                regex.search_captures(&input, &mut caps);
                let want = caps.get_match().map(|m| {
                    let end = lin
                        .facts
                        .synthetic
                        .and_then(|g| caps.get_group(g as usize))
                        .map_or(m.end(), |g| g.start);
                    (m.start(), m.end(), end)
                });
                // With restarts from the start, from two units on, or none, in
                // turn: going on from where the walk came back to a fresh start
                // state is the same search.
                let restart_from = [0, start + 2, usize::MAX][(start + usize::from(anchored)) % 3];
                let got = find_from(&d, s, start, anchored, restart_from).unwrap_or_else(|| {
                    panic!(
                        "{name}: no start on {:?} at {start}",
                        String::from_utf8_lossy(s)
                    )
                });
                assert_eq!(
                    got,
                    want,
                    "{name} on {:?} at {start} (anchored {anchored})",
                    String::from_utf8_lossy(s)
                );
                counts.2 += 1;
            }
        }
    }
}

#[test]
fn dense_answers_as_the_meta_engine() {
    let mut counts = (0, 0, 0);
    for &(p, o, s) in SHAPES {
        let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
        let before = counts.1;
        compare(
            &re,
            &[s.to_vec(), Vec::new(), b"\n".to_vec()],
            &String::from_utf8_lossy(p),
            &mut counts,
        );
        assert!(
            counts.1 > before,
            "{}: no dense DFA",
            String::from_utf8_lossy(p)
        );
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
                .filter(|s| s.len() <= 120)
                .collect();
            compare(
                &re,
                &subjects,
                &format!("testinput{file}:{}", block.line),
                &mut counts,
            );
        }
    }
    eprintln!("linear patterns, dense DFAs, searches: {counts:?}");
    assert!(counts.1 > 300 && counts.2 > 20_000, "compared: {counts:?}");
}

/// A pattern with no look before its start has one start entry in each
/// direction, so a search reads no start kind (#1256); a word boundary's
/// start kinds differ.
#[test]
fn one_start_entry_needs_no_start_kind() {
    let dense = |p: &[u8]| {
        let re = Regex::new_tiered_up(p, &CompileOptions::with_options(0)).unwrap();
        let lin = re.program().linear().unwrap();
        let built = lin.regex().unwrap();
        build(&built.hir, lin.facts.newline, lin.facts.synthetic).unwrap()
    };
    let d = dense(br"\s*[,;]\s*|\s+");
    assert!(d.fwd_one_start && d.rev_one_start);
    let d = dense(br"\bfoo\b");
    assert!(!d.fwd_one_start && !d.rev_one_start);
}

/// The newline conventions the lowering takes (CR, LF, NUL): the line
/// looks and the start kinds follow the pattern's newline, as the VM's
/// do. The oracle is the VM, not the meta engine: regex-automata's reverse
/// DFA takes a `\n` after the search for a line end whatever the line
/// terminator (`set_lookbehind_from_start`, `Start::LineLF`), so its
/// start for `x*cb$|cb` on `xxcb\n` under `PCRE2_NEWLINE_CR` is 0, where
/// the VM's (and libpcre2's) is 2.
#[test]
fn dense_follows_the_newline() {
    use crate::options::{CG_PCRE2_EXTRA_NO_LINEAR, MatchOptions, UNSET};
    use crate::regex::{MatchState, MatchStatus};
    let mut compared = (0, 0);
    // PCRE2_NEWLINE_CR, _LF and _NUL.
    for nl in [1, 2, 6] {
        for p in [
            &br"^a$"[..],
            br"a$",
            br"^\w+\b",
            br"(?:^|\n)x",
            br"\ba\B",
            br"x*cb$|cb",
            br"(?:\n|^)a\w*$",
        ] {
            let mut co = CompileOptions::with_options(MULTILINE);
            co.newline = nl;
            let Ok(re) = Regex::new_tiered_up(p, &co) else {
                continue;
            };
            co.extra_options = CG_PCRE2_EXTRA_NO_LINEAR;
            let vm = Regex::new_tiered_up(p, &co).unwrap();
            let Some(lin) = re.program().linear() else {
                continue;
            };
            let Some(built) = lin.regex() else { continue };
            let d = build(&built.hir, lin.facts.newline, lin.facts.synthetic).unwrap();
            compared.0 += 1;
            let subjects = [
                &b"a\na\ra\0a\r\n a"[..],
                b"\0a\n\rxa",
                b"x\r\nx\nx\0x\rx",
                b"xxcb\n",
                b"xxcb\r",
                b"xxcb\0",
                b"\na1\r",
            ];
            for s in subjects {
                for start in 0..=s.len() {
                    let mut st = MatchState::new();
                    let mut ov = vec![UNSET; 2 * (vm.capture_count() as usize + 1)];
                    let o = vm
                        .match_at(s, start, &MatchOptions::default(), &mut st, &mut ov)
                        .unwrap();
                    let want = (o.status == MatchStatus::Matched).then(|| (ov[0], ov[1]));
                    let got = match d.find(s, start, false, usize::MAX, &mut 0) {
                        Found::Match(b, e, tail) => Some((b, if tail { e - 1 } else { e })),
                        _ => None,
                    };
                    assert_eq!(
                        got,
                        want,
                        "{} newline {nl} on {:?} at {start}",
                        String::from_utf8_lossy(p),
                        String::from_utf8_lossy(s)
                    );
                    compared.1 += 1;
                }
            }
        }
    }
    assert!(compared.0 > 15, "compared: {compared:?}");
}

/// Wall time per match-only call, dense DFA against the meta engine, for
/// the consumer shapes, each call with a fresh match state as HAProxy's
/// and Varnish's are (`cargo test --release -- --ignored dense_speed
/// --nocapture`).
#[test]
#[ignore]
fn dense_speed() {
    use crate::options::{MatchOptions, UNSET};
    use crate::regex::MatchState;
    use std::time::Instant;
    let cases: &[(&[u8], u32, &[u8])] = &[
        (br"EXPORT_SYMBOL(_GPL)?\(\w+\)", 0, b"\tif (unlikely(!dev->power.runtime_status)) return -EINVAL;"),
        (br"EXPORT_SYMBOL(_GPL)?\(\w+\)", 0, b"EXPORT_SYMBOL_GPL(pm_runtime_force_suspend);"),
        (br"(bot|crawler|spider)", CASELESS, b"Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36"),
        (br"^/api/v1/orders/[0-9]+", 0, b"/static/css/site.css"),
        (br"^/api/v1/orders/[0-9]+", 0, b"/api/v1/orders/12345/items"),
        (br"\.(css|js|png|jpg|gif|ico)", 0, b"/api/v1/orders/12345/items?expand=true"),
        (br"^/api/v1/orders/[0-9]+$", 0, b"/api/v1/orders/12345"),
        (br"^/api/v1/orders/[0-9]+$", 0, b"/api/v1/users/12345"),
        (br"(?i)^/users/[a-z0-9-]+$", 0, b"/api/v1/orders/12345/items"),
        (br"^/admin/users(/[0-9]+)?$", 0, b"/admin/users/77"),
        (br"a\w*=\d+", 0, b"lorem ipsum dolor sit amet, lorem ipsum dolor sit amet, lorem ipsum dolor sit amet, ak=1"),
        (br"\w+=\d+", 0, b"GET /index.php?x HTTP/1.1 Host: example.org User-Agent: curl a=1"),
        (br"[{}()\[\];,=>.$-]", 0, b"function f    alpha beta gamma delta (x"),
    ];
    for &(p, o, s) in cases {
        let co = CompileOptions::with_options(o);
        let dense = Regex::new_tiered_up(p, &co).unwrap();
        let meta = Regex::new_tiered_up(p, &co).unwrap();
        let built = meta.program().linear().unwrap().regex().unwrap();
        assert!(built.dense.set(None).is_ok());
        let mut times = [0f64; 2];
        let n = 200_000;
        for _round in 0..3 {
            for (k, re) in [&dense, &meta].into_iter().enumerate() {
                let t = Instant::now();
                for _ in 0..n {
                    let mut st = MatchState::new();
                    let mut ov = [UNSET; 2];
                    let r = re
                        .match_at(s, 0, &MatchOptions::default(), &mut st, &mut ov)
                        .unwrap();
                    std::hint::black_box(r);
                }
                let ns = t.elapsed().as_nanos() as f64 / n as f64;
                if _round > 0 {
                    times[k] += ns / 2.0;
                }
            }
        }
        eprintln!(
            "{:>40} {:>4}B dense {:7.1} ns  meta {:7.1} ns  {:.2}x",
            String::from_utf8_lossy(p),
            s.len(),
            times[0],
            times[1],
            times[1] / times[0]
        );
    }
}

/// Maps nothing, so a made program is `None` on every architecture, and
/// counts the programs it was asked to map.
struct Refuse(std::sync::atomic::AtomicUsize);

impl crate::linear::native::Mapper for Refuse {
    fn map(&self, _: &crate::linear::native::Encoded) -> Option<crate::linear::native::NativeCode> {
        self.0.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        None
    }
    fn map_find(
        &self,
        _: &crate::linear::native::EncodedFind,
    ) -> Option<crate::linear::native::NativeFindCode> {
        None
    }
}

/// Group 0 of `re` on `s` from 0, with the match options `o`, and `pairs`
/// pairs in the vector.
fn search0(re: &Regex, s: &[u8], o: u32, pairs: usize) -> Vec<usize> {
    use crate::options::{MatchOptions, UNSET};
    use crate::regex::MatchState;
    let mut ov = vec![UNSET; 2 * pairs];
    re.match_at(
        s,
        0,
        &MatchOptions::with_options(o),
        &mut MatchState::new(),
        &mut ov,
    )
    .unwrap();
    ov[..2].to_vec()
}

/// `pcre2_jit_compile` builds neither the dense DFA nor its native code: a
/// pattern searched only for its groups (PHP's logparse row, whose DFA
/// build alone cost about 46M instructions at `jit_compile`) never builds
/// the DFA, and a group-0 search from 0 builds the DFA but no code.
#[test]
fn jit_compile_leaves_the_dense_dfa_to_its_first_search() {
    // What the linear engine builds on the first calls, before TIER's window.
    crate::linear::tier_off_for_tests();
    use crate::linear::native::CALL_UNITS;
    use crate::options::ANCHORED;
    use std::sync::atomic::Ordering::Relaxed;
    static REFUSE: Refuse = Refuse(std::sync::atomic::AtomicUsize::new(0));
    let re = Regex::new_tiered_up(
        br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
        &CompileOptions::with_options(MULTILINE),
    )
    .unwrap();
    re.jit_compile(&REFUSE);
    let built = re.program().linear().unwrap().regex().unwrap();
    let s = b"10.0.0.1 - - [27/Oct/2026:10:00:00 +0000] \"GET /a HTTP/1.1\" 200 13 \"-\"\n";
    assert_eq!(search0(&re, s, 0, 7), [0, 66]);
    assert!(
        built.dense.get().is_none(),
        "dense DFA: got = built, wanted = none"
    );

    let re = Regex::new_tiered_up(br"^/api/v1/users/[0-9]+$", &CompileOptions::default()).unwrap();
    re.jit_compile(&REFUSE);
    let built = re.program().linear().unwrap().regex().unwrap();
    let made = || {
        built
            .code
            .dense_native
            .each_ref()
            .map(|c| c.get().is_some())
    };
    assert!(
        built.dense.get().is_none(),
        "dense DFA after jit_compile: got = built, wanted = none"
    );
    assert_eq!(search0(&re, b"/api/v1/users/42", 0, 1), [0, 16]);
    assert_eq!(search0(&re, b"/api/v1/users/42", ANCHORED, 1), [0, 16]);
    assert!(
        built.dense.get().is_some(),
        "dense DFA after a search: got = none, wanted = built"
    );
    assert_eq!(made(), [false, false]);

    // A DFA built before `jit_compile` takes the mapper from it
    // (`Linear::jit`): its walks count from then on, not before, and its
    // code is made as a DFA's built after.
    let re = Regex::new_tiered_up(br"^/api/v1/users/[0-9]+$", &CompileOptions::default()).unwrap();
    assert_eq!(search0(&re, b"/api/v1/users/42", 0, 1), [0, 16]);
    let built = re.program().linear().unwrap().regex().unwrap();
    let made = || {
        built
            .code
            .dense_native
            .each_ref()
            .map(|c| c.get().is_some())
    };
    let units = || built.code.dense_units.each_ref().map(|u| u.load(Relaxed));
    assert!(
        built.dense.get().is_some(),
        "dense DFA after a search: got = none, wanted = built"
    );
    assert_eq!(units(), [0, 0]);
    re.jit_compile(&REFUSE);
    assert_eq!(made(), [false, false]);
    assert_eq!(search0(&re, b"/api/v1/users/42", 0, 1), [0, 16]);
    assert_eq!(units(), [(16 - CALL_UNITS) as u64, 0]);
    crate::linear::native::make_dense_next(&re);
    assert_eq!(search0(&re, b"/api/v1/users/42", 0, 1), [0, 16]);
    assert_eq!(made(), [true, false]);
}

/// A dense program's code is made by the search whose walk brings the
/// units read (past each search's first `CALL_UNITS`) to what building it
/// costs over what it saves a unit (`build_units`): few units keep the
/// walk and make nothing, not even the estimate before `FIRST_LOOK`; the
/// search that reaches the need makes it, and one unit short does not;
/// later searches are not counted. Each program, unanchored and anchored,
/// counts on its own.
#[cfg(target_arch = "aarch64")]
#[test]
fn dense_code_is_made_once_its_walks_pay_for_it() {
    use crate::linear::native::{CALL_UNITS, FIRST_LOOK};
    use crate::options::{ANCHORED, UNSET};
    use std::sync::atomic::Ordering::Relaxed;
    static REFUSE: Refuse = Refuse(std::sync::atomic::AtomicUsize::new(0));
    let re = Regex::new_tiered_up(br"^/api/v1/users/[0-9]+$", &CompileOptions::default()).unwrap();
    re.jit_compile(&REFUSE);
    // What `jit_compile` mapped (the one-pass table's code).
    let maps = REFUSE.0.load(Relaxed);
    let built = re.program().linear().unwrap().regex().unwrap();
    let made = || {
        built
            .code
            .dense_native
            .each_ref()
            .map(|c| c.get().is_some())
    };
    let units = || built.code.dense_units.each_ref().map(|u| u.load(Relaxed));
    let mut long = b"/api/v1/users/".to_vec();
    long.resize(1000, b'7');
    let per = (long.len() - CALL_UNITS) as u64;
    // A walk of at most `CALL_UNITS` units counts nothing (this one dies
    // on the `x`, its fourth).
    assert_eq!(search0(&re, b"/apx/v1/users/42", 0, 1), [UNSET, UNSET]);
    assert_eq!(units(), [0, 0]);
    let mut searches = 0;
    while units()[0] < FIRST_LOOK {
        assert_eq!(search0(&re, &long, 0, 1), [0, 1000]);
        searches += 1;
        assert_eq!(units(), [searches * per, 0]);
        assert_eq!(made(), [false, false]);
    }
    let need = *built.code.dense_need[0]
        .get()
        .expect("need after FIRST_LOOK: got = none, wanted = some");
    assert!(
        need > units()[0] && need < u64::MAX,
        "need: got = {need}, wanted = past {} and finite",
        units()[0]
    );
    assert_eq!(made(), [false, false]);
    assert!(built.code.dense_need[1].get().is_none());
    // Short of the need, then the need: a walk that dies on the `x`, its
    // 15th unit, counts 15 less `CALL_UNITS`.
    let short: &[u8] = b"/api/v1/users/x0000";
    let seven = (15 - CALL_UNITS) as u64;
    built.code.dense_units[0].store(need - 2 * seven, Relaxed);
    assert_eq!(search0(&re, short, 0, 1), [UNSET, UNSET]);
    assert_eq!(units()[0], need - seven);
    assert_eq!(made(), [false, false]);
    assert_eq!(REFUSE.0.load(Relaxed), maps);
    assert_eq!(search0(&re, short, 0, 1), [UNSET, UNSET]);
    assert_eq!(made(), [true, false]);
    assert_eq!(REFUSE.0.load(Relaxed), maps + 1);
    // Made (here refused): no more counting.
    for _ in 0..3 {
        assert_eq!(search0(&re, &long, 0, 1), [0, 1000]);
    }
    assert_eq!(units(), [need, 0]);
    // The anchored program waits for its own units.
    assert_eq!(search0(&re, &long, ANCHORED, 1), [0, 1000]);
    assert_eq!(units(), [need, per]);
    assert_eq!(made(), [true, false]);
}

/// Code that saves nothing against the walk is never made: the e-mail
/// check's (its dispatch over 24 classes costs about 15 instructions a
/// unit, the walk 12.1) is weighed once its walks pass `FIRST_LOOK`, set to
/// `None` with nothing mapped, and its searches stop counting; so is one
/// the walk crosses with `memchr`.
#[test]
fn dense_code_that_saves_nothing_is_never_made() {
    // What the linear engine builds on the first calls, before TIER's window.
    crate::linear::tier_off_for_tests();
    use crate::linear::native::{FIRST_LOOK, unit_saving};
    use std::sync::atomic::Ordering::Relaxed;
    static REFUSE: Refuse = Refuse(std::sync::atomic::AtomicUsize::new(0));
    let email: &[u8] = br"^[a-zA-Z0-9.!#$%&'*+\/=?^_`{|}~-]+@[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?(?:\.[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?)*$";
    let re = Regex::new_tiered_up(email, &CompileOptions::default()).unwrap();
    re.jit_compile(&REFUSE);
    let maps = REFUSE.0.load(Relaxed);
    let built = re.program().linear().unwrap().regex().unwrap();
    let mut s = vec![b'u'; 1000];
    s.extend_from_slice(b"@example.com");
    let per = (s.len() - crate::linear::native::CALL_UNITS) as u64;
    for _ in 0..FIRST_LOOK.div_ceil(per) {
        assert_eq!(search0(&re, &s, 0, 1), [0, s.len()]);
    }
    assert!(built.code.dense_units[0].load(Relaxed) >= FIRST_LOOK);
    let units = built.code.dense_units[0].load(Relaxed);
    assert_eq!(built.code.dense_need[0].get(), Some(&u64::MAX));
    assert!(
        matches!(built.code.dense_native[0].get(), Some(None)),
        "e-mail code: got = made or unset, wanted = never"
    );
    assert_eq!(REFUSE.0.load(Relaxed), maps);
    assert_eq!(search0(&re, &s, 0, 1), [0, s.len()]);
    assert_eq!(built.code.dense_units[0].load(Relaxed), units);
    // The estimate itself, on every architecture: the e-mail program saves
    // nothing, a URL route's does.
    let d = built.dense.get().unwrap().as_ref().unwrap();
    let p = d.lowered(false).unwrap();
    assert_eq!(unit_saving(&p, &vec![true; p.blocks.len()]), 0);
    let re = Regex::new_tiered_up(br"^/api/v1/users/[0-9]+$", &CompileOptions::default()).unwrap();
    assert_eq!(search0(&re, b"/api/v1/users/42", 0, 1), [0, 16]);
    let built = re.program().linear().unwrap().regex().unwrap();
    let d = built.dense.get().unwrap().as_ref().unwrap();
    let p = d.lowered(false).unwrap();
    let saving = unit_saving(&p, &vec![true; p.blocks.len()]);
    assert!(saving > 0, "URL route saving: got = 0, wanted = above 0");
    // A program the walk crosses with `memchr` (here `.*` until a `.`)
    // saves nothing, whatever its other blocks would.
    let re = Regex::new_tiered_up(br"^.*\.(?:jpg|png|gif)$", &CompileOptions::default()).unwrap();
    assert_eq!(search0(&re, b"/img/logo.png", 0, 1), [0, 13]);
    let built = re.program().linear().unwrap().regex().unwrap();
    let d = built.dense.get().unwrap().as_ref().unwrap();
    let p = d.lowered(false).unwrap();
    assert_eq!(unit_saving(&p, &vec![true; p.blocks.len()]), 0);
}

/// A search that needs only group 0 runs the dense DFA, with no search
/// state (it takes none), when it is anchored or its start is a run;
/// one that needs a group, an unanchored one whose start the DFA would
/// walk a unit at a time (where the meta engine's prefilter skips), or a
/// pattern with a UCP `\b` read as ASCII's keeps the meta engine.
#[test]
fn group_zero_searches_take_the_dense_dfa() {
    // What the linear engine builds on the first calls, before TIER's window.
    crate::linear::tier_off_for_tests();
    use crate::options::{MatchOptions, UCP, UNSET};
    use crate::regex::{MatchState, MatchStatus};
    // Whether the search ran on the dense DFA (it took no search state:
    // `Linear::first` stays clear), and the match.
    let run = |p: &[u8], o: u32, s: &[u8], pairs: usize| {
        let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2 * pairs];
        let m = re
            .match_at(s, 0, &MatchOptions::default(), &mut st, &mut ov)
            .unwrap();
        assert_eq!(
            m.status,
            MatchStatus::Matched,
            "{}",
            String::from_utf8_lossy(p)
        );
        let lin = re.program().linear().unwrap();
        // A search that takes a state, the pattern's first on a match data
        // made for the call, takes the pool's (`take_slot`): one at most.
        let built = lin.regex().unwrap();
        assert_eq!(
            built
                .meta
                .creates
                .load(std::sync::atomic::Ordering::Relaxed),
            usize::from(lin.first.load() != 0)
        );
        (lin.first.load() == 0, ov[0], ov[1])
    };
    // Varnish's and HAProxy's shapes, a tail `$` included: its match ends
    // before the final newline.
    assert_eq!(
        run(br"^/api/v1/users/[0-9]+$", 0, b"/api/v1/users/42\n", 1),
        (true, 0, 16)
    );
    assert_eq!(
        run(br"(?i)^/users/[a-z0-9-]+$", 0, b"/Users/ab-1", 1),
        (true, 0, 11)
    );
    // Unanchored, with a start that is a run.
    assert_eq!(
        run(
            br"EXPORT_SYMBOL(?:_GPL)?\(\w+\)",
            0,
            b"EXPORT_SYMBOL_GPL(x);",
            1
        ),
        (true, 0, 20)
    );
    assert_eq!(run(br"\.(?:css|js|png)", 0, b"/a/b.css", 1), (true, 4, 8));
    // Unanchored, with a start that is not a run (six units leave it) but a
    // prefilter, which the walk restarts at.
    assert_eq!(
        run(br"(?i)(?:bot|crawler|spider)", 0, b"a Googlebot", 1),
        (true, 8, 11)
    );
    // A start with four exits and a leading loop, the loop's units before
    // the match: with Union states kept (`keep`), the state after `a` is
    // not the start state, so the walk does not restart at 2 or 3 and the
    // match starts at the prefilter's candidate, as the VM's does.
    assert_eq!(run(br"a*b|cd|ef|gh", 0, b"xaab", 1), (true, 1, 4));
    // Unanchored, with neither: a walk a unit at a time, slower than the meta
    // engine's search, so the meta engine.
    assert_eq!(run(br"\w+=\d+", 0, b"x=1", 1), (false, 0, 3));
    // A group that may be unset in an unanchored one-pass pattern (GNU
    // grep's): the match's capture count needs it even when only group 0
    // is asked for, so the meta engine and the one-pass table; a capture
    // search takes the table route, the table tried at each start of the
    // short rest, and no search state.
    let grep = br"EXPORT_SYMBOL(_GPL)?\(\w+\)";
    assert_eq!(run(grep, 0, b"EXPORT_SYMBOL_GPL(x);", 1), (false, 0, 20));
    assert_eq!(run(grep, 0, b"EXPORT_SYMBOL_GPL(x);", 2), (true, 0, 20));
    // An anchored capture search runs the one-pass table alone, with no
    // search state (the table route).
    assert!(run(br"^/admin/users(/[0-9]+)?$", 0, b"/admin/users/1", 2).0);
    // A UCP `\b` decided as ASCII's (`Facts::ascii_only`).
    assert!(!run(br"\bab", UCP, b"x ab", 1).0);
}

/// Random small patterns over a few atoms (classes, dots, the looks the
/// DFA knows, alternations, repeats, a tail `$` or `\Z`), options and
/// newlines, against random subjects over the units those atoms tell
/// apart: a search for group 0 (the dense DFA's, when the pattern has
/// one) gives the VM's answer at every start.
/// Four of `native::lower_dense`'s refusals, which never hold of a table
/// `build` made: a dead entry is row 0's and no match, no unit column's entry
/// takes a tail `$`'s newline, row 0 is all dead with no match at the
/// end, and a dead start is row 0's. `None`, or the first that does. The
/// fifth, a state that matches on some classes and not others, `build`
/// makes (a match that waits on a look the next unit decides), and such a
/// table keeps the walk.
fn lowering_refusal(t: &Table) -> Option<String> {
    let ncl = t.stride - 2;
    for (i, &n) in t.trans.iter().enumerate() {
        let c = i % t.stride;
        if c < ncl && n & F_DEAD != 0 && (n & F_MATCH != 0 || n & ROW_MASK != 0) {
            return Some(format!("entry {i}: dead {n:#x}"));
        }
        if c < ncl && n & F_TAIL != 0 {
            return Some(format!("entry {i}: tail off the end column {n:#x}"));
        }
    }
    if t.trans[..ncl].iter().any(|&n| n & F_DEAD == 0) || t.trans[ncl] & F_MATCH != 0 {
        return Some("row 0 is not all dead".into());
    }
    t.starts
        .iter()
        .find(|&&e| e & F_DEAD != 0 && e & ROW_MASK != 0)
        .map(|e| format!("dead start {e:#x}"))
}

#[test]
fn random_patterns_answer_as_the_vm() {
    use crate::options::{CG_PCRE2_EXTRA_NO_LINEAR, MatchOptions, UNSET};
    use crate::regex::MatchState;
    let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
    let mut next = |n: u64| {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) % n
    };
    const ATOMS: &[&str] = &[
        "a",
        "b",
        "ab",
        "\\n",
        ".",
        "[ab]",
        "[^a]",
        "\\w",
        "\\W",
        "\\b",
        "\\B",
        "^",
        "$",
        "\\s",
        "_",
        "(a)",
        "(?:x|(b))",
    ];
    let mut compared = (0usize, 0usize, 0usize);
    for _ in 0..20_000 {
        let mut p = String::new();
        let items = 1 + next(5);
        for _ in 0..items {
            let atom = ATOMS[next(ATOMS.len() as u64) as usize];
            let piece = match next(8) {
                0 => format!("(?:{atom}|{})", ATOMS[next(ATOMS.len() as u64) as usize]),
                1 => format!("{atom}*"),
                2 => format!("(?:{atom})+"),
                3 => format!("(?:{atom})??"),
                4 => format!("(?:{atom}){{1,3}}"),
                _ => atom.to_string(),
            };
            p.push_str(&piece);
        }
        match next(4) {
            0 => p.push('$'),
            1 => p.push_str("\\Z"),
            _ => {}
        }
        let options = [0, MULTILINE, CASELESS, DOTALL][next(4) as usize];
        let mut co = CompileOptions::with_options(options);
        co.newline = [2, 1, 6, 2][next(4) as usize];
        let Ok(re) = Regex::new_tiered_up(p.as_bytes(), &co) else {
            continue;
        };
        if re.program().linear().is_none() {
            continue;
        }
        co.extra_options = CG_PCRE2_EXTRA_NO_LINEAR;
        let vm = Regex::new_tiered_up(p.as_bytes(), &co).unwrap();
        compared.0 += 1;
        for _ in 0..4 {
            let len = next(9) as usize;
            let s: Vec<u8> = (0..len).map(|_| b"ab\n\r\0 _A"[next(8) as usize]).collect();
            for (start, pairs) in (0..=s.len()).flat_map(|k| [(k, 1), (k, 3)]) {
                let mut ov = [UNSET; 6];
                let ov = &mut ov[..2 * pairs];
                let got = re.match_at(
                    &s,
                    start,
                    &MatchOptions::default(),
                    &mut MatchState::new(),
                    ov,
                );
                let mut vm_ov = [UNSET; 6];
                let vm_ov = &mut vm_ov[..2 * pairs];
                let want = vm.match_at(
                    &s,
                    start,
                    &MatchOptions::default(),
                    &mut MatchState::new(),
                    vm_ov,
                );
                let (got, want) = (
                    got.map(|o| (o.status, o.startchar, o.captures)),
                    want.map(|o| (o.status, o.startchar, o.captures)),
                );
                assert_eq!(
                    (got, ov),
                    (want, vm_ov),
                    "{p:?} options {options:#x} newline {} on {:?} at {start} with {pairs} pairs",
                    co.newline,
                    String::from_utf8_lossy(&s)
                );
                compared.1 += 1;
            }
        }
        let built = re.program().linear().unwrap().regex();
        if let Some(Some(d)) = built.and_then(|b| b.dense.get()) {
            compared.2 += 1;
            if let Some(why) = lowering_refusal(&d.fwd) {
                panic!("{p:?} options {options:#x}: the lowering refuses its table: {why}");
            }
        }
    }
    eprintln!("patterns, searches, dense DFAs: {compared:?}");
    assert!(
        compared.0 > 5000 && compared.2 > 2000,
        "compared: {compared:?}"
    );
}

/// Wall time per capture search (every group's pair), dense DFA and the
/// one-pass table against the meta engine with its start-position tries,
/// for GNU grep's and PHP's unanchored one-pass shapes, each search from
/// every match's end to the subject's end as `preg_match_all` does
/// (`cargo test --release -- --ignored dense_capture_speed --nocapture`).
#[test]
#[ignore]
fn dense_capture_speed() {
    use crate::options::{MatchOptions, UNSET};
    use crate::regex::{MatchState, MatchStatus};
    use std::time::Instant;
    let php_src = "function f($a, $b) {\n  $a = $b->c[1] + 2;\n  return [$a, $b];\n}\n".repeat(8);
    let tpl =
        "<p>Hello {{ user|upper }}, you have {{ count }} new {{ item|plural }} in {{box}}.</p>\n"
            .repeat(6);
    let md = "see [a link](http://x/y) and [b](c d) then text [e]f more words here ".repeat(6);
    let cases: Vec<(&[u8], Vec<u8>)> = vec![
        (
            br"EXPORT_SYMBOL(_GPL)?\(\w+\)",
            b"EXPORT_SYMBOL_GPL(pm_runtime_force_suspend);".to_vec(),
        ),
        (
            br"EXPORT_SYMBOL(_GPL)?\(\w+\)",
            b"\tif (unlikely(!dev->power.runtime_status)) return -EINVAL;".to_vec(),
        ),
        (br"(\s+|[{}()\[\];,=>.$-])", php_src.into_bytes()),
        (br"\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}", tpl.into_bytes()),
        (br"\[([^\]]+)\]\(([^)]+)\)", md.into_bytes()),
        (br"a(\d)x", format!("a2x{}", "a1 ".repeat(40)).into_bytes()),
        (
            br"(\w+)=(\d+)",
            "x=1; yy=22; zzz=333; ".repeat(10).into_bytes(),
        ),
        (
            br"(\w+)=(\d+)",
            format!("{}k=1", "lorem ipsum dolor sit amet, ".repeat(140)).into_bytes(),
        ),
        (
            br"(a\w*)=(\d+)",
            format!("{}ak=1", "lorem ipsum dolor sit amet, ".repeat(140)).into_bytes(),
        ),
        (
            br"(m\w*) (x)",
            "lorem ipsum dolor sit amet, ".repeat(140).into_bytes(),
        ),
        (
            br"(\s+|[{}()\[\];,=>.$-])",
            "abcdefghijklmnopqrstuvwxyz0123456789"
                .repeat(100)
                .into_bytes(),
        ),
        (
            br"id=(\d+)&name=(\w+)",
            "GET /index.php?id=12&name=bob HTTP/1.1 GET /a?id=1&name=x "
                .repeat(4)
                .into_bytes(),
        ),
    ];
    for (p, s) in &cases {
        let co = CompileOptions::default();
        let dense = Regex::new_tiered_up(p, &co).unwrap();
        let meta = Regex::new_tiered_up(p, &co).unwrap();
        assert!(
            meta.program()
                .linear()
                .unwrap()
                .regex()
                .unwrap()
                .dense
                .set(None)
                .is_ok()
        );
        let pairs = dense.capture_count() as usize + 1;
        let mut times = [0f64; 2];
        let mut matches = [0usize; 2];
        let n = 2_000;
        for round in 0..3 {
            for (k, re) in [&dense, &meta].into_iter().enumerate() {
                let t = Instant::now();
                for _ in 0..n {
                    let mut at = 0;
                    let mut st = MatchState::new();
                    let mut ov = vec![UNSET; 2 * pairs];
                    let mut found = 0;
                    while at <= s.len() {
                        let r = re
                            .match_at(s, at, &MatchOptions::default(), &mut st, &mut ov)
                            .unwrap();
                        if r.status != MatchStatus::Matched {
                            break;
                        }
                        found += 1;
                        at = if ov[1] > ov[0] { ov[1] } else { ov[1] + 1 };
                    }
                    matches[k] = found;
                }
                if round > 0 {
                    times[k] += t.elapsed().as_nanos() as f64 / n as f64 / 2.0;
                }
            }
        }
        assert_eq!(matches[0], matches[1]);
        let built = dense.program().linear().unwrap().regex().unwrap();
        let on_dense = built
            .meta
            .creates
            .load(std::sync::atomic::Ordering::Relaxed)
            == 0;
        eprintln!(
            "{:>36} {:>5}B {:>3} matches dense {:9.0} ns  meta {:9.0} ns  {:.2}x{}",
            String::from_utf8_lossy(p),
            s.len(),
            matches[0],
            times[0],
            times[1],
            times[1] / times[0],
            if on_dense { "" } else { " (not routed)" }
        );
    }
}

/// [`Dense::find`] from `start`, going on from each restart (each at
/// `restart_from` or later): the match's start, end and VM end, `Some(None)`
/// for none, or `None` for `Unknown`.
fn find_from(
    d: &Dense,
    s: &[u8],
    start: usize,
    anchored: bool,
    restart_from: usize,
) -> Option<Option<(usize, usize, usize)>> {
    let mut from = start;
    loop {
        match d.find(s, from, anchored, restart_from, &mut 0) {
            Found::Match(b, e, tail) => return Some(Some((b, e, if tail { e - 1 } else { e }))),
            Found::NoMatch => return Some(None),
            Found::Unknown => return None,
            Found::Restart(p) => {
                assert!(
                    p > from && p <= s.len() && p >= restart_from,
                    "restart {p} from {from} (restart_from {restart_from})"
                );
                from = p;
            }
        }
    }
}

/// Each linear pattern of the consumer shapes and of upstream's testinput
/// 1, 2, 4 and 5 (with the options modelled), with its subjects.
fn corpus(mut each: impl FnMut(&Regex, &[Vec<u8>], &str)) {
    for &(p, o, s) in SHAPES {
        let re = Regex::new_tiered_up(p, &CompileOptions::with_options(o)).unwrap();
        each(
            &re,
            &[s.to_vec(), Vec::new(), b"\n".to_vec()],
            &String::from_utf8_lossy(p),
        );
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
                .filter(|s| s.len() <= 120)
                .collect();
            each(&re, &subjects, &format!("testinput{file}:{}", block.line));
        }
    }
}

/// A dense DFA's forward table lowered to the JIT's program
/// (`native::lower_dense`) for each start entry (kind, anchored or not)
/// answers as the table's walk at every start of that kind of every
/// subject: the end, and whether the match took
/// the final newline (the program's slot 0).
#[test]
fn lowered_tables_answer_as_their_walks() {
    use super::super::native::{SLOTS, interpret, lower_dense};
    use crate::options::UNSET;
    let mut counts = (0usize, 0usize, 0usize);
    corpus(|re, subjects, name| {
        let Some(lin) = re.program().linear() else {
            return;
        };
        let Some(built) = lin.regex() else { return };
        check_built_tables(
            &built.hir,
            lin.facts.newline,
            lin.facts.synthetic,
            true,
            false,
            name,
        );
        let Some(d) = build(&built.hir, lin.facts.newline, lin.facts.synthetic) else {
            return;
        };
        counts.0 += 1;
        for k in 0..12 {
            let anchored = k >= KINDS;
            let Some(p) = lower_dense(&d.fwd, k, d.newline) else {
                continue;
            };
            counts.1 += 1;
            for s in subjects {
                for at in 0..=s.len() {
                    // The program is for the starts of kind `k`.
                    let kind = if at == 0 {
                        K_TEXT
                    } else {
                        kind_of(s[at - 1], d.newline)
                    };
                    if kind != k % KINDS {
                        continue;
                    }
                    let want = match d.fwd.search_fwd(
                        s,
                        at,
                        d.fwd.starts[k],
                        usize::MAX,
                        d.newline,
                        &mut 0,
                    ) {
                        Walk::End(m) => m,
                        Walk::Restart(_) => unreachable!("no restart asked"),
                    };
                    let mut out = [UNSET; SLOTS];
                    let got = interpret(&p, s, at, &mut out).map(|e| (e, out[0] != UNSET));
                    assert_eq!(
                        got,
                        want,
                        "{name} on {:?} at {at} (anchored {anchored})",
                        String::from_utf8_lossy(s)
                    );
                    counts.2 += 1;
                }
            }
        }
    });
    eprintln!("dense DFAs, programs, searches: {counts:?}");
    assert!(counts.1 > 500 && counts.2 > 20_000, "compared: {counts:?}");
}

/// Two tables entry for entry: the classes, the rows, the runs and the starts.
fn same_table(a: &Table, b: &Table) -> bool {
    a.classes == b.classes
        && a.stride == b.stride
        && a.trans == b.trans
        && a.starts == b.starts
        && format!("{:?}", a.runs) == format!("{:?}", b.runs)
}

/// Patterns whose states have many classes each, so the successor memo
/// reuses the most: Unicode-property classes (the PHP `uc` rows), with
/// word and line looks around them, and bench.php's `validate` patterns.
const MEMO_PATTERNS: &[(&str, u32)] = &[
    (r"\p{Lu}+x", 0),
    (r"\p{M}+x", 0),
    (r"\p{Mn}+x", 0),
    (r"\p{Lo}+x", 0),
    (r"\p{L}+", 0),
    (r"\P{L}+x", 0),
    (r"\p{Greek}+\p{Nd}*$", 0),
    (r"[^\p{L}]+", 0),
    (r"\w+\b", 0),
    (r"\b\p{Lu}\w*\b", 0),
    (r"^\p{Lu}+$", MULTILINE),
    // A unit whose class steps to the same threads as another's but
    // differs in the word test or is the newline: the memo must tell them
    // apart.
    (r".\b\p{L}", 0),
    (r"[\s\S]\B\w", 0),
    (r".^\p{Lu}", MULTILINE | DOTALL),
    (r"(?i)straße\s+\d+", 0),
    (
        r"^[a-zA-Z0-9.!#$%&'*+/=?^_`{|}~-]+@[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?(?:\.[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?)*$",
        0,
    ),
    (r"^https?://[^\s/$.?#].[^\s]*$", CASELESS),
    (
        r"^[0-9a-f]{8}-[0-9a-f]{4}-[1-5][0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$",
        CASELESS,
    ),
];

/// The option sets [`MEMO_PATTERNS`] are compiled under: bytes (where
/// the pattern is ASCII), UTF, and UTF with Unicode properties for `\w`,
/// `\d`, `\s` and `\b`.
const MEMO_OPTIONS: &[u32] = &[0, UTF, UTF | UCP];

/// Subjects in the shape of keep-uc.php's lines and validate's inputs.
fn memo_subjects() -> Vec<Vec<u8>> {
    let pieces = [
        "e\u{301}",
        "a\u{308}\u{323}",
        "\u{393}\u{394}\u{39b}",
        "\u{410}\u{411}\u{416}",
        "\u{4e2d}\u{6587}\u{5b57}",
        "\u{3042}\u{3044}",
        "word",
        "x",
        "na\u{303}x",
        "\u{c9}COLE",
        "\u{5d0}\u{5d1}x",
        "\u{93a}\u{93c}x",
        "\u{1e9e}X",
        "plain text",
        " ",
        "\n",
        "\u{3a3}\u{3c3}12",
        "STRASSE 7",
        "stra\u{df}e 12",
    ];
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = |m: usize| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x % m as u64) as usize
    };
    let mut subjects: Vec<Vec<u8>> = (0..24)
        .map(|_| {
            let mut line = String::new();
            for _ in 0..1 + next(8) {
                line.push_str(pieces[next(pieces.len())]);
            }
            line.into_bytes()
        })
        .collect();
    for s in [
        "user.12@example.com",
        "a@b",
        "not-an-email-4",
        "first.last+tag@sub-domain.example.co",
        "https://example.com/path/8?q=8",
        "HTTP://x.y",
        "ftp://nope",
        "0000000c-000c-400c-a00c-00000000000c",
        "0000000C-000C-400C-A00C-00000000000C",
        "0000000c-000c-600c-a00c-00000000000c",
        "",
        "\n",
    ] {
        subjects.push(s.as_bytes().to_vec());
    }
    subjects
}

/// The dense DFAs of `p` under `options`, with the successor memo and
/// without it, when the pattern is linear.
fn both_builds(p: &str, options: u32) -> Option<(Option<Dense>, Option<Dense>, Regex)> {
    let re = Regex::new_tiered_up(p.as_bytes(), &CompileOptions::with_options(options)).ok()?;
    let lin = re.program().linear()?;
    let built = lin.regex()?;
    let (f, nl, syn) = (&built.hir, lin.facts.newline, lin.facts.synthetic);
    let with = build_with(f, nl, syn, true, false, TEST_FUEL);
    let without = build_with(f, nl, syn, false, false, TEST_FUEL);
    Some((with, without, re))
}

/// The successor memo changes no table: the build with it and the build
/// without it give the same forward and reverse tables, entry for entry,
/// for every linear pattern of the corpus and for [`MEMO_PATTERNS`].
#[test]
fn the_successor_memo_changes_no_table() {
    let check = |with: &Option<Dense>, without: &Option<Dense>, name: &str| -> usize {
        match (with, without) {
            (Some(a), Some(b)) => {
                assert!(same_table(&a.fwd, &b.fwd), "{name}: forward table");
                assert!(same_table(&a.rev, &b.rev), "{name}: reverse table");
                assert_eq!(
                    a.always_anchored, b.always_anchored,
                    "{name}: always_anchored"
                );
                1
            }
            // The memo spends less of the build's fuel, so it may finish a
            // table the unmemoized build gave up on; never the reverse.
            (Some(_), None) => 0,
            (None, Some(_)) => panic!("{name}: the memo lost a table"),
            (None, None) => 0,
        }
    };
    let mut tables = 0;
    corpus(|re, _, name| {
        let Some(lin) = re.program().linear() else {
            return;
        };
        let Some(built) = lin.regex() else { return };
        let (f, nl, syn) = (&built.hir, lin.facts.newline, lin.facts.synthetic);
        tables += check(
            &build_with(f, nl, syn, true, false, TEST_FUEL),
            &build_with(f, nl, syn, false, false, TEST_FUEL),
            name,
        );
    });
    for &(p, o) in MEMO_PATTERNS {
        for &options in MEMO_OPTIONS {
            if let Some((with, without, _)) = both_builds(p, o | options) {
                tables += check(&with, &without, p);
            }
        }
    }
    assert!(tables > 50, "tables compared: got = {tables}, wanted > 50");
}

/// [`check_built_tables`] for the builds `compare` does not make: without
/// the successor memo, and with the slow-start give-up, for every linear
/// pattern of the corpus and for [`MEMO_PATTERNS`].
#[test]
fn every_built_table_passes_the_check() {
    let mut tables = 0;
    let mut check_all = |hir: &Hir, newline: u8, synthetic: Option<u32>, name: &str| {
        for (memo, slow) in [(false, false), (true, true), (false, true)] {
            tables += check_built_tables(hir, newline, synthetic, memo, slow, name);
        }
    };
    corpus(|re, _, name| {
        let Some(lin) = re.program().linear() else {
            return;
        };
        let Some(built) = lin.regex() else { return };
        check_all(&built.hir, lin.facts.newline, lin.facts.synthetic, name);
    });
    for &(p, o) in MEMO_PATTERNS {
        for &options in MEMO_OPTIONS {
            let Ok(re) =
                Regex::new_tiered_up(p.as_bytes(), &CompileOptions::with_options(o | options))
            else {
                continue;
            };
            let Some(lin) = re.program().linear() else {
                continue;
            };
            let Some(built) = lin.regex() else { continue };
            check_all(&built.hir, lin.facts.newline, lin.facts.synthetic, p);
        }
    }
    eprintln!("tables checked: {tables}");
    assert!(tables > 200, "tables checked: got = {tables}, wanted > 200");
}

/// The successor memo changes no answer. The dense DFAs built with it and
/// without it find the same match (whether one matched, and the match's
/// start and end: the ovector's pair) at every start of every subject,
/// anchored and not, for [`MEMO_PATTERNS`] under each of
/// [`MEMO_OPTIONS`]; and the pattern's group-0 search, which takes the
/// memo's tables, answers as the VM does (the outcome, the start and the
/// ovector).
#[test]
fn the_successor_memo_answers_alike() {
    use crate::options::{ANCHORED, CG_PCRE2_EXTRA_NO_LINEAR, MatchOptions, UNSET};
    use crate::regex::MatchState;
    let subjects = memo_subjects();
    let (mut tables, mut searches) = (0, 0);
    for &(p, o) in MEMO_PATTERNS {
        for &options in MEMO_OPTIONS {
            let Some((with, without, re)) = both_builds(p, o | options) else {
                continue;
            };
            let name = format!("{p} (options {:#x})", o | options);
            let (Some(a), Some(b)) = (&with, &without) else {
                assert!(
                    with.is_some() || without.is_none(),
                    "{name}: the memo lost a table"
                );
                continue;
            };
            tables += 1;
            let mut co = CompileOptions::with_options(o | options);
            co.extra_options = CG_PCRE2_EXTRA_NO_LINEAR;
            let vm = Regex::new_tiered_up(p.as_bytes(), &co).unwrap();
            for s in &subjects {
                for start in 0..=s.len() {
                    if options & UTF != 0
                        && !std::str::from_utf8(s).is_ok_and(|t| t.is_char_boundary(start))
                    {
                        continue;
                    }
                    for anchored in [false, true] {
                        let restart_from =
                            [0, start + 2, usize::MAX][(start + usize::from(anchored)) % 3];
                        let got = find_from(a, s, start, anchored, restart_from);
                        let want = find_from(b, s, start, anchored, restart_from);
                        assert_eq!(
                            got,
                            want,
                            "{name} on {:?} at {start} (anchored {anchored})",
                            String::from_utf8_lossy(s)
                        );
                        let mo = MatchOptions::with_options(if anchored { ANCHORED } else { 0 });
                        let (mut ov, mut vm_ov) = ([UNSET; 2], [UNSET; 2]);
                        let got = re.match_at(s, start, &mo, &mut MatchState::new(), &mut ov);
                        let want = vm.match_at(s, start, &mo, &mut MatchState::new(), &mut vm_ov);
                        assert_eq!(
                            (got.map(|o| (o.status, o.startchar)), ov),
                            (want.map(|o| (o.status, o.startchar)), vm_ov),
                            "{name} on {:?} at {start} (anchored {anchored}): the VM",
                            String::from_utf8_lossy(s)
                        );
                        searches += 1;
                    }
                }
            }
        }
    }
    eprintln!("tables, searches: {tables}, {searches}");
    assert!(
        tables >= 30 && searches > 20_000,
        "compared: got = {tables} tables and {searches} searches, wanted >= 30 and > 20000"
    );
}

/// [`next_key`]'s targets of the threads `ids` on the unit `b`: the oracle
/// for [`class_seeds`] (the spec is `targets`).
fn seeds_of(nodes: &[Node], ids: &[u32], b: u8, all: bool) -> Vec<u32> {
    let mut seeds = Vec::new();
    for &id in ids {
        match &nodes[(id / 2) as usize] {
            Node::Match if !all => break,
            Node::Ranges(list) => {
                if let Some(&(_, _, to)) = list.iter().find(|&&(lo, hi, _)| lo <= b && b <= hi) {
                    seeds.push(2 * to as u32 + id % 2);
                }
            }
            _ => {}
        }
    }
    seeds
}

/// [`class_seeds`] gives each class the targets [`seeds_of`] gives its
/// first unit, and [`match_of`] the first match thread's tag, on random
/// states: ranges that overlap, are out of order or start inside a class,
/// Match states before and after ranges, both tags, and marks that wrap.
#[test]
fn class_seeds_are_each_representatives_seeds() {
    let mut x: u64 = 0x2545_f491_4f6c_dd1d;
    let mut next = |m: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x % m
    };
    for round in 0..2000u32 {
        // Classes in unit order, with random boundaries.
        let mut classes = [0u8; 256];
        let mut c = 0u8;
        for class in classes.iter_mut().skip(1) {
            if next(9) == 0 {
                c += 1;
            }
            *class = c;
        }
        let nclasses = c as usize + 1;
        let mut rep = [0u8; 256];
        for b in (0..256).rev() {
            rep[classes[b] as usize] = b as u8;
        }
        let n = 1 + next(12) as usize;
        let nodes: Vec<Node> = (0..n)
            .map(|_| match next(5) {
                0 => Node::Match,
                1 => Node::Fail,
                _ => Node::Ranges(
                    (0..next(5))
                        .map(|_| {
                            let lo = next(256) as u8;
                            let hi = lo.saturating_add(next(80) as u8);
                            (lo, hi, next(n as u64) as usize)
                        })
                        .collect(),
                ),
            })
            .collect();
        let ids: Vec<u32> = (0..next(8)).map(|_| next(2 * n as u64) as u32).collect();
        let all = round % 2 == 0;
        // Stale stamps from an earlier state, and a mark near the wrap.
        let mark = if round % 3 == 0 {
            u32::MAX - (round % 4)
        } else {
            round * 64
        };
        let mut memo = Memo {
            lists: vec![vec![7]; nclasses],
            stamp: (0..nclasses)
                .map(|k| mark - (k as u32 % 3).min(mark))
                .collect(),
            mark,
            tab: Vec::new(),
            set: Vec::new(),
        };
        let mut sc = Scratch {
            stack: Vec::new(),
            seen: vec![0; 2 * n],
            generation: 0,
            fuel: FUEL,
        };
        class_seeds(
            &nodes, &ids, all, &classes, &rep, nclasses, &mut memo, &mut sc,
        )
        .unwrap();
        for (k, (list, &b)) in memo.lists.iter().zip(&rep).enumerate() {
            assert_eq!(
                *list,
                seeds_of(&nodes, &ids, b, all),
                "round {round}, class {k}: seeds"
            );
        }
        let first = ids
            .iter()
            .find(|&&id| matches!(nodes[(id / 2) as usize], Node::Match));
        assert_eq!(
            match_of(&nodes, &ids),
            (first.is_some(), first.is_some_and(|id| id % 2 == 1)),
            "round {round}: match_of"
        );
    }
}

/// [`class_seeds`] charges the build's fuel a unit for each thread and a
/// unit for each class of a range's run: one thread whose range holds all
/// 256 classes' units costs 257 units, and fails on 256.
#[test]
fn class_seeds_charge_each_class_of_a_run() {
    let mut classes = [0u8; 256];
    for (b, class) in classes.iter_mut().enumerate() {
        *class = b as u8;
    }
    let rep = classes;
    let nodes = vec![Node::Ranges(vec![(0, 255, 0)])];
    let run = |fuel: u64| {
        let mut memo = Memo {
            lists: vec![Vec::new(); 256],
            stamp: vec![0; 256],
            mark: 0,
            tab: Vec::new(),
            set: Vec::new(),
        };
        let mut sc = Scratch {
            stack: Vec::new(),
            seen: vec![0; 2],
            generation: 0,
            fuel,
        };
        let got = class_seeds(&nodes, &[0], false, &classes, &rep, 256, &mut memo, &mut sc);
        (got, sc.fuel)
    };
    assert_eq!(run(1), (None, 0), "fuel 1");
    assert_eq!(run(256), (None, 0), "fuel 256");
    assert_eq!(run(257), (Some(()), 0), "fuel 257");
    assert_eq!(run(300), (Some(()), 43), "fuel 300");
}

/// An unanchored property class with no prefilter, whose start no run
/// skips, builds no dense DFA (the meta engine answers it either way); the
/// same class anchored, or behind a unit a run start skips to, still
/// builds one. Each answers as the meta engine.
#[test]
fn a_slow_start_no_search_can_walk_builds_no_dense_dfa() {
    let line = "e\u{301} \u{393}\u{394}x word na\u{303}x \u{c9}COLEx \u{5d0}\u{5d1}x \u{1e9e}X plain \u{4e2d}\u{6587}x";
    let subjects = [line.as_bytes().to_vec(), Vec::new(), b"x".to_vec()];
    let rows: [(&[u8], bool); 7] = [
        (br"\p{Lu}+x", false),
        (br"\p{M}+x", false),
        (br"\p{Mn}+", false),
        (br"\p{Lo}+x", false),
        (br"[\p{Greek}\p{Han}]+x", false),
        (br"^[\x{80}-\x{7ff}]+x", true),
        (br"x[\x{370}-\x{3ff}]+", true),
    ];
    for (p, built_one) in rows {
        let name = String::from_utf8_lossy(p);
        let re = Regex::new_tiered_up(p, &CompileOptions::with_options(UTF)).unwrap();
        let mut counts = (0, 0, 0);
        compare(&re, &subjects, &name, &mut counts);
        let mut ov = vec![crate::options::UNSET; 2];
        re.match_at(
            line.as_bytes(),
            0,
            &crate::options::MatchOptions::with_options(0),
            &mut crate::regex::MatchState::new(),
            &mut ov,
        )
        .unwrap();
        let built = re.program().linear().unwrap().regex().unwrap();
        assert_eq!(
            built.dense.get().map(|d| d.is_some()),
            Some(built_one),
            "{name}: dense DFA built"
        );
    }
}

/// The early give-up for a pattern led by a wide class
/// (`class::leads_wide`) is only for a search that can walk the tables from
/// a run start alone. A pattern led by one still builds its DFA when its
/// first group-0 search is anchored (`PCRE2_ANCHORED` at match time, or
/// compiled anchored), or when the build is not for such a search, and the
/// anchored search walks it: the DFA is kept for the pattern's life (a
/// `OnceLock`), so a give-up there would cost every later search.
#[test]
fn a_wide_led_pattern_searched_anchored_builds_its_dense_dfa() {
    // What the linear engine builds on the first search, before TIER's window.
    crate::linear::tier_off_for_tests();
    use crate::options::{ANCHORED, MatchOptions};
    let line = "\u{393}\u{394}x \u{c9}COLEx word";
    let first = |re: &Regex, o: u32| {
        let mut ov = vec![crate::options::UNSET; 2];
        re.match_at(
            line.as_bytes(),
            0,
            &MatchOptions::with_options(o),
            &mut crate::regex::MatchState::new(),
            &mut ov,
        )
        .unwrap();
        ov
    };
    let rows: [(&[u8], u32, u32, [usize; 2]); 4] = [
        // Anchored at match time.
        (br"[A-Z\x{c0}-\x{7ff}]+x", 0, ANCHORED, [0, 5]),
        (
            br"[A-Z\x{400}-\x{7ff}]+x",
            0,
            ANCHORED,
            [crate::options::UNSET, crate::options::UNSET],
        ),
        // Anchored at compile time.
        (br"[A-Z\x{c0}-\x{7ff}]+x", ANCHORED, 0, [0, 5]),
        (br"(?:[A-Z\x{c0}-\x{7ff}]+)x", ANCHORED, 0, [0, 5]),
    ];
    for (p, compile, search, want) in rows {
        let name = String::from_utf8_lossy(p);
        let re = Regex::new_tiered_up(p, &CompileOptions::with_options(UTF | compile)).unwrap();
        assert_eq!(first(&re, search), want, "{name}: first search");
        let built = re.program().linear().unwrap().regex().unwrap();
        if compile == 0 {
            assert!(built.shape.wide_lead, "{name}: led by a wide class");
        }
        assert_eq!(
            built.dense.get().map(|d| d.is_some()),
            Some(true),
            "{name}: dense DFA built"
        );
        let mut counts = (0, 0, 0);
        compare(&re, &[line.as_bytes().to_vec()], &name, &mut counts);
        assert_eq!(first(&re, search), want, "{name}: second search");
    }
    // The build itself: only a search that can walk the tables from a run
    // start alone gives up on a wide-led pattern.
    let re = Regex::new_tiered_up(
        br"[A-Z\x{c0}-\x{7ff}]+x",
        &CompileOptions::with_options(UTF),
    )
    .unwrap();
    let lin = re.program().linear().unwrap();
    let built = lin.regex().unwrap();
    assert!(build_for(&built.hir, lin.facts.newline, None, false, true).is_some());
    assert!(build_for(&built.hir, lin.facts.newline, None, true, false).is_none());
    assert!(build_for(&built.hir, lin.facts.newline, None, true, true).is_none());
}

/// The restart positions of an unanchored walk from `from`, going on from
/// each, every fresh start state taken (`restart_from` 0), and how it ended.
fn restarts_of(d: &Dense, s: &[u8], from: usize) -> (Vec<usize>, Found) {
    let mut at = from;
    let mut seen = Vec::new();
    loop {
        match d.find(s, at, false, 0, &mut 0) {
            Found::Restart(p) => {
                seen.push(p);
                at = p;
            }
            other => return (seen, other),
        }
    }
}

// A walk given a finite restart position stops at the first fresh start
// state at or after it: the first of the every-position walk's restarts
// that is not before it (the walk is in the same state there, restarted
// or not). With no such restart it ends as the walk without restarts
// does.
#[test]
fn a_restart_position_restarts_at_the_first_fresh_start_from_it() {
    let re = Regex::new_tiered_up(b"[a-z]+@[a-z]+\\.com", &CompileOptions::default()).unwrap();
    let lin = re.program().linear().unwrap();
    let built = lin.regex().unwrap();
    let d = build(&built.hir, lin.facts.newline, lin.facts.synthetic).unwrap();
    // The words before the address each end in a restart.
    assert!(restarts_of(&d, b"ab cd. ef gh x@y.com z", 0).0.len() >= 4);
    for s in [&b"ab cd. ef gh x@y.com z"[..], b"ab cd ef", b"x@y.com", b""] {
        for from in 0..=s.len() {
            let (all, end) = restarts_of(&d, s, from);
            let plain = d.find(s, from, false, usize::MAX, &mut 0);
            assert!(!matches!(plain, Found::Restart(_)));
            assert_eq!(
                format!("{end:?}"),
                format!("{plain:?}"),
                "{:?} from {from}",
                String::from_utf8_lossy(s)
            );
            for restart_from in 0..=s.len() + 1 {
                let got = d.find(s, from, false, restart_from, &mut 0);
                let want = match all.iter().find(|&&p| p >= restart_from) {
                    Some(&p) => Found::Restart(p),
                    None => plain,
                };
                assert_eq!(
                    format!("{got:?}"),
                    format!("{want:?}"),
                    "{:?} from {from}, restart_from {restart_from}",
                    String::from_utf8_lossy(s)
                );
            }
        }
    }
}

/// `merge_columns` merges classes whose columns are equal in every row,
/// keeps the end column last, and maps each unit to its column's merged
/// class.
#[test]
fn merge_columns_merges_equal_columns() {
    // Two states, three classes and the end: classes 0 and 2 move alike.
    let raw = vec![
        1, 0, 1, 9, //
        0, 1, 0, 8,
    ];
    let mut classes = [0u8; 256];
    classes[b'b' as usize] = 1;
    classes[b'c' as usize] = 2;
    let (raw2, n2, classes2) = merge_columns(&raw, 3, &classes, 2).expect("a merge");
    assert_eq!(n2, 2);
    assert_eq!(raw2, vec![1, 0, 9, 0, 1, 8]);
    assert_eq!(classes2[b'a' as usize], 0);
    assert_eq!(classes2[b'b' as usize], 1);
    assert_eq!(classes2[b'c' as usize], 0);
    // No two columns alike: no merge.
    let raw = vec![0, 1, 2, 9];
    assert!(merge_columns(&raw, 3, &classes, 1).is_none());
}

/// A caseless literal's letters fall in classes of their own under
/// regex-automata, but move alike in every state, so its table's rows
/// are narrower than one column for each class.
#[test]
fn a_caseless_literal_gets_merged_classes() {
    let (with, _, _) = both_builds("(?i)abc", 0).expect("a linear pattern");
    let dense = with.expect("a dense DFA");
    // a/A, b/B, c/C, every other unit, the end and the run column.
    assert!(dense.fwd.stride <= 6, "stride: got = {}", dense.fwd.stride);
}
